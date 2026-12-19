# UTP Verify — 项目成果报告

**日期**：2026-12-19（最新更新）
**主题**：我们做了什么、现在有什么能力、下一步往哪走

---

## 一、我们做了什么

我们从零构建了一个**基于何积丰（He Jifeng）与 Tony Hoare UTP 理论的通用软件形式化验证工具链**，专门面向 AI 生成代码（vibe coding）的质量保障场景。核心命题是：**测试是抽样，验证是证明**——工具对全部输入空间做数学判定，要么证明代码满足规约，要么给出触发违反的具体反例。

### 关键设计决策

| 决策 | 理由 |
|---|---|
| Rust 实现 Z3 编码层 | 商业化考虑下的可信度与单二进制分发（1.4 MB，无运行时依赖）|
| LLM 只见签名、永不见函数体 | 防止把代码 bug 编码进规约——规约来自意图，不来自实现 |
| 缺陷规约必须失败的回归矩阵 | 对验证器本身做反假阳性验证，是全项目可信度的支柱 |
| API 密钥只存 `.anthropic-key` 文件 | 不进 CLI 参数、不进代码、不入库 |
| UTP 语义骨架：Design (pre, post) + 精化 ⊑ | 与何院士理论对齐：程序即谓词，观察变量上的 pre/post 关系 |

---

## 二、现有能力总览

### 2.1 验证能力（Rust 核心，8 个 CLI 命令）

| 命令 | 能力 |
|---|---|
| `check` | 函数规约一致性、数据不变式、vacuity 检查、帧条件、非确定性安全、反例最小化 |
| `refine` | 四义务精化判定：pre 放宽、post 增强、safety、invariants |
| `machine` | 状态机：有界 safety/liveness/不变式（≤10 步）、k-归纳无界证明、LTL（Always/Eventually/Until）、活锁检测 |
| `concurrent` | 并发 interleaving：联合不变式（≤12 步）、死锁、活锁 |
| `protocol` | 服务协议兼容：生产者 post ⇒ 消费者 pre |
| `complete` | 规约完备性：pre 过强、post 过弱 |
| `batch` | **目录批量验证**：自动识别 JSON 类型（design/machine/concurrent/protocol）、glob 过滤、聚合 SARIF |
| `demo` | 内置银行转账演示 |

### 2.2 数据类型（14 种）

Int、Bool、Float（Real + Abs/Floor/Ceil 负实数正确）、Str（7 种运算）、Char、List(Seq)、Option（双变量）、WInt(BitVec 8/16/32/64 位环绕)、Tuple（展平）、Result<T,E>（Ok/Err）、**Map<K,V>（Z3 Array，完整 CRUD + 量词）**、**Set<T>（Array Bool，完整量词）**、Enum（命名常量）、Struct（展平字段）。

外加位运算（BitAnd/Or/Xor/Shl/Shr）、有界量词（ForAll/Exists 展开）、`BigLit`（任意精度整数字面量，支持 uint256 量级常量）。

### 2.3 Map/Set 完整操作（本轮新增核心）

#### 表达式（Expr）
| 操作 | JSON 键 | SMT 编码 |
|---|---|---|
| 读取 | `MapGet{map,key}` | `(select m k)` |
| 写入 | `MapSet{map,key,val}` | `(store m k v)` |
| 删除（写哨兵）| `MapDelete{map,key,sentinel}` | `(store m k s)` |
| Set 加入 | `SetAdd{set,elem}` | `(store s e true)` |
| Set 移除 | `SetRemove{set,elem}` | `(store s e false)` |

#### 谓词（Pred）
| 谓词 | JSON 键 | 有 bound 时 | 无 bound 时 |
|---|---|---|---|
| Map 成员 | `MapHasKey{map,key,sentinel}` / `MapHasKey{map,key,sentinel,bound}` | n 项析取展开，**无量词** | `(distinct (select m k) sentinel)` |
| Map 空 | `MapEmpty` | n 个等式合取 | Z3 forall |
| Map 全称 | `MapForAll` | n 项合取，**无量词** | Z3 forall |
| Map 存在 | `MapExists` | n 项析取，**无量词** | Z3 exists |
| Set 成员 | `SetContains` | — | `(select s e)` |
| Set 子集 | `SetSubset` | n 项合取，**无量词** | Z3 forall |
| Set 空 | `SetEmpty` | n 项合取，**无量词** | Z3 forall |
| Set 存在 | `SetExists` | n 项析取，**无量词** | Z3 exists |

> **bound 字段**（本轮核心改进）：所有量词谓词均支持可选 `"bound": {"IntLit": n}`。有 bound 时编码期展开为 n 项基础谓词——完全不产生 Z3 量化器，消除量词不稳定性能边界。

### 2.4 Solidity 验证模板库（新增）

| 模板 | 验证内容 |
|---|---|
| `solidity_cei_withdraw.json` | CEI 提款 + MapForAll 全局余额非负 + 重入锁 |
| `solidity_reentrancy_guard.json` | 重入锁前置/释放 + 余额不变式 |
| `solidity_erc20_transfer.json` | ERC-20 双方余额 MapSet + 守恒不变式 |
| `solidity_uint32_add.json` | uint32 溢出防护 |
| `solidity_uint256_add.json` | uint256 溢出防护（`BigLit` 2²⁵⁶-1 常量）|

### 2.5 AI 能力（Python 层）

- **11 种语言**签名提取：Python(AST)、TS/JS、Go、Java/Kotlin、C#、C/C++、Rust、Verilog/VHDL、Solidity（含 mapping 类型映射与安全提示）
- **规约合成**：单次 / Z3 失败回喂闭环（≤3 轮）/ 多模型投票（UTP_MODELS）/ 多轮交互精化 refine-loop（`--batch`、`UTP_FAKE_LLM`）
- **LLM prompt 覆盖全量**：SYSTEM_PROMPT 包含所有 14 种类型、全部 Map/Set 操作（含 bound 有限域展开、`BigLit`、`MapDelete`、`SetRemove`）及使用规则
- **run.py 双模式**：
  - `--file` 单函数模式（原有）：签名提取 → 合成 → Z3 → 精化 → LLM 修复建议
  - `--spec-dir` 批量模式（新增）：对既有 JSON spec 目录调用 `batch`，输出逐文件 ✓/✗ + 聚合 SARIF

### 2.6 工程化能力

- **输出**：文本 / JSON / SARIF 2.1.0（全命令，ruleId UTP001–005）
- **聚合 SARIF**：`batch --sarif-out` 将目录内所有 spec 结果合并为单个 SARIF 文件，可直接上传 GitHub Code Scanning
- **证明留痕**：Lean 4 义务证书 + Z3 证明捕获 + Farkas 系数 → Lean 定理
- **HTML 审计报告**：spec SHA-256、Z3 版本、UTC 时间戳、逐属性证据链
- **结果缓存**：spec SHA-256 键控，命中免跑 Z3
- **规约语义 diff**：双向精化 → EQUIVALENT / STRENGTHENING / BREAKING / INCOMPATIBLE
- **VS Code 扩展**（3 命令 + 自动验证 + 内联标注）：
  - `UTP: Verify current JSON spec` — 手动验证当前文件
  - `UTP: Produce SARIF for current spec` — 生成 SARIF 并保存
  - `UTP: Batch verify a spec directory` — 目录选择器批量验证，汇总气泡通知
  - **保存时自动验证**：`utp-verify.autoVerify: true` 后，保存 JSON spec 自动静默运行验证，结果进 Problems 面板
  - **内联反例标注**：失败时从 Z3 输出提取反例值，以灰色斜体附在首行行末（`⚡ from=10, amount=20`）
- **MCP 服务器**（8 个工具，stdio）：供 Cursor / Claude Code / Codex CLI 调用

  | 工具 | 功能 |
  |---|---|
  | `check_spec` | Design 一致性 |
  | `check_refinement` | 实现精化规约 |
  | `check_machine` | 状态机验证 |
  | `check_protocol` | 服务协议兼容 |
  | `check_concurrent` | 并发联合不变式 |
  | `check_complete` | 规约完备性（新增）|
  | `batch_dir` | 目录批量验证（新增）|
  | `spec_diff` | 语义 diff（新增）|

### 2.7 规模与质量

- **94 个示例规约**（含新增 2 个 MapHasKey 有界双向断言）、**94/94 全绿**（74 pass + 20 fail 方向全部正确）
- CI：GitHub Actions Windows runner，含 batch 冒烟 + Lean 证书复证
- CI：GitHub Actions Windows runner，含 batch 冒烟 + Lean 证书复证

### 2.8 Z3 unknown 自动降级策略（新增）

当 Z3 返回 `unknown`（量化器不稳定、非线性实分析等场景），`check` 与 `refine` 命令自动重试一次：对全部无 `bound` 的量化谓词注入 `bound=8`，触发有界展开，完全消除 SMT 量化器。若重试给出决定性结果（valid 或 counterexample），以 `note` 形式标注为有界近似并报出。

API：`ir::apply_default_bound(8, pred)` / `ir::design_with_default_bound(d, 8)`

### 2.9 Lean 理论证明扩展（新增，2026-12-19）

| 文件 | 核心定理 | 状态 |
|---|---|---|
| `research/lean/csp_composable_refinement.lean` | `shuffle_mono`：P1⊑Q1∧P2⊑Q2 → P1∥P2⊑Q1∥Q2（组合精化律） | ✅ EXIT 0 |
| `research/lean/higher_order_cert.lean`（+追加）| `ho_no_indexed_bound` HO5 + `ho_strict_subid_threshold` HO6 | ✅ EXIT 0 |
| `research/lean/refinement_chain_cert.lean` | `loop_terminates`：refine-loop 在有限态空间必然终止，链长 ≤ n+n² | ✅ EXIT 0 |

---

## 三、拓展方向

### 近期（已完成的短期任务 ✅ → 下一批）

已完成：
- ✅ **MapT 有限域 bound 展开**：消除 Z3 量词不稳定，全部 6 个量词谓词支持 `bound` 字段
- ✅ **run.py 批量模式**：`--spec-dir` 接入 `batch` 命令
- ✅ **BigLit 大整数支持**：绕过 Rust i64 限制，uint256 常量正常解析
- ✅ **Solidity 验证模板库**：5 个合约场景规约
- ✅ **synth.py SYSTEM_PROMPT 全量更新**：LLM 合成覆盖所有新操作
- ✅ **MapHasKey 有界展开**：bound 字段 → 有限析取展开，ground SMT，无 Z3 量化器
- ✅ **Z3 unknown 降级**：自动重试 bound=8，`check`/`refine` 命令接入
- ✅ **CSP 并发组合精化律**：`csp_composable_refinement.lean`，`shuffle_mono` 机器核查，组合验证的理论依据
- ✅ **高阶不可归约性推广**：HO5 indexed-bound + HO6 strict-subid-threshold，`ho_boundary_extended` 聚合
- ✅ **refine-loop 终止条件证明**：`refinement_chain_cert.lean`，有限态空间 loop 必然终止，chain 长度 ≤ n+n²，机器核查

下一批近期任务：
2. **C++ / Rust 类型提取精度**：用 tree-sitter 替换正则，支持模板/泛型

### 中期

4. **multi-module batch 验证**：从单目录扩展到依赖树（调用图驱动），按序精化
5. **SQL/Map 多表**：FK 约束、ACID 局部性
6. **规约版本历史 + 变更门禁**：BREAKING 变更拒绝 CI 合入

### 远期

7. **反假阳性基准**：收集真实 vibe-coding 缺陷语料，度量"缺陷规约必被拒绝"的召回率
8. ✅ **refine-loop 终止条件证明**：`refinement_chain_cert.lean`，有限态空间精化链单调收敛，机器核查
9. **跨语言规约复用**：同一 Design 同时校验 Python 与 Go 实现

---

*能力明细与已知局限见 `research/docs/FINAL_REPORT.zh.md`。*

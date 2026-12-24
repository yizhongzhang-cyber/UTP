# UTP Verify 1.0 架构方案与开发计划

> 基准：v0.5.2 代码分析 · 2026-12 · 目标定义 B（UTP 理论完整实现）

1.0 的定义：能提交给安全关键领域监管认证体系（DO-178C / IEC 62443 / ISO 26262）的工具鉴定包，并作为一个面向多语言源码、可由 AI 编程工具调用的 UTP 验证系统向学术界发表。相关工作调查（含 Isabelle/UTP 等已有机械化工作）必须在发表前完成。

---

## 一、当前六个理论缺口

| # | 缺口 | 等级 | 后果 |
|---|------|------|------|
| 1 | 缺少 ok / ok' 观察变量 | **Critical** | 无法区分正常返回 / 非终止 / 异常中止；除零、死循环被判通过（假通过）；H1/H2 健康性无从检查 |
| 2 | 精化是拆分子查询而非完整蕴含 | **Critical** | 完整 UTP 精化为 `[impl] ⇒ [spec]`（健康谓词下统一蕴含）；当前是三次独立 Z3 查询（pre 更宽、post 更强、不变量蕴含），交叉场景产生假通过 |
| 3 | 各范式没有统一谓词宇宙 | **Critical** | Design / StateMachine / CSP / Probabilistic 四套独立 IR + 独立 Z3 编码，无法表达"函数 ⊑ 状态机 ⊑ CSP 协议"的跨范式精化链，丢掉 UTP 核心价值 |
| 4 | CSP 非完整 failures-divergences | Major | 失败集只是近似，发散集基本未实现，内部选择 ⊓ 和并行组合 ‖ 语义缺失；无法验证并发死锁自由 |
| 5 | 状态机为有界 BMC | Major | 只能找反例，不能给出任意深度安全证明；缺少 k-归纳与不变量综合 |
| 6 | 概率为采样近似 + Lean 覆盖窄 | Major | 非完整 pGCL 弱前置期望（wpe）语义；Lean 4 仅覆盖线性整数算术 |

前三个 Critical 缺口共同构成"假通过"风险——工具说通过但实际有 bug，这是商业上最致命的。

---

## 二、1.0 核心架构：统一谓词宇宙

关键决策：新增共享的"统一谓词层"（Unified Pred Layer），所有范式编译到这一层，精化关系在这一层统一表达。现有各范式 IR 保持不变，新增统一编译器。

```
用户 / LLM 层        自然语言 → LLM 合成范式 JSON spec；run.py / project_scan.py / MCP
范式 IR 层           Design / StateMachine / ConcurrentSystem / ReactiveDesign
                     CspProcessSpec / ProbabilisticDesign
                     新增字段：ok_observable: bool, termination: Termination
★ 统一谓词层（新增）  unified/ — UPred（统一谓词）+ ObsSpace（观察变量集，含 ok/ok'）
                     各范式 IR → UPred 编译器；精化 = UPred 上完整蕴含
SMT 编码层           ok/ok' 变量声明、H1/H2 编码、单次完整精化蕴含查询
                     新增 kinduction.rs（k-归纳框架）
CSP 语义层           完整 failures-divergences 模型、⊓ / ‖ 算子、拒绝集符号化（Z3 Array）
概率语义层（新增）    pgcl.rs — pGCL 弱前置期望（wpe）计算器，编码为 Z3 实数算术
Lean 4 复核层        nlinarith / polyrith（非线性）、Finset / Set（集合）、H1/H2 定理、
                     精化链证明骨架 chain.rs
py/ts_translate      py 扩展有界循环与内置纯函数；ts_translate 新增；spec_quality 新增
```

### 统一谓词层核心思想

`UPred` 定义在扩展观察空间 `Obs = {ok, ok', params, params', returns, returns'}` 上：

- Design 编译为 `(ok ∧ pre) ⊢ (ok' ∧ post)`
- StateMachine 编译为迁移系统的谓词表示
- CSP Process 编译为迹-失败-发散三元组上的谓词

精化 `P ⊑ Q` 统一为 `∀ obs. P(obs) ⇒ Q(obs)` 的 Z3 有效性查询。跨范式精化链在此层第一次可表达。

### 关键新增/扩展文件

```
utp-verify/src/
├── ir/mod.rs              扩展：ok_observable, Termination enum（Total|Partial|Reactive）
├── unified/               ★ 新增
│   ├── mod.rs             UPred, ObsSpace 定义
│   ├── compile.rs         各范式 IR → UPred 编译器
│   └── refine.rs          完整精化蕴含检查
├── smt/
│   ├── mod.rs             扩展：H1/H2 编码、ok/ok' 变量、单次完整查询
│   ├── kinduction.rs      ★ 新增：k-归纳框架（base case + inductive step）
│   ├── csp.rs             扩展：failures-divergences、⊓、‖
│   └── pgcl.rs            ★ 新增：pGCL wpe 计算器（skip/赋值/顺序/条件/概率选择五规则）
├── lean_emit/
│   ├── mod.rs             扩展：nlinarith、Finset、H1/H2 定理
│   └── chain.rs           ★ 新增：精化链证明骨架

tools/
├── py_translate.py        扩展：有界 for 循环、len/min/max/abs 内置纯函数
├── ts_translate.py        ★ 新增：TypeScript 确定性翻译器
└── spec_quality.py        ★ 新增：postcondition 覆盖率 + pre 强度评分
```

---

## 三、六阶段开发计划（总周期 18–24 个月）

### v0.6.0 — ok/ok' + H1/H2 + 完整精化蕴含（3–4 个月）

目标：消灭最危险的假通过。这是所有后续完整语义的前提。

- `ir/mod.rs`：Design 新增 `ok_observable: bool`、`termination: Termination`（默认 Total，向后兼容）
- `smt/mod.rs`：check_design 增加 ok/ok' 变量；H1 编码（`¬ok ⊢ ok'=false`）；H2 编码（`pre∧ok ⊢ ok'=true` for Total）
- `smt/mod.rs`：check_refinement 改为完整蕴含 `(ok∧impl.pre∧impl.post) ⇒ (ok'∧spec.post)`，取代三次独立查询
- 报告新增"健康性"节，区分 H1/H2 违反 vs post 违反
- `py_translate.py`：有界 for 循环 → `ForAll{var,bound,body}`；内置纯函数映射到 Expr 节点
- gate 测试 78/104 → 104/104；py_translate 测试 38 → 60 个 case

### v0.7.0 — 统一谓词层 MVP + 跨范式精化（4–5 个月）

目标：建立共享谓词宇宙，使"函数 ⊑ 状态机"第一次可表达，与所有竞品产生本质差异。

- 新增 `unified/` 三文件（见上）；MCP 新工具 `check_refinement_chain`
- GitHub Actions 官方 action，SARIF 输出接入 GitHub Code Scanning
- `spec_quality.py`：post 覆盖率 + pre 强度评分，低于阈值自动触发 `--voted`
- `ts_translate.py`：TypeScript 确定性翻译器
- 公开 benchmark suite 扩充到 ≥ 50 个 spec（多语言、跨范式用例）

### v0.8.0 — 完整 CSP + k-归纳无界证明（4–5 个月）

目标：并发协议验证达到工业可用；状态机安全从"有界采样"升级为"数学证明"。

- `smt/csp.rs`：失败集符号化（Z3 `Array<Event,Bool>` 表示拒绝集）；发散集检查（迹中内部步骤无限展开检测）
- 新增算子：内部选择 ⊓（`CspProc::IntChoice`）、并行组合 ‖（`CspProc::Parallel`）
- `unified/compile.rs`：CSP Process → UPred
- 新增 `smt/kinduction.rs`；BMC 找不到反例时尝试 k-归纳证明
- 报告明确区分"有界安全（到深度 N）"与"无界安全（k-归纳证明）"，前者不可向监管机构提交

### v0.9.0 — 完整 pGCL + Lean 4 覆盖扩展（5–6 个月）

目标：概率验证从采样近似升级为数学证明；证书可用于学术发表与监管认证。

- 新增 `smt/pgcl.rs`：wpe 计算器五规则（skip / 赋值 / 顺序 / 条件 / 概率选择）
- `ir/mod.rs`：ProbabilisticDesign 新增 `post_wp: Expr`，精化定义为 `wpe(impl,f) ≥ wpe(spec,f)`，编码为 Z3 实数算术
- `lean_emit/mod.rs`：nlinarith / polyrith / norm_num 覆盖非线性；Finset.mem / Set.subset / List.forall 覆盖集合
- 新增 `lean_emit/chain.rs`：`theorem chain : impl ⊑ design ⊑ csp_spec` 自动生成证明骨架
- 所有生成 .lean 文件纳入 CI，`lake build` 通过作为门控

### v0.9.5 — 集成闭环与多平台（2–3 个月）

- MCP `watch_project`：文件系统监听，增量触发验证，结果推送回 AI agent
- VS Code：反例直接显示在代码行旁（inline counterexample）、spec 质量徽章
- 三平台 CI（GitHub Actions matrix），Z3 预编译二进制按平台分发
- HTML 报告趋势图、SARIF / PDF 导出；完整 API 文档与交互式 playground

### v1.0.0 — 冻结 · 认证 · 学术（2–3 个月）

- 与何院士团队共同撰写 **UTP 理论覆盖声明**：说明工具化了哪些子理论、哪些仍是研究方向
- 学术论文草稿《UTP Verify: A Mechanised Implementation of Unifying Theories of Programming》，目标 FM / FMCAD / CAV
- 面向 DO-178C / IEC 62443 / ISO 26262 的 Tool Qualification Package（覆盖范围、已知局限、测试矩阵）
- benchmark suite ≥ 100，作为独立 repo 发布
- spec JSON schema v1.0 + MCP protocol v1.0 冻结，之后只做向后兼容扩展

---

## 四、v0.5.2 vs 1.0 能力对比

| 能力维度 | 现在 (v0.5.2) | 1.0 目标 | 解锁场景 |
|---|---|---|---|
| 检测非终止 / 中止 | ✗ 假通过 | ✓ H1/H2 | 除零、死循环、空指针 |
| 精化定义 | △ 三次独立查询 | ✓ 完整谓词蕴含 | 消除边界假通过 |
| 跨范式精化链 | ✗ 各范式独立 | ✓ 统一谓词宇宙 | 函数 ⊑ 状态机 ⊑ 协议 |
| CSP 失败集 | △ 近似 | ✓ failures-divergences | 并发协议死锁证明 |
| 内部选择 ⊓ / 并行 ‖ | ✗ 未实现 | ✓ 完整算子 | 微服务、通信协议 |
| 状态机安全性 | △ 有界 BMC | ✓ k-归纳无界证明 | 嵌入式安全认证 |
| 概率保证 | △ 采样近似 | ✓ pGCL wpe 数学证明 | 金融合约、医疗 AI |
| Lean 4 证书范围 | △ 线性整数算术 | ✓ 非线性 + 集合 + 概率 | 学术发表、监管认证 |
| 可提交监管机构 | ✗ | ✓ | DO-178C / IEC 62443 / ISO 26262 |
| 学术定位 | 受 UTP 启发的工具 | 面向多语言源码的 UTP 验证系统（相关工作调查发表前完成） | FM / FMCAD / CAV |

---

## 五、各阶段解锁的商业市场

| 版本 | 市场 | 说明 |
|---|---|---|
| v0.6 | Vibe-coding 质量把关 | 消除假通过后，可提供经过健康性检查的验证报告；适合 SaaS 创业团队、AI 应用开发者 |
| v0.7 | 微服务 / API 合同验证 | 跨范式精化链使"实现 ⊑ API 契约 ⊑ 系统设计"可验证 |
| v0.8 | 通信协议安全认证 | 完整 CSP 失败-发散模型，验证并发死锁自由；适合电信、物联网、工控协议 |
| v0.9 | 金融合约 / 医疗 AI | pGCL 概率语义出具"期望收益 ≥ 阈值"的数学证明；适合智能合约审计 |
| v1.0 | 安全关键系统认证 | 监管级工具鉴定包，竞品无法复制的壁垒 |
| 1.0+ | 学术授权 / 国产化 | 面向科研机构、高校、国产 OS/芯片验证场景授权；何院士背书是核心竞争力 |

---

## 六、关键依赖与风险

- **理论评审**：v0.7 统一谓词层和 v0.9 Lean 扩展需要何院士团队指导。建议 v0.6 完成后安排一次正式理论评审，确认 UPred 编码符合 UTP 原著语义，避免 v0.7 方向走偏后大幅返工。
- **人力**：v0.9 Lean 4 覆盖扩展建议引入一名 Lean 4 专职开发者（形式化方法方向）。
- **向后兼容**：所有 IR 字段新增均带默认值（`ok_observable: false`、`termination: Total`），现有 spec JSON 无需迁移。
- **安全红线**（沿用现行约束）：API key 只存 `.anthropic-key`，不进 CLI 参数与代码；函数体不发给 LLM 做合成（仅 `auto-verify`/`--infer-intent` 为产出意图语句例外）；`.env`、credentials、`.claude/settings.local.json`、`.utp-config.json`、`mcp-config.json`、`download/` 永不入 git。

---

*下一步建议：确认本方案后即可启动 v0.6.0——第一批改动是 `ir/mod.rs` 的 `Termination` 枚举与 `smt/mod.rs` 的 H1/H2 编码。*

<p align="center">
  <img src="assets/banner.png" alt="UTP Verify" width="920">
</p>

# UTP Verify 文档

**版本：0.10.0**

UTP Verify 是面向 AI 生成代码的形式化验证工具。指向一个 vibe-coding 工程目录，它自动遍历源码树，AI 先理解整个工程是什么（模块划分 + 功能摘要），再逐函数推断意图、合成规约、Z3 验证，输出持久化台账和 HTML 报告。

## 0.10.0 更新

- **Machine⊑Machine 加强** — `check_unified_refinement` 对 Machine 对新增三项检查：(1) 修正后的**析取式**步关系谓词蕴含（Z3）；(2) 初始状态名相等；(3) 禁止状态包含（`spec.forbidden ⊆ imp.forbidden`）。旧版合取式蕴含编码语义不正确；析取式编码是 UTP 响应式语义的正确形式。
- **并发与协议谓词（库层面）** — `concurrent_to_upred` 和 `protocol_to_upred` 将对应 IR 编译到统一谓词层，配有单元测试。**本版本尚未接入任何 CLI 命令**，用户无法直接调用。跨范式精化仍为参考性质。
- 状态机精化目前按状态编号对应，名称匹配计划在 P0-10 完成。

## 0.9.0 更新

- **TypeScript/JS 源码翻译**（`tools/ts_translate.py`）— 确定性 TypeScript 函数体 → UTP Design JSON，无需 LLM。支持 `const`/`let` 声明、`+=`/`-=`/`*=`/`/=` 复合赋值、`if/else`、有界 `for` 循环（闭式累加，与 `py_translate` 相同模式）、`return` 语句中的三元运算符、`Math.floor/abs/min/max`。63/63 测试通过。
- **`synth.py translate` 自动分发** — `python synth.py translate --file banking.ts --func transfer` 现在自动将 `.ts`/`.js` 文件路由到 `ts_translate`，`.py` 文件继续使用 `py_translate`。
- **示例扩充** — `examples/banking.ts` 新增 `transferBuggy`、`clampedDiscount`、`classify`、`sumRange`、`dotProduct`、`absVal`。

## 0.8.0 更新

- **CI Z3 集成测试** — `verify.yml` 现在在每次 push/PR 上运行 `cargo test --features z3_integration`，包括 transfer 正确/缺守卫回归对。统一层语义回归会立刻被 CI 抓住。
- **统一层 Enum/Struct 支持** — `UPred` 现在携带 `enums` 和 `structs`。`predicate_implication_check` 合并两侧后传给 `check_impl_typed`，枚举常量（`<ty>_<variant>`）和 StructT 字段符号始终在使用前声明。带枚举或结构体字段的 Design 和 StateMachine 在跨范式查询中不再有假通过或 Z3 错误风险。

## 0.7.0 更新

- **统一谓词层**：Design 与 StateMachine 规格现在编译成统一的 `UPred`（谓词 + 观察空间 + 健全性合取项）。Design⊑Design 委托给旧版四条义务（前置减弱、后置加强、安全性、不变量），统一路径不会弱于 `refine` 命令。
- **`unified-refine` CLI 子命令**：`utp-verify unified-refine --chain req.json impl.json`，逐条检查有序精化链路。本版本正式支持 Design 到 Design；Design 与 StateMachine 混链可以读入，但还不是完整的跨范式证明。
- **MCP `check_refinement_chain`**：第 11 个 MCP 工具，接受规格文件列表，逐条报告 ✓/✗。Design 到 Design 与 `refine` 使用同一套义务。
- **spec_quality 评分器**（`tools/spec_quality.py`）：对后置条件覆盖率和前置条件强度打分（[0,1]），低于 0.6 触发自动 `--voted` 重跑（需设置 `UTP_MODELS`）。21/21 测试。
- **`range(a,b)` 与嵌套循环**（`py_translate`）：`range(a,b)` 闭式求和 `m*a + m*(m-1)//2`；嵌套循环内层增量乘以外层次数；支持 `len/abs/min/max` 内建。63/63 测试。
- **Lean 4 启动空真/终止性证书**：`lean/HealthinessCert.lean` 命题级证明启动空真义务（`¬ok ⊢ ¬ok'`）与 Total 终止性主张（`ok ∧ pre ⊢ ok'`），包含除零中止路径形态。**注意**：这些不是 UTP 理论中 H1/H2 谓词等式（H1 为 `P = (ok ⇒ P)`，H2 为 `P[false/ok'] ⇒ P[true/ok']`）的证明；正式的 H1/H2 形式化推迟到路线图任务 P1-3，此前不得对外宣称已完成 H1/H2 形式化。
- **基准测试套件**：`bench/specs/` 扩充至 50 个 JSON 规格，覆盖全部范式；CI 自动运行 `batch --dir bench/specs`。
- **Z3 集成测试**（共 10 个）：含 transfer 正确/缺守卫回归对，捕获了统一层假通过 bug。

## 0.6.0 更新

- **ok/ok' 启动空真与终止性检查**：Design 规格可声明 `"ok_observable": true` 与 `"termination": "Total"`；检查器对后置条件中除法/取模做中止路径检测。编码的条件是启动空真（`¬ok ⊢ ¬ok'`）与全终止（`ok ∧ pre ⊢ ok'`），历史上曾称为“H1/H2”，但这不是 UTP 理论中 H1/H2 谓词等式，命名已更正。
- **统一精化查询**：ok-observable 规格+实现对用一次完整蕴含查询代替三次独立 Z3 子查询。
- **有界 for-range 翻译**（`py_translate`）：`range(n)` 闭式 IR，不发射量词；支持 `len/abs/min/max`。

## 0.5.2 更新

- **增量扫描**：按文件哈希检测变更。`--resume` 会自动重核已修改文件中的函数，未改动文件仍跳过。
- **多模型投票**：`run.py` 与 `tools/project_scan.py` 支持 `--voted`，调用 `synthesize_spec_voted` 提高规格准确率（通过 `UTP_MODELS=gpt-4o,deepseek-chat` 指定模型）。
- **文档**：首页主视觉与闭环示意图更新。

## 0.5.1 更新

- **MCP Agent JSON 输出**：所有 MCP 验证工具支持 `"format": "json"`，返回 `obligations[]`、`counterexample[]`、`next_steps[]`，调用方 AI 可直接据此改代码并重新验证。
- **工程级扫描**（0.5.0）：`python tools/project_scan.py --project ./my-app` 一条命令覆盖 13 类语言扩展名下的所有函数，无需逐函数手动指定。
- **两级 AI 理解**（0.5.0）：Pass 1 读取目录树 + 函数签名 + README（不传函数体）发出一次 LLM 调用，返回工程摘要、模块表、每个函数的模块归属和优先级标注；Pass 2 带着模块上下文逐函数推断意图，意图准确率大幅提升。
- **持久化台账（`ledger.json`）**（0.5.0）：每验证完一个函数即落盘，断点可用 `--resume` 续扫；`--phase report` 从台账重新生成报告，无需重跑验证。
- **报告「工程理解」节**（0.5.0）：HTML 报告最前面展示 AI 推断的工程摘要、模块表、关键路径函数列表，以及孤儿函数警告（AI 无法归模块的函数——可能是死代码或幻觉产物），每条均标注「AI 推断，请人工确认」。
- **HTML 验证报告**（0.4.2）：`utp-verify gate --html-out report.html` 生成面向程序员的自包含报告。
- **MCP Markdown 输出**（0.4.2）：所有 7 个 MCP 工具支持 `"format": "markdown"`。
- **意图链路贯通**（0.4.2）：`run.py --infer-intent` 把意图写入规格 JSON。
- **CSP 迹-失败模型**（0.4.1）：7 条义务，R1/R2/R3min、死锁、发散。
- **确定性 Python → 实现 Design**（0.4.0）：`tools/py_translate.py`，38/38 测试通过。

<p align="center">
  <img src="assets/pipeline.png" alt="验证流程：需求、规格合成、UTP IR、Z3 与 Lean 4、证明或反例" width="920">
</p>

<p align="center">
  <img src="assets/architecture.png" alt="三层架构：LLM 规格合成、UTP IR、SMT/Z3 与 Lean 4" width="920">
</p>

- 项目网站：https://yizhongzhang-cyber.github.io/UTP/
- 仓库首页说明：[README.md](../README.md)
- 源码仓库：https://github.com/yizhongzhang-cyber/UTP
- 下载 v0.10.0：[Windows](https://github.com/yizhongzhang-cyber/UTP/releases/download/v0.10.0/utp-verify-v0.10.0-windows-x64.zip) · [Linux](https://github.com/yizhongzhang-cyber/UTP/releases/download/v0.10.0/utp-verify-v0.10.0-linux-x64.tar.gz)
- 参与贡献：[CONTRIBUTING.md](../CONTRIBUTING.md)
- 更新与发布：[RELEASING.md](RELEASING.md)

---

## 安装

前置条件：Git、Python 3.10+。Rust 与 Z3 由安装脚本自动处理。

### Windows

```powershell
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
.\setup.ps1
```

### Linux / macOS

```bash
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
bash setup.sh
```

安装完成后，编辑 `.utp-config.json`，填入 LLM 的 `api_key`。可从 `.utp-config.example.json` 复制。

---

## 快速开始

```powershell
# 冒烟测试
.\utp-verify\target\release\utp-verify.exe demo

# 验证示例函数
python run.py --file examples\banking.py --func transfer `
  --req "moves amount from fromBalance to toBalance, neither balance goes negative"
```

`examples/` 目录包含示例源码和规格文件，已随仓库发布。`download/` 仅用于本地安装缓存，不会上传。

---

## 验证命令

| 命令 | 用途 |
|---|---|
| `check` | 检查 Design 规格的前置/后置条件与不变量 |
| `refine` | 检查实现是否精化规格 |
| `unified-refine` | 检查有序 Design 精化链；Design 到 Design 与 `refine` 使用同一套义务 |
| `machine` | 状态机 safety / liveness / LTL / 活锁 |
| `concurrent` | 并发系统联合不变量、死锁、活锁 |
| `protocol` | 服务接口兼容性 |
| `complete` | 规格完备性（前置过强 / 后置过弱） |
| `probabilistic` | 概率义务 |
| `csp` | 反应式 / CSP 过程的健康性与死锁检查 |
| `batch` | 批量验证目录中的 JSON 规格 |

查看版本：

```powershell
.\utp-verify\target\release\utp-verify.exe --version
```

---

## 支持的语言

Python、TypeScript / JavaScript、Go、Java / Kotlin、C#、C / C++、Verilog / SystemVerilog、VHDL、Solidity。

---

## 文档与网页

| 文件 | 说明 |
|---|---|
| [README.md](../README.md) | 仓库首页 Markdown 说明 |
| [RELEASING.md](RELEASING.md) | 更新、banner、密钥与发布清单 |
| [index.html](index.html) | 项目介绍网页 |
| [../bench/README.md](../bench/README.md) | 基准测试说明 |
| [../LICENSE](../LICENSE) | AGPL-3.0 许可证 |
| [../NOTICE](../NOTICE) | 版权与双协议说明 |

---

## 许可证

AGPL-3.0 双协议（dual license）。默认采用 GNU AGPL-3.0（OSI 认证的自由软件协议）：可自由使用、学习、修改与再分发；若基于本工具构建产品或网络服务，需同样以 AGPL-3.0 开源。商业闭源使用可另行向作者 Dr. Yizhong Zhang（张逸中）购买商业授权。

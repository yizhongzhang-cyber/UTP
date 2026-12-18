# Proof Certificates: 从 Z3 黑盒到 Lean 可核查证明

> 研究工作日志。本文件记录动机、架构决策、实施状态和遗留问题，供复盘用。
> 起点：2026-12-18。

## 1. 问题陈述

当前工具的信任根是 Z3 的 `unsat` 判定：Z3 说不可满足，我们就宣布验证通过。
这有两层脆弱性：

1. **求解器信任**：Z3 本身可能有 bug（历史上发生过）。
2. **编码信任**：Rust 端把 UTP `Pred` 翻译成 SMT-LIB2 的代码可能有 bug——编码错了，Z3 证明的是另一个命题。

升级路径分两个阶段，本仓库实现阶段一。

## 2. 两阶段路线图

### 阶段一（已实现）：导出 Lean 4 证明义务

不解析 Z3 证明，而是**把同一义务独立地翻译成 Lean 4 定理**，由 Lean 的
`omega` 策略（线性整数算术上完备）重新证明。两套独立编码（Rust→SMT、
Rust→Lean）各自证明同一命题，双向不一致时结果即为可疑——这是编码层面的
交叉验证。定理文件同时也是人可读的验证证书：打开就能看到前提、目标和所用的
策略。

产物：
- `utp-verify/src/lean_emit/`：UTP IR → Lean 4 语法的翻译器。
- CLI 旗标 `--lean-out <file>`（`check` 和 `refine` 子命令）。
- `lean/UtpCert.lean`：证书基础定义（阶段二占位）。

### 阶段二（未实施）：Z3 Farkas 证书 → Lean 重建

对线性整数算术，Z3 的反驳本质是 **Farkas 系数**：一组正乘数
c₁,…,cₙ 使得 Σ cᵢ·Lᵢ 产生严格矛盾。计划：

1. Z3 调用加 `(set-option :produce-proofs true)` + `(get-proof)`。
2. 解析证明项中的 `th-lemma arith farkas …` 节点，抽出系数。
3. 把系数交给 Lean 的 `linarith`（它接受 Farkas 提示），重建完整证明项。
4. 目标定理：`farkas_sound : cert_ok c → ¬ ∃ x, satisfies hyps x`。

参考：lean4-smt（Abdalrhman Mohamed 等）、Alethe 格式（cvc5）、
Isabelle/HOL 的 UTP AFP 条目（Foster–Zeyda–Woodcock，最完整的 UTP 机械化）。

## 3. 编码对照表（阶段一核心）

| UTP IR（`src/ir/mod.rs`） | SMT-LIB2（现有） | Lean 4（新增） |
|---|---|---|
| `Var(n)`（前状态） | 符号 `n` | 绑定变量 `n` |
| `PrimedVar(n)`（后状态） | 符号 `n_post` | 绑定变量 `n_post` |
| `IntLit(v)`，v<0 | `-5` | `(-5 : Int)` |
| `Add/Sub/Mul/Div/Mod` | `+ - * div mod` | `+ - * / %`（omega 处理 `/ %`） |
| `Cmp Ge/Le/Eq/Ne/Lt/Gt` | `>= <= = distinct < >` | `≥ ≤ = ≠ < >` |
| `And/Or/Not/Implies` | `and or not =>` | `∧ ∨ ¬ →` |
| `check_design` 义务 | `unsat(pre ∧ post ∧ ¬inv)` | `theorem … : False := by omega` |
| `refine` 前置义务 | `unsat(spec.pre ∧ ¬imp.pre)` | 同上，独立定理 |

范围限制（阶段一只支持 Int 线性算术义务）：
- `Float/Str/List/Option` 类型、字符串与序列谓词：跳过，SMT 照常跑，
  Lean 导出标记为 `-- skipped: non-arithmetic`。
- 有界量词展开后若规模 ≤ 上限仍可导出（展开为合取/析取）。
- 未类型自由变量（closure 推断为 Int）照常导出。

## 4. 已实施改动清单

- 新增 `utp-verify/src/lean_emit/mod.rs`：表达式/谓词翻译器与定理生成器，
  含 `check` 与 `refine` 两种义务的定理模板。
- `utp-verify/src/main.rs`：`Check`/`Refine` 子命令新增 `--lean-out`，
  写出定理文件后照常执行 Z3 验证。
- 新增 `lean/UtpCert.lean`：`LinFact`/`FarkasCert` 占位结构，阶段二使用。
- 本文档。

## 5. 已知局限与后续工作

| 局限 | 说明 | 阶段二解法 |
|---|---|---|
| `omega` 不处理非线性 | `Mul` 两侧都含变量时跳过 | Farkas 系数 + `polyrith` |
| 字符串/序列谓词无 Lean 编码 | 跳过并标注 | 单独映射到 Mathlib `String`/`List` |
| 高阶义务无法表达 | IR 本身不支持高阶 | 参见开放问题文档 |
| 量词展开上限 | 展开 > 64 项时跳过 | 阶段二用 `decide` + 有界推理 |
| Lean 不在 CI 里 | 需手动 `lake build` | 接入 `lake build` 到 Makefile/CI |

## 6. 参考资料

- **lean4-smt**：<https://github.com/ufmg-smite/lean-smt>  
  SMT 证明重建进 Lean 4，阶段二的核心依赖。
- **Alethe 格式**：cvc5 的证明输出格式，比 Z3 内部格式更稳定，
  阶段二可切换到 cvc5 以获得标准证明项。
- **Foster–Zeyda–Woodcock UTP in Isabelle/HOL（AFP）**：  
  目前最完整的 UTP 机械化，R1–R3 健康性条件、CSP embedding 均有实现，
  Lean 移植的参考起点。
- **McIver & Morgan pGCL**：概率 UTP 的理论基础（开放问题 #3）。
- **He Jifeng HCSP**：混合系统 UTP（开放问题 #4）。

## 7. 验证日志

（每次构建或端到端测试追加一条，不覆盖历史。格式：日期、命令、结果。）

| 日期 | 命令 / 操作 | 结果 |
|---|---|---|
| 2026-12-18 | `cargo build` 通过（debug），零 error，仅 warnings | ✅ |
| 2026-12-18 | `check spec.json --lean-out lean/transfer_cert.lean` | ✅ Z3 验证通过，Lean 文件生成 |
| 2026-12-18 | `refine transfer_req_spec --imp transfer_impl_correct --lean-out lean/transfer_refine_cert.lean` | ✅ 两条精化义务生成 |
| 2026-12-18 | `lean transfer_cert.lean`（Lean 4.36.0 裸核查，无 Mathlib）| ✅ EXIT 0，omega 核查通过 |
| 2026-12-18 | `lean transfer_refine_cert.lean`（同上） | ✅ EXIT 0，前置弱化+后置强化均通过 |
| 2026-12-18 | 更新 header：去掉 `import Mathlib.Tactic`，加 `set_option linter.unusedVariables false` | ✅ 证书完全独立，不依赖 Mathlib |
| 2026-12-18 | 后台 `lake exe cache get` 失败（旧 lakefile 带 BOM + 旧语法触发解析错误，且 elan 误装 v4.37.1） | 已修复：lakefile 无 BOM 重写；Mathlib 缓存仅阶段二 `UtpCert.lean` 需要，证书文件本身不再依赖 |

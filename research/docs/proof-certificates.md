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

### 阶段二（2026-12-18 已实施）：Z3 证明捕获 + Farkas 提取 + Lean 语义

实测事实（探测于 Z3 5.5.0）：

- 该构建不接受 `(set-option :proof-format-mode …)`；用
  `(set-option :produce-proofs true)` + `(get-proof)` 即可拿到完整证明项。
- **check 义务（银行转账不变量）的证明里没有 farkas 引理**——矛盾由纯
  逻辑规则关闭：`asserted` / `and-elim` / `rewrite` / `monotonicity` /
  `trans` / `mp` / 最终 `unit-resolution`。因此 Farkas 提取设计为
  best-effort，证明捕获则对所有义务生效。
- **refine 义务（后置强化与安全）的证明里出现真实 farkas 引理**：
  `((_ th-lemma arith farkas 1 1 1) …)`，提取器抓到系数 `[1 1 1]`。

产物：
- `utp-verify/src/smt/proof.rs`：证明捕获与 Farkas 扫描。每条义务
  独立重跑（produce-proofs 脚本 + `(get-proof)`），输出文件含
  status、规则计数摘要、farkas 系数行、原始证明项。
- CLI：`check` / `refine` 新增 `--proof-out <file>`。
- `SmtChecker.run` 改为 `pub`（proof 模块复用执行管道）。
- `lean/UtpCert.lean`：证书语义。
  - `Lin3`（线性下界 `a1·v1+a2·v2+a3·v3 ≥ c`）与 `Cert3.check`
    （乘数非负、逐列相消、合并界严格为正）。
  - 捕获证书作为数据：`transferRefineRows` / `transferRefineCert`，
    其 check 由 `decide` 核验通过。
  - `transferRefine_certificate_sound`：对捕获引理形状的 Lean 级
    健全性实例（行 1、2 加权得 `v1+v2 ≥ 0`，行 3 为否定目标的整
    数形式 `v1+v2 ≤ -1`），`omega` 关闭——即 Z3 那条
    `th-lemma arith farkas 1 1 1` 的 Lean 重放。

设计决定（记录理由，复盘用）：

1. **通用符号乘数版 `farkas3_sound` 降级为按捕获实例化。**
   原型（乘数、系数全为变量）的证明负担是非线性整数算术
   （`m·a` 变量乘变量），裸核心 `omega` 无法放电，而本仓库的证书
   路线刻意不依赖 Mathlib。改为：schema 留在 `UtpCert.lean`，
   每次捕获由导出器实例化字面量行与乘数，`omega`/`decide` 逐例关闭。
   arity-N 泛化与通用健全性定理列为后续工作（需 Mathlib 或
   手写归纳）。
2. **行约定取 ≥（下界）**。首次实现用了 ≤ 约定，导致合并常量恒
   非正、矛盾证不出来；Z3 的 farkas 引理把否定目标打包成
   `≤ -1` 一侧，≥ 约定与它直接对齐。
3. **结构体字段逐行声明**。Lean 4.36.0 的结构体不支持
   `a1 a2 a3 : Int` 一行多字段共享类型标注，会导致其余字段类型
   推断失败并级联报投影/匿名构造器错误。

### 阶段三（未实施）：证书自动化闭环

- 导出器从 `.proof` 捕获文件读 farkas 系数行，自动生成对应
  `certificate_sound` 实例定理（替代目前的手写实例）。
- CI（.github/workflows/verify.yml）加 lean 核查步骤。

### 阶段三 a（2026-12-18 已实施）：自动实例化健全性定理

产物：
- `utp-verify/src/smt/proof.rs` 新增 S 表达式解析器与 Farkas 实例发射器：
  - `parse_sexps`：S 表达式 token 化，支持嵌套 let/括号；
  - `collect_lets`：收集全部 let 绑定 → `HashMap<String, Sexp>`；
  - `lin_of`：将表达式递归解析为线性形式 `(系数集, 常量)`, 变量乘变量
    返回 `None`（非线性回退）；
  - `deref_sexp`：在 env 中展开原子引用（处理 `$xN` 引用链）；
  - `row_of_literal`：将一个字面量（比较式或其否定）翻译为
    `FarkasRow { coeffs, op, rhs }`，整数否定加 ±1 偏移；
  - `find_farkas_lemmas`：在证明项树中定位所有
    `((_ th-lemma arith farkas …) …)` 节点；
  - `farkas_theorems`：对每个 farkas 实例发射一个
    `theorem <prefix>_farkas_<n> (vars : Int) (h0 … hn) : False := by omega`；
  - `farkas_lean_file`：组装多条义务的结果为完整 Lean 文件；
  - `CaptureOutput { rendered, raw_parts }`：capture 函数新返回结构，
    携带各义务的原始 Z3 输出供 farkas 发射器消费。
- CLI：`check` / `refine` 新增 `--farkas-out <file>`。
- `lean/transfer_farkas_cert.lean`：从 `transfer_impl_correct refines transfer`
  的 invariants 义务自动生成的 `transfer_correct_impl_invariants_farkas_0`，
  Lean 4.36.0 EXIT 0 核查通过。
- `lean/transfer_check_farkas.lean`：check 义务（纯逻辑关闭，无 farkas 实例），
  文件注释写明 "no farkas instances"，`lean` 也以 EXIT 0 通过。

设计决定（复盘用）：
- `row_of_literal` 的 `(not …)` 分支原先不经 `deref_sexp` 展开内层，
  导致内层为 `$x183` 原子引用时找不到比较算子。修复：所有递归路径均先
  `deref_sexp`，再看 head。
- 生成的定理假设原先写 `(h ≥ 0)` 形式（无绑定器名），Lean 报
  `unexpected token '≥'`。修复：改为 `(h0 : …)` 显式带名绑定器形式。

### 阶段三（2026-12-18 已实施）：流水线闭环

产物：
- `run.py` 在 Z3 验证通过后自动：
  1. 调 `utp-verify check/refine --lean-out` 导出证书
  2. 调裸 `lean <file>` 独立核查（omega）
  3. 若 Lean 返回非 0 退出码，Z3 结果保留但在终结行标记"flagged suspect"
  4. 两轨均通过时终结行显示 `(dual-encoded: Z3 + Lean)`
- 新增 `--no-lean` 旗标，跳过 Lean 步骤（仅 Z3，更快）
- Lean 不可用（找不到可执行）时降级为仅 Z3，不报错
- `.github/workflows/verify.yml` 新增 Lean 步骤：
  - 用 `leanprover/lean-action@v1` 安装 Lean 4（elan）
  - 对 `transfer_req_spec` 重发 check/refine 证书后核查
  - 对仓库已提交的三个 `.lean` 文件跑回归核查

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
| 2026-12-18 | 阶段三 a 落地：`--farkas-out` 自动实例化健全性定理 | ✅ |
| 2026-12-18 | `refine … --farkas-out lean/transfer_farkas_cert.lean` | ✅ 生成 `_farkas_0` 定理 |
| 2026-12-18 | `lean transfer_farkas_cert.lean` | ✅ EXIT 0 |
| 2026-12-18 | `lean transfer_check_farkas.lean`（无 farkas 实例） | ✅ EXIT 0 |
| 2026-12-18 | 全部 5 个 Lean 文件同时 EXIT 0 | ✅ |
| 2026-12-18 | `python run.py --file banking.py --func transfer --req "..."` | ✅ VERIFIED (dual-encoded: Z3 + Lean) |
| 2026-12-18 | `python run.py … --no-lean` | ✅ VERIFIED (Z3 only，Lean 步骤跳过) |
| 2026-12-18 | `check spec.json --proof-out lean/transfer_check.proof` | ✅ 生成证明捕获，summary 显示 rules×N，farkas: none |
| 2026-12-18 | `refine … --proof-out lean/transfer_refine.proof` | ✅ 后置强化/安全义务摘要含 `farkas coefficients: [1 1 1]` |
| 2026-12-18 | `lean UtpCert.lean` — schema + 实例化健全性定理 | ✅ EXIT 0（`decide` 核验 check，`omega` 关闭矛盾） |
| 2026-12-18 | 后台 `lake exe cache get` 失败（旧 lakefile 带 BOM + 旧语法触发解析错误，且 elan 误装 v4.37.1） | 已修复：lakefile 无 BOM 重写；Mathlib 缓存仅阶段二 `UtpCert.lean` 需要，证书文件本身不再依赖 |
| 2026-12-18 | **阶段三 b：WInt 范围假设 + 位运算证书** | |
| 2026-12-18 | `lean_emit` 扩展：`wint_ranges` 生成 `(h_rng_lo_x : x ≥ lo)` / `(h_rng_hi_x : x ≤ hi)` 绑定器；`has_bitwise` 检测 BitAnd/BitOr/BitXor/Shl/Shr；`theorem_block` 在 bitwise=true 时使用 `first \| omega \| (simp_all; omega)` | ✅ `cargo build` 零 error |
| 2026-12-18 | `check examples/wint_test.json --lean-out lean/wint_cert.lean` | ✅ Z3 通过，`wint_cert.lean` 生成 |
| 2026-12-18 | `lean wint_cert.lean`（Lean 4.36.0，w=8 计数器，含范围假设） | ✅ EXIT 0 |
| 2026-12-18 | 探测 `Nat.land / Nat.lor / Nat.xor / Nat.shiftLeft / Nat.shiftRight` 核心可用性 | ✅ 五个名字均在 4.36.0 核心解析；`lean probe_natbw.lean` EXIT 0 |
| 2026-12-18 | `check examples/bitwise_inv_test.json --lean-out lean/bitwise_cert.lean` | ✅ Z3 通过，不变量两条均验证 |
| 2026-12-18 | `lean bitwise_cert.lean`（含 `Int.ofNat(Nat.land …)` 编码，`simp_all;omega` 路径） | ✅ EXIT 0 |
| 2026-12-18 | **阶段三 c：CSP R1–R3 健康性条件 Lean 移植** | |
| 2026-12-18 | `lean/csp_r1_r3.lean` 生成：R1/R2/R3min 定义；通用进程与有界长度进程的健全性实例；`CSPHealthy` 结构体；工具可靠性边界定理 `tool_soundness_boundary`；文档化 R2 可达性缺口（开放研究项） | ✅ EXIT 0 |
| 2026-12-19 | **Mathlib4 安装 + 阶段二遗留：通用符号乘数 Farkas 健全性定理** | |
| 2026-12-19 | `lake update` 拉取 Mathlib4 v4.36.0（rev fc4f59e）及传递依赖（aesop/batteries/Cli 等），`lake exe cache get` 下载 9117 个预编译文件全部解压 | ✅ |
| 2026-12-19 | `lean/UtpFarkas.lean`：`farkas_sound3` 通用 3 行 Farkas 健全性定理（符号系数 a_ij、常数 c_i、乘数 m_i，全为变量）——nlinarith 权重各行，linear_combination 由列消去条件推导 LHS=0，omega 关闭矛盾；`transfer_farkas_generic_instance` 将通用定理实例化为 transfer refine 的 farkas 捕获 | ✅ `lake build UtpFarkas` EXIT 0 |
| 2026-12-19 | **阶段三 d：终止性 / 全正确性 Lean 移植（开放问题 01）** | |
| 2026-12-19 | `lean/termination_cert.lean` 生成：`Reach0` 归纳见证 + `measure_terminates`（强归纳，度量严格递减 ⇒ 到达 0）；`refine_total_sound`（部分精化义务 + 实现存在性证据 ⇒ 规格全正确结论）；`obligations_do_not_imply_total`（无终止证据时义务可被发散反模型满足——工具健全性缺口机器核查）；`termination_by`/结构递归机制演示；`termination_boundary` 汇总定理 | ✅ EXIT 0（Lean 4.36.0 核心，无 Mathlib） |
| 2026-12-19 | Mathlib4 依赖安装启动（lakefile 增依赖 + `lake update` + `lake exe cache get`，后台执行） | ✅ 完成：缓存 9096 文件解压，`lake build Mathlib.Probability.Notation` 6024 jobs 通过 |
| 2026-12-19 | **阶段三 e：高阶程序不可归约性 Lean 移植（开放问题 02）** | |
| 2026-12-19 | `lean/higher_order_cert.lean`：`DHO`（高阶 Design 含回调参数）+ `HORefines`；`Halts` 归纳谓词；`fBad B`（对界 B 内收敛、B+1 发散的分离函数）；`fBad_halts_small`/`fBad_does_not_halt_succ`；`ho_irreducible_to_finite_fo`（对每个有限界 B 均有分离回调 ⇒ 高阶精化不可归约为有限一阶 SMT 族）；`ho_boundary` 汇总定理 | ✅ EXIT 0（Lean 4.36.0 核心，无 Mathlib） |
| 2026-12-19 | **阶段三 f：概率程序 pGCL 嵌入（开放问题 03，需 Mathlib4）** | |
| 2026-12-19 | `lean/pgcl_cert.lean`（Mathlib4 `MeasureTheory`）：`PDesign`（含 Markov 核的概率 Design）；`liftDeterministic`（确定性 UTP Design → Dirac delta pDesign）；`lift_total_mass`（Dirac 核质量 = 1，via `IsProbabilityMeasure`）；`wp` 最弱前置期望；`wp_mono`（奖励单调性）；`wp_dirac`（Dirac 核 wp = 点求值）；`pgcl_embedding_summary` 汇总定理 | ✅ lake build EXIT 0（3694 jobs，含 Mathlib） |
| 2026-12-19 | **阶段三 g：混合系统 HCSP 离散嵌入（开放问题 04，需 Mathlib）** | |
| 2026-12-19 | `lean/hcsp_cert.lean`（Mathlib4 `Analysis.ODE`）：`ContEvolution`（含驻留时间的连续演化段）；`discreteJump`（零驻留时间离散跳转 = HCSP 特例）；`embedDiscrete`（SM 轨迹嵌入为 HCSP 零驻留迹）；`embedDiscrete_all_valid`（所有嵌入演化有效）；`zero_ode_constant`（Mathlib `is_const_of_deriv_eq_zero` → 零 ODE 解为常函数）；`zero_ode_solution`（唯一解 = 初值）；`hcsp_embedding_summary` 汇总定理 | ✅ lake build EXIT 0（5736 jobs，含 Mathlib） |

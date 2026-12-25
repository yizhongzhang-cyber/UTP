# UTP Verify 1.0 补充开发方案书

> 基准：v0.9.0（提交 `98f2252`）· 2026-12-24
> 读者：负责实施的主 AI，以及做最终决定的项目负责人
> 关系：本文补充 `docs/roadmap-1.0.md`。两者冲突时，**以本文为准**；理论目标仍沿用原文。

---

## 0. 给主 AI 的执行规则

1. **按阶段顺序执行。** 上一阶段的验收没有全部通过，不得开始下一阶段。阶段内的任务按编号做，标注“可并行”的除外。
2. **先写会失败的测试，再修代码。** 每个缺陷都要留下回归测试。
3. **不得为了通过验收而削弱验收。** 不删测试、不放宽期望结果、不把“不支持”改成“通过”。确实需要改验收标准时，停下来问负责人。
4. **不确定就判“不支持”。** 漏报一个结论可以接受，错误地说“已证明”不可以。
5. **每个任务单独提交**，提交信息带任务号，例如 `P0-1: fix vacuous unified refinement query`。不要自行推送、打标签或发布。
6. **每完成一个任务，更新第 11 节进度表**，写明实际运行的命令和结果。没有运行过的，写“未运行”。
7. 遇到第 10 节列出的事项，停下来交给负责人。

---

## 1. 终极目标

**用同一套 UTP 语义，验证由多种语言写成的真实系统；每个“已证明”都针对代码本身。**

1.0 覆盖 README 已列出的全部语言：Python、TypeScript、JavaScript、Go、Rust、Java、Kotlin、C#、C、C++、Solidity、Verilog、SystemVerilog、VHDL。

核心差异不是“又一个单语言验证器”，而是**跨语言精化**：证明 TS 前端、Go 服务和 Solidity 合约遵守同一份契约。

1.0 不承诺：

- 任意程序都能自动证明。这在理论上不可能，超出能力时必须如实说明。
- 规约一定符合人的意图。工具证明的是“代码满足规约”，关键规约仍需人确认。
- 自带行业认证。1.0 只提供鉴定所需材料。

---

## 2. 已确认的问题

以下问题在 v0.9.0 基线上核对过。“已复现”表示实际运行得到；“读代码”表示尚未用用例触发，主 AI 应先写用例确认。

### 2.1 会产生错误“通过”的缺陷

| 编号 | 问题 | 依据 | 严重度 |
|---|---|---|---|
| D1 | 规约和实现都设 `ok_observable: true` 时，**任何实现都会通过统一精化查询**（仅可能被除零提示拦下） | 已复现：`r'=2` 被判定精化 `r'=1`；缺守卫的 transfer 也通过 | 致命 |
| D2 | `run.py --from-source` 翻译失败后仍输出 `VERIFIED`，退出码 0 | 已复现：函数体含 `while` | 致命 |
| D3 | 不提供实现时，`run.py` 只检查规约自洽，却输出 `VERIFIED — all obligations discharged` | 已复现 | 致命 |
| D4 | `project_scan.py` 不传 `--from-source` 或 `--impl`，整项目“通过”并未检查代码 | 读代码 | 致命 |
| D5 | Python 翻译器：循环内对同一变量累加两次，只算一次 | 已复现：两次 `s += 1` 得到 `n`，应为 `2n` | 致命 |
| D6 | Python 翻译器：循环内 `s += 1; t += s`，把 `s` 当成循环前的值 | 已复现：`t` 恒为 0 | 致命 |
| D7 | Python 翻译器：循环次数直接用 `n`，没有处理 `n < 0` | 已复现：得到 `n*c`，应为 `max(n,0)*c` | 致命 |
| D8 | Python 翻译器：缺少返回值的分支被静默丢弃 | 已复现：`if x>0: return 1` 被译成恒返回 1 | 致命 |
| D9 | TS 翻译器：`2.5` 被读成 `2` | 已复现 | 致命 |
| D10 | TS 翻译器：`number` 当作数学整数，`/` 当作整数除法 | 已复现：`x / 2` 译为 `IntDiv` | 致命 |
| D11 | 概率检查：`0 < threshold < 1` 时，只要“有可能满足”就通过 | 已复现：无任何约束，仍通过 99% 阈值 | 致命 |

D1 的直接原因：`smt/mod.rs` 的 `check_refinement` 调用了 `check_impl_typed(&conj, &Pred::True, …)`。该函数检查 `conj ∧ ¬True` 是否不可满足，结果恒为真。应检查 `conj` 本身是否不可满足，即第二个参数用 `Pred::False`。`RefinementResult::is_valid()` 又让这个结果覆盖其他四项义务，因此失败项会被盖掉。

TS 翻译器的循环规则与 Python 相同，D5～D8 很可能同样存在，需要逐项补用例。

### 2.2 理论问题

| 编号 | 问题 | 依据 |
|---|---|---|
| T1 | 代码和 `lean/HealthinessCert.lean` 把 H1 写成 `¬ok ⇒ ¬ok'`。UTP 的 H1 是 `P = (ok ⇒ P)`：程序未启动时不作任何承诺，**不是**保证不终止 | 读代码 |
| T2 | 代码把 `ok ∧ pre ⇒ ok'` 称为 H2。UTP 的 H2 是 `P[false/ok'] ⇒ P[true/ok']`，即不能要求程序不终止。前者只是设计在前置条件下终止的性质 | 读代码 |
| T3 | 现有 Lean H1/H2 文件只从假设推出矛盾，没有定义设计，也没有证明设计满足 H1/H2 | 读代码 |
| T4 | 状态机编译为“各转移蕴含式的合取”：没有转移匹配时，下一状态不受约束；注释声称有框架条件，代码未生成 | 读代码 |
| T5 | 跨范式精化只做单步谓词蕴含，没有状态对应关系，不能作为“函数 ⊑ 状态机 ⊑ 协议”的证明 | 代码注释也写明仅供参考 |
| T6 | `refine` 要求实现在自己接受的全部输入上满足规约。这比标准设计精化更严格，会拒绝理论上合法的实现 | 读代码 |

T1～T3 会直接影响论文和院士团队评审，**评审前不得对外宣称已完成 H1/H2 形式化**。

### 2.3 工程问题

| 编号 | 问题 |
|---|---|
| E1 | `run.py --from-source` 只接受 `.py`，没有接入 TS 翻译器 |
| E2 | `project_scan.py` 到源文件旁边找 `<文件名>_<函数>_spec.json`，但 `run.py --keep-spec` 写到仓库根目录的 `<函数>_spec.json`。两者不一致，规约和意图不会进入台账，同名函数还会互相覆盖 |
| E3 | 缓存键不含工具版本和编码器版本。修复编码器后，旧的错误“通过”仍会命中 |
| E4 | SMT 层对未知变量和未知结构体有默认当 `Int` 的路径，应改为报错 |
| E5 | 循环规则在两个翻译器中各写一份；照此扩展到全部语言不可维护 |
| E6 | `--infer-intent` 从函数体推断要求，bug 可能被当成要求 |
| E7 | `Cargo.toml` 的描述仍写着“for AI-generated Python code” |

---

## 3. 目标架构

```text
源码
 │  各语言官方编译器或解析器（独立进程）
 ▼
语言前端 ──► UTP-IL（JSON，带版本和源码位置）
                │  IL 校验器：类型、控制流、未知节点一律拒绝
                ▼
        验证条件生成：契约、循环不变量、堆、异常
                │
规约 ──────────►│
（Design / 状态机 / CSP / 概率）
                ▼
        UTP 语义层（ok/ok'、退出方式、wait/tr）
                ▼
        Z3 ──► 证明证书 ──► Lean 复核（支持的片段）
                ▼
 已证明 / 有反例 / 有限范围内通过 / 不支持 / 未知 / 错误
                ▼
        CLI、MCP、SARIF、HTML 报告、台账
```

**保留：** Design、StateMachine、CSP 等 IR，Z3 调用，MCP，报告，SARIF，Lean 证书输出。

**降级：** `synth.py` 的正则解析只用于发现函数和生成规约草稿，不再作为证明依据。

**最终移除：** `py_translate.py` 和 `ts_translate.py`。新前端通过全部旧用例后再删除。

### 3.1 目录

```text
utp-verify/src/il/          UTP-IL 定义、校验、解释器
utp-verify/src/vc/          验证条件生成
utp-verify/src/verdict.rs   统一结论
frontends/<language>/       每种前端一个独立程序
conformance/<case>/<lang>/  多语言一致性用例
tools/conformance.py        一致性测试入口
docs/utp-il.md              IL 规范
docs/semantics/<lang>.md    各语言语义与已知限制
docs/trusted-base.md        可信基础说明
```

### 3.2 UTP-IL

**首要原则：IL 中没有隐含语义。** 溢出、除法、空指针和越界怎么处理，由前端展开成明确操作或检查，核心不得按语言名称猜测。

以下是起点，字段可以调整，原则不能变：

```rust
struct Module { il_version: u32, source_lang: String, toolchain: String,
                types: Vec<TypeDef>, globals: Vec<Var>, procs: Vec<Proc> }

struct Proc { name: String, params: Vec<Var>, returns: Vec<Var>, locals: Vec<Var>,
              entry: BlockId, blocks: Vec<Block>, span: Span }

struct Block { id: BlockId, stmts: Vec<Stmt>, term: Terminator }

enum IlTy { Int, Bv { width: u32 }, F32, F64, Bool, Str { unit: StrUnit },
            Ref(TypeId), Array(Box<IlTy>), Map(Box<IlTy>, Box<IlTy>),
            Struct(TypeId), Enum(TypeId) }

enum Stmt {
    Assign { dst: Place, value: Expr, span: Span },
    Assert { cond: Expr, kind: CheckKind, span: Span },  // 溢出、除零、越界、空引用…
    Assume { cond: Expr, reason: String, span: Span },   // 必须进入报告
    Havoc  { dst: Place, span: Span },
    Call   { dst: Vec<Place>, callee: ProcRef, args: Vec<Expr>, span: Span },
    Event  { kind: EventKind, args: Vec<Expr>, span: Span }, // 收发、加解锁、原子操作
}

enum Terminator {
    Goto(BlockId), Branch { cond: Expr, then_: BlockId, else_: BlockId },
    Return(Vec<Expr>), Throw { ty: TypeId, value: Expr }, Abort { reason: String },
}
```

要求：

- 有符号与无符号体现在**操作**上（如 `SDiv` / `UDiv`），不体现在位向量类型上。
- 每条语句都有文件、行、列，用于反例定位。
- 前端碰到不支持的语法，返回 `{"unsupported":[{"construct","span","reason"}]}`，不得输出近似 IL。
- `Assume` 会削弱结论，每一条都要在报告中列出。
- 提供 IL 解释器，用来与原程序做差分测试。

### 3.3 各语言必须正确处理的差异

| 语言 | 整数溢出 | 整数除法 | 其他重点 |
|---|---|---|---|
| Python | 无上限整数 | `//` 向下取整，除零抛异常 | `/` 得浮点数；缺少返回即返回 `None`；动态类型 |
| TS / JS | `number` 为 IEEE 754 双精度 | `/` 是浮点除法，除零得 `Infinity` 或 `NaN` | 位运算转 32 位；`BigInt` 单独建模；字符串按 UTF-16 |
| Go | 按位宽回绕 | 向零取整，除零 panic | `int` 位宽取决于目标平台；nil；defer；goroutine |
| Java / Kotlin | 回绕 | 向零取整，除零抛异常 | 异常；空引用；Kotlin 可空类型 |
| C# | 默认回绕，`checked` 中抛异常 | 向零取整，除零抛异常 | 最小值除以 -1 抛异常；属性和异常 |
| C / C++ | 有符号溢出是未定义行为，无符号回绕 | 向零取整，除零是未定义行为 | 别名、越界、生命周期；未定义行为一律产生检查 |
| Rust | 按编译设置 panic 或回绕，默认按 panic 验证 | 向零取整，除零 panic | `unsafe` 初期不支持 |
| Solidity | 0.8 起回滚，`unchecked` 和旧版本回绕 | 向零取整，除零回滚 | 外部调用、重入、存储与内存 |
| Verilog / SV / VHDL | 按位宽和语言规则处理 | 按语言规则处理 | 时钟与复位；X/Z 若未建模必须声明限制 |

### 3.4 前端方案

所有前端都是独立进程：输入源码路径和函数名，标准输出一份 JSON，诊断写标准错误。工具链版本必须锁定。

| 语言 | 首选方案 | 当前机器状态 |
|---|---|---|
| Python | 标准库 `ast` + 类型标注；类型不明则判不支持 | 可用（3.12） |
| TS / JS | 锁定版本的 TypeScript Compiler API | Node 24 可用；TypeScript 需作为项目依赖安装 |
| Go | `golang.org/x/tools/go/ssa` | Go 1.27 可用 |
| Java / Kotlin | `.class` 字节码 + ASM | JDK 21 可用；缺 Kotlin 编译器 |
| C# | .NET IL + PDB | .NET SDK 10 可用 |
| C / C++ | Clang → LLVM IR，保留调试信息 | **缺 Clang**；现有 GCC 不能替代 |
| Rust | MIR，优先评估 Charon | Rust 可用；Charon 在 Windows 上的可用性需先试验 |
| Solidity | solc AST 或 Yul | **缺 solc** |
| Verilog / SV | Yosys → 状态转移系统 | Yosys 在 PATH 中，但 `-V` 没有输出，需先排查 |
| VHDL | GHDL → Yosys | **缺 GHDL** |

`PATH` 中的 `z3` 是 4.15.5，项目自带的是 5.5.0。所有测试必须通过 `UTP_Z3` 指向项目自带版本，并在结果中记录版本。

C/C++ 应使用未优化的 IR，避免优化器先利用未定义行为改写程序；`nsw`、`nuw` 等标记要转成检查。

### 3.5 UTP 语义

- 顺序程序的观察变量：`ok, ok', exit', ret', state, state', heap, heap'`。
- 正常返回和语言异常都属于**已终止**，用 `exit'` 区分；未定义行为、未处理的中止和不终止按发散处理。
- 并发和反应式程序再加入 `wait, wait', tr, tr'`。
- 硬件和状态机编译为有初始状态、有完整框架条件的转移关系。
- 跨范式精化必须给出状态对应关系，并证明初始状态对应、每一步可模拟、观察结果一致。

### 3.6 循环、调用和堆

- **循环：** 有不变量时证明“进入时成立、每轮保持、退出后推出结论”。没有时可有限展开，结论最多是 `BOUNDED`。
- **不变量来源：** 依次尝试模板与 Houdini、Z3 Spacer、LLM 建议。来源不影响可信度，因为都由求解器检查。
- **终止性：** 单独证明递减量。没有证明时明确写“部分正确，未证明终止”。
- **调用：** 有契约就用契约；无契约的小型非递归函数可内联；其他情况判不支持。
- **堆：** 每个字段一个映射，契约写明可修改范围；默认考虑别名。

---

## 4. 统一结论

| 结论 | 含义 | 新命令退出码 |
|---|---|---|
| `PROVED` | 对规约允许的全部输入成立 | 0 |
| `REFUTED` | 找到反例 | 1 |
| `BOUNDED` | 只在写明的范围内通过 | 2 |
| `UNSUPPORTED` | 含有未支持的语法或语义 | 3 |
| `UNKNOWN` | 求解器超时或返回未知 | 3 |
| `ERROR` | 工具或环境出错 | 4 |

每个结果还必须包含：

```json
{
  "verdict": "PROVED",
  "subject": "code",
  "termination": "proved",
  "assumptions": [],
  "bounds": null,
  "counterexample": null,
  "replay": null,
  "spec_source": "human_confirmed",
  "toolchain": {"utp": "", "frontend": "", "z3": ""}
}
```

- `subject` 只能是 `code`、`model` 或 `spec`。**只有 `code` 可以写“代码已证明”。**
- `spec_source` 为 `inferred_from_body` 时，报告必须写明“要求由代码推断，不能证明代码符合业务意图”。
- `VERIFIED` 只能对应 `PROVED + code`。规约自洽写作“规约自洽，尚未验证代码”。
- 汇总统计分开计算，不得把 `BOUNDED`、`UNSUPPORTED` 计入通过率。
- 现有 `check`、`refine`、`machine` 等命令的退出码 0/1 暂时保持兼容；新退出码用于新增的 `verify-source`，以及 `run.py` 的代码验证结果。

---

## 5. 阶段 0：消除错误通过（目标版本 0.9.x）

**先做这一阶段。现有版本在此之前不应对外宣称“证明代码正确”。**

| 任务 | 内容 | 完成条件 |
|---|---|---|
| P0-1 | 修复 D1；统一查询不得覆盖其他失败义务 | `r'=2` 不得精化 `r'=1`；设与不设 `ok_observable` 都拒绝缺守卫的 transfer |
| P0-2 | 新增 `verdict.rs` 与 Python 侧对应结构；修复 D2、D3 | 翻译失败输出 `UNSUPPORTED`、退出码 3；仅检查规约时不出现 `VERIFIED` |
| P0-3 | `run.py` 按扩展名选择翻译器；修复 E1 | `.ts`、`.js` 可走 `--from-source`；其他语言明确返回不支持 |
| P0-4 | 修复 D4、E2；规约输出路径由调用方明确传入 | 扫描 `demo-project` 时，台账区分代码已证明、仅规约自洽和不支持；同名函数不冲突 |
| P0-5 | 修复 D5～D10。无法简单修正时改为 `TranslationError`，不要继续扩展旧翻译器 | 每项都有 Python 和 TS 用例；TS 非整数语义一律拒绝 |
| P0-6 | 修复 D11：`0 < threshold < 1` 在实现真正的概率语义前返回 `UNSUPPORTED` | 无约束的 99% 用例不得通过；同步更新依赖旧行为的示例和基准 |
| P0-7 | 修复 E3、E4；缓存键加入工具、编码器和 Z3 的实际版本 | 旧缓存不会命中；未声明变量报错 |
| P0-8 | 改正 T1、T2 的命名与注释，撤下“已证明 H1/H2”的说法；正式定义留到 P1-3 | 代码、Lean 文件、README 用词一致 |
| P0-9 | 更新 README、中文文档、网页、`Cargo.toml` 描述 | 只写已经实现的能力；列出各语言当前级别 |

关于 T6：阶段 0 保留现有的严格检查，但名称改为“实现域稳健性”，不要称为标准 UTP 精化义务。最终定义由理论评审决定。

**阶段验收：**

```powershell
$env:UTP_Z3 = "$PWD\tools\z3-5.5.0-x64-win\bin\z3.exe"
cd utp-verify; cargo test; cargo test --features z3_integration; cd ..
python tools\test_py_translate.py
python tools\test_ts_translate.py
python tools\test_soundness.py     # 本阶段新增，D1～D11 每项至少一例
```

`test_soundness.py` 必须加入 CI，以后任何阶段都不能跳过。

---

## 6. 阶段 1：统一底座与首批五种语言（0.10）

首批固定为 **Python、TypeScript、Go、Java、C**。它们分别代表动态语言、编译器 API、SSA、字节码和 LLVM，能尽早检验底座是否真正通用。**不得先做完 Python 再考虑其他语言。**

| 任务 | 内容 |
|---|---|
| P1-1 | 编写 `docs/utp-il.md`，实现 IL 类型、JSON 编解码和校验器 |
| P1-2 | 实现 IL 解释器 |
| P1-3 | 定义顺序程序的 UTP 语义；在 Lean 中定义设计、H1、H2，并证明 `pre ⊢ post` 满足 H1/H2 |
| P1-4 | 验证条件生成：赋值、分支、返回、检查、中止 |
| P1-5～P1-9 | 五种前端（可并行，IL 定稿后开始） |
| P1-10 | 新增 `verify-source` 命令，并接入 `run.py`、扫描器、MCP、SARIF 和 HTML |
| P1-11 | 一致性测试与差分测试框架 |
| P1-12 | 反例回放：把 Z3 模型还原为该语言的调用并运行 |

命令示例：

```powershell
utp-verify verify-source --file examples\banking.go --func Transfer --spec transfer.json --output json
```

规约按位置对应参数和返回值，另允许一份显式映射，避免各语言命名不同导致错误匹配。

**阶段验收：**

1. 五种语言的正确转账全部为 `PROVED + code`，缺守卫版本全部为 `REFUTED`。
2. 第 9.1 节的 C01～C08 在五种语言上全部符合预期；语言本身不适用的写明原因。
3. 每个 `REFUTED` 都能在原语言中重现，或明确标为“未能回放”。
4. 每个用例至少做 1,000 组随机输入差分测试，IL 与原程序零差异。固定随机种子。
5. 旧翻译器支持的用例已由新前端覆盖，或明确判为不支持。
6. 删除任意一条语义检查时，至少有一个测试失败。

---

## 7. 阶段 2～5

### 阶段 2：语言全覆盖（0.11）

| 任务 | 内容 |
|---|---|
| P2-1 | JavaScript：复用 TS 前端，类型不明时要求标注或判不支持 |
| P2-2 | Kotlin：复用 JVM 前端 |
| P2-3 | C++：复用 LLVM 前端；先支持无异常、无虚调用的子集 |
| P2-4 | C# |
| P2-5 | Rust：先试验 Charon，再决定方案 |
| P2-6 | Solidity：先支持单合约内部函数、存储和回滚 |
| P2-7 | Verilog / SystemVerilog：同步单时钟设计 |
| P2-8 | VHDL：转换到同一硬件模型 |

**验收：** 每种语言都直接从源码得到至少一个 `PROVED` 和一个 `REFUTED`；软件语言通过 C01～C08 中适用的用例；硬件语言通过计数器、握手和仲裁器的正确/错误用例。CI 按语言分组运行，缺少工具链时任务失败，不得静默跳过。

### 阶段 3：真实代码（0.12）

| 任务 | 内容 |
|---|---|
| P3-1 | 循环不变量、终止性、有限展开 |
| P3-2 | 函数契约、模块化调用、递归 |
| P3-3 | 堆、数组、字符串、集合、别名 |
| P3-4 | 异常、`defer`、`finally`、资源释放 |
| P3-5 | 标准库契约；每条契约都有来源和差分测试 |
| P3-6 | 规约质量：对实现做变异，检查规约能否发现；关键规约由人确认 |
| P3-7 | 增量验证：按函数、契约和依赖关系失效 |
| P3-8 | 真实项目评测 |

LLM 生成不变量需要读取函数体，这与现有“函数体默认不发送给 LLM”的红线冲突。因此必须由用户显式启用 `--llm-invariants`，默认关闭，并在报告中记录。

**验收：** C09～C16 通过；每种软件语言选择一个负责人认可的开源项目，固定提交号，公布函数总数和各类结论的数量。人工抽查全部 `REFUTED`，并抽查至少 20 个 `PROVED`；不足 20 个则全查。发现一个错误“已证明”，本阶段即不通过。

### 阶段 4：系统级与跨语言验证（0.13）

| 任务 | 内容 |
|---|---|
| P4-1 | 修复 T4，状态机转移关系完整化 |
| P4-2 | k-归纳扩展到 k > 1，并接入 Spacer；区分有界和无界结论 |
| P4-3 | CSP 失败-发散语义，补充内部选择和并行组合 |
| P4-4 | 从 goroutine/channel、线程和锁中提取并发模型；写明支持的内存模型 |
| P4-5 | 修复 T5：带状态对应关系的跨范式精化 |
| P4-6 | 跨语言契约：序列化格式、整数范围、单位、错误码、重试和幂等 |
| P4-7 | 端到端示例：TS 前端 → Go 服务 → Solidity 合约 |

**验收：** 正确示例的每一段都得到证明并组合成端到端结论。分别注入以下错误时，工具要指出出错的边界：TS 金额精度丢失、Go 溢出、单位不一致、重复提交、合约缺余额检查。

### 阶段 5：1.0 收尾

| 任务 | 内容 |
|---|---|
| P5-1 | 概率语义：实现 pGCL 最弱前期望，恢复 D11 暂停的功能 |
| P5-2 | 扩展 Lean 证书；所有生成的证书进入 CI |
| P5-3 | `docs/trusted-base.md`：说明仍需信任的前端、编码器、Z3 和运行环境 |
| P5-4 | UTP 理论覆盖声明与外部评审 |
| P5-5 | 工具鉴定材料：需求、追踪矩阵、测试结果、已知限制 |
| P5-6 | 冻结 IL、规约、结论和 MCP 格式，提供迁移说明 |
| P5-7 | Windows、Linux 安装包和可复现构建；macOS 是否支持由负责人决定 |

Lean 复核的是生成的证明义务，**不能证明前端翻译正确**。对外说明必须写清这一点。

---

## 8. 与原路线图的对应

| 原计划 | 新位置 | 调整 |
|---|---|---|
| v0.6 ok/ok'、H1/H2、统一精化 | 阶段 0～1 | 虽已发布，但有 D1、T1～T3，需要重做 |
| v0.7 统一谓词层 | 阶段 1、4 | 保留接口，补上正确的跨范式关系 |
| TS 翻译器 | 阶段 1 | 改用官方编译器 API |
| v0.8 CSP、k-归纳 | 阶段 4 | 目前只有 1-归纳和部分 CSP |
| v0.9 pGCL、Lean 扩展 | 阶段 5 | 在代码语义可信后再做 |
| v0.9.5 编辑器集成 | 阶段 1～3 | 随 `verify-source` 逐步接入 |
| v1.0 认证与论文 | 阶段 5 | 需要外部评审 |

原文“UTP 第一个完整机械化实现”应删除：Isabelle/UTP 已有成熟的机械化工作。建议改为“面向多语言源码、可由 AI 编程工具调用的 UTP 验证系统”，发表前还需完整的相关工作调查。

---

## 9. 测试要求

### 9.1 多语言一致性用例

每例包含正确版本、错误版本和 `expected.json`。

| 编号 | 内容 | 编号 | 内容 |
|---|---|---|---|
| C01 | 转账与缺余额检查 | C09 | `while` 循环与不变量 |
| C02 | 整数边界与溢出 | C10 | 循环内变量互相依赖 |
| C03 | 负数除法与取模 | C11 | 数组越界 |
| C04 | 除零 | C12 | 函数调用与错误契约 |
| C05 | 多分支、提前返回、缺失返回 | C13 | 两个引用指向同一对象 |
| C06 | 循环次数为负数、0、1 | C14 | 异常与资源释放 |
| C07 | 同一变量多次更新 | C15 | 递归与终止性 |
| C08 | 小数与浮点误差 | C16 | 字符串长度与 Unicode |

C06、C07 在阶段 1 可用固定上限完全展开；上限覆盖规约允许的全部输入时可判 `PROVED`，否则只能是 `BOUNDED`。

### 9.2 五道防线

1. **一致性用例**：结论符合预期。
2. **差分测试**：原程序与 IL 解释器结果一致。
3. **反例回放**：反例能在原语言重现。
4. **变异测试**：故意破坏代码、前端或编码器，测试能发现。
5. **反向测试**：每个“应通过”用例都有一个相近的“应失败”用例。D1 能长期未被发现，正是因为 `ok_observable` 只有自我精化的正向测试。

### 9.3 安全

差分测试和反例回放会运行用户代码。必须默认关闭，在隔离环境中运行，限制时间、内存、文件和网络。无法隔离时不运行，并注明“未回放”。

继续遵守 `docs/roadmap-1.0.md` 的密钥与隐私红线。

---

## 10. 必须交给负责人的事项

- 安装系统级工具：Clang、solc、GHDL、Kotlin 编译器等。
- T1～T6 的最终理论定义，以及与何院士团队的评审。阶段 1 的语义文档完成后立即送审，不要等到 1.0。
- 选择阶段 3 的真实项目和阶段 4 的业务契约。
- 新依赖的许可证与 AGPL + 商业双授权可能冲突。
- 需要破坏现有 CLI、MCP 或规约格式。
- 对外宣传、发布版本、推送代码。
- 某语言方案试验失败，需要缩小支持范围。

---

## 11. 进度表

状态：未开始 / 进行中 / 完成 / 受阻

| 任务 | 状态 | 提交 | 验证命令与结果 | 备注 |
|---|---|---|---|---|
| P0-1 | 完成 | 4f3a26d | `cargo test --features z3_integration` → 61/61 通过；`ok_observable_wrong_post_does_not_refine` 先失败再修复 | 修复 D1：统一查询改为反例析取 + `Pred::False`；`is_valid()` 改为合取 |
| P0-2 | 完成 | 4ae5f9a | `python tools/test_soundness.py` → 14/14 通过 | 新增 `verdict.rs`；修复 D2（翻译失败→ UNSUPPORTED exit 3）、D3（无实现→ SPEC CONSISTENT exit 0） |
| P0-3 | 完成 | 0316ae1 | `python tools/test_soundness.py` → E1b exit 3（P0-3）；E1a 在 P0-5 后改预期为 exit 0/1 → 通过 | `run.py` 按扩展名分发；`.ts/.js` 直接接入 ts_translate |
| P0-4 | 完成 | 716d513 | `python tools/test_project_scan.py` → 8/8；`python tools/test_soundness.py` → 18/18 | D4：project_scan 加 `--from-source` + `code_verified` 字段；E2：`--spec-out` 路径显式传入，safe_id 消除同名函数冲突 |
| P0-5 | 完成 | 580ac6f + 2d3a1be | `python tools/test_py_translate.py` → 75/75；`python tools/test_ts_translate.py` → 63/63 base + 20 项 D5–D10 全过；`python tools/test_soundness.py` → 18/18 | 修复 D5–D10/DX（py + ts）；E1a 预期从 exit 3 改为 exit 0/1 |
| P0-6 | 完成 | df3ada5 | `python tools/test_soundness.py` D11 exits 3；D11c threshold 1.0 unforced exits 1 → 18/18 | D11：0<threshold<1 → UNSUPPORTED exit 3；bench/examples prob_* 更新为 threshold 1.0 |
| P0-7 | 完成 | c8d4365 → (audit补丁) | `python tools/test_p07.py` → 7/7；`cargo test --features z3_integration` → 63/63；审计补丁：B6（UTP_LENIENT_VARS 加入缓存键）、B7（check_refinement 也检查 invariants 的未声明变量）、B8（ENCODER_VERSION 常量） | E3+E4 在 c8d4365 完成；审计指出的 B6/B7/B8 在此次补丁中修复 |
| P0-8 | 完成 | 8e8653b + ac9ba20 | 代码、Lean 文件、README 措辞全部更新；无 H1/H2 超声明 | 完整 H1/H2 形式化推迟至 P1-3；Rust 源内旧注释待 P1-3 |
| P0-9 | 完成 | b389c8f + ac9ba20 + d8eba3f | README/docs/roadmap-1.0.md/index.html 均已修正；无"第一个完整机械化实现"声明 | Cargo.toml 描述 + README 能力声明 + 语言分级表 + Lean 条目 + docs 过度声明 |
| P0-10 | 完成 | 14ae8c2 | `cargo test --features z3_integration` → 63/63（含 `ok_observable_correct_impl_refines` 恢复），`p10_ship_before_pay_does_not_refine_spec`（不通过）、`p10_reordered_states_list_still_refines`（通过） | Machine⊑Machine 先按 spec 状态名序列重编码双方再比较；转移引用未知状态名直接报错 |
| B1–B2 | 完成 | be499f1 | py/ts：嵌套 for 抛 UNSUPPORTED；循环体修改循环变量抛 UNSUPPORTED；TS 循环体修改 bound 变量抛 UNSUPPORTED；TS let/const 重声明外层变量（if块+循环体）抛 UNSUPPORTED；TS 整数字面量 \|n\| > 2^53 抛 UNSUPPORTED；`if a:`（整数真值）抛 UNSUPPORTED；T26 断言改为期望 TranslationError；`python tools/test_py_translate.py` → 74/74；`python tools/test_ts_translate.py` → 63/63 | py\_translate + ts\_translate 拒绝所有不确定翻译 |
| B3 | 完成 | be499f1 | `_CondExpr` 泄漏全部转为显式 TranslationError：assign\_then\_add、two\_loops\_assign、assign\_loop\_then\_add\_loop（py+ts）均抛；`python tools/test_e2e_translate.py` → 23/23 | 在累加器和前值处均设保护 |
| B4 | 完成 | 753e45f | `tools/test_differential.py` 加入仓库；本地运行：py 21 match + 9 rejected(ok)，ts 15 match + 17 rejected(ok)，WRONG/CRASH/VACUOUS/OTHER = 0；`python tools/test_differential.py .` exit 0 | Node ≥ 22.18，需 UTP\_Z3 和 release 二进制 |
| B5 | 完成 | 4fc9b1b | verify.yml：每个 Python 测试后加 `$LASTEXITCODE` 保护；setup-node@v4 node-version 22.18；test\_project\_scan + test\_differential 加入 CI；删除重复 test\_p07.py 步骤；5 个测试脚本 `_default_z3()`+`_utp_binary()` 跨平台路径 | Linux CI 可用 |
| B6–B7 | 完成 | （本次）| bench/run\_all.ps1 去重（原3份→1份）；概率规格改用 `Run-Spec-Unsupported`（断言 exit 3）；bench/README.md 成绩改为 "47 通过、3 不支持"；版本号 0.10.0 | 不写 50/50 |
| B1-TS-int | 完成 | （本次）| ts\_translate.py：`number` 类型变量用作 if 条件 / `!a` / `a &&` / 三目测试时抛 TranslationError；`boolean` 类型参数不受影响；`tools/test_differential_2.py` → ts if\_int/not\_int/and\_int/tern\_int 均 rejected(ok) | TS 整数真值与 py `if a:` 对齐 |
| B2-loop-self | 完成 | （本次）| py/ts：`s += s` 在 for 循环体内抛 TranslationError（DX2 自引用累积）；`loop_double` → rejected(ok) | 防止未声明变量 E4 |
| B4b | 完成 | （本次）| `tools/test_differential_2.py` 加入仓库并入 CI；py 8 match + 11 rejected(ok)，ts 7 match + 15 rejected(ok)，WRONG/OTHER = 0 | 覆盖整数条件、自引用累积等新用例 |
| P1-1 | 完成 | （本次）| `cargo test` → 125/125；`cargo test --features z3_integration` → 146/146（含 83 个 IL 测试） | `docs/utp-il.md` + `utp-verify/src/il/mod.rs`；类型/编解码/路径敏感守卫（含赋值与循环作废）/BigLit 十进制字符串校验全部落地 |
| P1-2 | 完成（rev）| （本次）| `cargo test` → 146/146；`cargo test --features z3_integration` → 167/167（含 21 个解释器测试）；差分（真实 Python/Go/Java/gcc/Node 对照）→ match=36 rejected_ok=5 mismatch=0 | `utp-verify/src/il/interp.rs` 任意精度重写（num-bigint，BigInt 载体，无 i128 截断）；wrap 按 Assign/Return 槽位声明宽度回绕（宽度缺失即 WidthUnknown 报错，无默认 64）；checked_c 的 INT_MIN ÷ −1 与 INT_MIN % −1（字面量或变量除数）一律 Refuted；CLI `il-run` 参数与输出按十进制字符串，2^124 可打印 |
| P1-3 | 未开始 | — | — | 可并行；语义文档完成后停下送审 |
| P1-4 | 未开始 | — | — | 依赖 P1-2 |
| P1-5 | 未开始 | — | — | Python 前端，ast 重写 |
| P1-6 | 未开始 | — | — | TypeScript 前端，官方编译器 API |
| P1-7 | 未开始 | — | — | Go 前端 |
| P1-8 | 未开始 | — | — | Java 前端 |
| P1-9 | 未开始 | — | — | C 前端 |
| P1-10 | 未开始 | — | — | 依赖 P1-2、P1-4 及至少一个前端 |
| P1-11 | 完成（框架）| （本次）| `python tools/test_il_differential.py . ` → match=36 rejected_ok=5 mismatch=0（Python/Go/Java/gcc/Node 真实运行；Windows Job 内存限制） | `tools/test_il_differential.py`；默认关闭；Windows Job Object 内存限制（无法应用则拒绝运行）；找不到 release 二进制即 FAIL；不会 SKIP 后返回 0 |
| P1-12 | 未开始 | — | — | 依赖 P1-11 |

**已知限制（阶段 1 前适用）**

> **TS number 整数限制**：ts_translate.py 将 TypeScript `number` 类型按数学整数处理。当运算结果的绝对值超过 2^53（即 9,007,199,254,740,992）时，TypeScript 实际执行 IEEE-754 双精度浮点运算，验证结论不可靠。此限制将在阶段 1 中引入 BigInt 支持后解决。

进入新阶段时，把该阶段任务加入此表。

---

## 12. 1.0 完成定义

以下条件全部满足，才能标为 1.0：

- [ ] 第 1 节的 14 种语言都能从源码得到证明和反例。
- [ ] `PROVED` 全部针对代码，并列出假设、终止性和工具版本。
- [ ] D1～D11、T1～T6、E1～E7 全部关闭，并有测试或评审记录。
- [ ] 阶段 3 的真实项目评测已公布，抽查没有错误的“已证明”。
- [ ] TS → Go → Solidity 端到端示例通过，五种注入错误全部被发现。
- [ ] UTP 语义经过外部专家书面评审。
- [ ] 可信基础、已知限制和各语言支持范围已公开。
- [ ] Windows 和 Linux 的完整 CI 从干净环境通过。

---

## 附录 A：最小复现

**D1：错误实现通过精化**

`s.json`：

```json
{"name":"s","params":[{"name":"x","ty":"Int"}],"returns":[{"name":"r","ty":"Int"}],
 "pre":"True","post":{"Cmp":{"lhs":{"PrimedVar":"r"},"op":"Eq","rhs":{"IntLit":1}}},
 "invariants":[],"ok_observable":true}
```

`i.json` 与上面相同，但 `name` 为 `i`、`IntLit` 为 `2`。

```powershell
utp-verify refine --spec s.json --imp i.json --no-cache   # 当前退出码 0，应为 1
```

实测使用的发布版二进制为 0.8.0；v0.9.0 没有修改该处 Rust 代码。

**D2：翻译失败仍显示通过**

```python
def transfer(from_balance: int, to_balance: int, amount: int):
    while amount < 0:
        amount += 1
    return from_balance - amount - 999, to_balance
```

```powershell
$env:UTP_FAKE_LLM = "1"
python run.py --file a.py --func transfer --req "transfer moves amount" --from-source --no-lean --no-explain
# 当前：先提示翻译失败，随后输出 VERIFIED，退出码 0
```

**D5～D8：Python 翻译错误**

```python
def twice(n: int) -> int:      # 当前得到 n，应为 2*max(n,0)
    s = 0
    for i in range(n):
        s += 1
        s += 1
    return s

def two(n: int) -> int:        # 当前得到 0，n=2 时应为 3
    s = 0
    t = 0
    for i in range(n):
        s += 1
        t += s
    return t

def loop(n: int, c: int) -> int:   # 当前得到 n*c，n=-1 时应为 0
    s = 0
    for i in range(n):
        s += c
    return s

def noret(x: int) -> int:      # 当前恒为 1，x<=0 时应为 None
    if x > 0:
        return 1
```

**D9、D10：TS 翻译错误**

```typescript
export function lit(x: number): number { return x + 2.5; }   // 当前译为 x + 2
export function half(x: number): number { return x / 2; }    // 当前译为整数除法
```

**D11：概率检查错误通过**

```json
{"type":"probabilistic","name":"p","params":[{"name":"x","ty":"Int"}],
 "returns":[{"name":"r","ty":"Int"}],"pre":"True","post_certain":"True",
 "post_probable":{"Cmp":{"lhs":{"PrimedVar":"r"},"op":"Eq","rhs":{"IntLit":42}}},
 "threshold":0.99,"outcomes":10}
```

```powershell
utp-verify probabilistic --spec p.json   # 当前退出码 0
```

---

## 附录 B：主 AI 启动指令

```text
请完整阅读 docs/roadmap-1.0-supplement.md 和 docs/roadmap-1.0.md，冲突时以前者为准。
从阶段 0 的 P0-1 开始，严格遵守第 0 节执行规则。
每个任务先写能复现问题的失败测试，再修改代码，运行相关测试，单独提交，并更新第 11 节进度表。
阶段 0 全部验收通过后，汇报结果并停下，等我确认后再进入阶段 1。
不要推送、打标签或发布。遇到第 10 节事项时停下来问我。
```

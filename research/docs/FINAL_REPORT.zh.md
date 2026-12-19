# UTP Verify — 项目完整最终文档

基于何积丰（He Jifeng）与 Tony Hoare 的 **UTP（Unifying Theories of Programming）理论**构建的通用软件形式化验证工具。面向 AI 生成代码（vibe coding）的验证场景：给定函数签名与自然语言需求，工具通过 LLM 合成 UTP 规约，再用 Z3 SMT 求解器做数学证明——要么证明代码满足需求，要么给出具体反例。

> 定位：**测试是抽样，本工具是对全部输入空间的证明。** 同时它本身可作为 MCP skill 被其它 AI agent（Cursor、Claude Code、Codex CLI）调用。

---

## 目录

1. [架构总览](#1-架构总览)
2. [支持的语言](#2-支持的语言)
3. [验证类型与命令](#3-验证类型与命令)
4. [规约 JSON 格式详解](#4-规约-json-格式详解)
5. [数据类型全集](#5-数据类型全集)
6. [谓词与表达式全集](#6-谓词与表达式全集)
7. [验证能力全集](#7-验证能力全集)
8. [输出格式](#8-输出格式)
9. [Python 管线与 AI 功能](#9-python-管线与-ai-功能)
10. [周边工具](#10-周边工具)
11. [测试矩阵与 CI](#11-测试矩阵与-ci)
12. [文件布局](#12-文件布局)
13. [已知局限](#13-已知局限)

---

## 1. 架构总览

```
源码 (任意语言) ──► 签名提取 ──► LLM 规约合成 ──► UTP Design/Machine JSON
                                                     │
                                    ┌────────────────┴────────────────┐
                                    │   Rust 核心 utp-verify           │
                                    │   IR 层 (ir/mod.rs)             │
                                    │   SMT 层 (smt/*.rs) ──► Z3      │
                                    │   Lean 证书 (lean_emit)          │
                                    │   报告层 (report/mod.rs)         │
                                    │   缓存 (cache.rs)               │
                                    └────────────────┬────────────────┘
                                                     │
                          文本 / JSON / SARIF / HTML 审计报告 / 反例(最小化)
```

三层结构：

- **IR 层**（`utp-verify/src/ir/mod.rs`）：程序与规约统一表示为 UTP 观测变量上的谓词（pre-state `x` / post-state `x'`）。核心类型 `Pred`、`Expr`、`Ty`；核心结构 `Design`（函数规约）、`StateMachine`（状态机）、`ConcurrentSystem`（并发系统）、`Protocol`（服务协议）。
- **SMT 层**（`smt/mod.rs`、`smt/machine.rs`、`smt/concurrent.rs`）：谓词翻译为 SMT-LIB2，通过独立 Z3 5.5.0 进程求解。精化检查用 framed implication；状态机用有界可达性 + k-归纳；并发系统用 interleaving 乘积构造。
- **LLM 合成层**（`synth.py`）：从源码提取函数签名，**只发送签名与自然语言需求**给 LLM——函数体永不上传，避免把代码 bug 编码进规约。

UTP 语义要点：

- Design = (pre, post) 精化单元：`pre` 是入口假设，`post` 是出口保证，invariants 是每次调用前后都必须成立的数据不变式。
- 精化 obligations：`spec.pre ⇒ impl.pre`（实现至少同样宽容）、`impl.post ⇒ spec.post`（实现至少同样强）、safety、invariants 四条全部由 Z3 判定。
- 状态机的 state 编码为整数 `__state`（取 `states` 数组下标），使全部时序性质落在 Z3 线性整数算术内。

---

## 2. 支持的语言

| 语言 | 扩展名 | 提取方式 |
|---|---|---|
| Python | `.py` | AST 精确解析 |
| TypeScript / JavaScript | `.ts` `.tsx` `.js` | 正则 |
| Go | `.go` | 正则 |
| Java / Kotlin | `.java` `.kt` | 正则 |
| C# | `.cs` | 正则（支持元组返回类型） |
| C / C++ | `.c` `.cpp` `.cc` `.h` `.hpp` 等 | 正则 |
| Rust | `.rs` | 正则 |
| Verilog / SystemVerilog | `.v` `.sv` | 端口提取 → StateMachine |
| VHDL | `.vhd` `.vhdl` | 端口提取 → StateMachine |
| Solidity | `.sol` | 正则（含 mapping 类型、安全提示，见 §9.4） |

`synth.py auto` 按扩展名自动分派（约 21 种扩展）。

---

## 3. 验证类型与命令

| 类型 | 检查内容 | 命令 |
|---|---|---|
| **函数 Design** | pre/post 一致性、数据不变式、vacuity、帧条件、非确定性安全 | `check` |
| **精化** | 实现 Design 是否精化规约 Design（4 obligations） | `refine --spec --imp` |
| **状态机** | safety（禁态不可达）、liveness（要求态可达）、invariants（有界 + k-归纳无界证明）、LTL（Always/Eventually/Until）、活锁检测 | `machine` |
| **并发系统** | interleaving 联合不变式、死锁、活锁 | `concurrent` |
| **协议兼容** | 生产者 post ⇒ 消费者 pre（UTP 顺序组合） | `protocol` |
| **规约完备性** | pre 过强（可移除子句）、post 过弱（trivial post、不变量缺口） | `complete` |
| **批量验证** | 目录内全部 JSON spec：按 JSON 键自动识别类型（design/machine/concurrent/protocol）、glob 过滤、聚合 SARIF | `batch --dir <目录> [--filter "solidity_*"] [--sarif-out out.sarif]` |
| **规约语义 diff** | 两版本规约双向精化 → EQUIVALENT / STRENGTHENING / BREAKING / INCOMPATIBLE | `python tools/spec_diff.py` |

所有 Rust 命令公共旗标：`--output text|json|sarif`、`--sarif-out <file>`、`--no-cache`。

---

## 4. 规约 JSON 格式详解

### 4.1 Design（函数规约）

```json
{
  "name": "transfer",
  "params":  [{"name": "from", "ty": "Int"}, {"name": "amount", "ty": "Int"}],
  "returns": [{"name": "from", "ty": "Int"}],
  "pre":  {"And": [ ... ]},
  "post": {"Implies": [ ... ]},
  "invariants": [ ... ],
  "frame":   ["result"],
  "nondet":  ["task"],
  "enums":   [{"name": "Status", "variants": ["Pending", "Paid", "Shipped"]}],
  "structs": [{"name": "Account", "fields": [{"name": "balance", "ty": "Int"}]}]
}
```

字段说明：

| 字段 | 必填 | 语义 |
|---|---|---|
| `name` | ✓ | 规约名 |
| `params` / `returns` | ✓ | 观测变量（含类型） |
| `pre` | ✓ | 前置条件（`Var` 引用 pre-state） |
| `post` | ✓ | 后置条件（`PrimedVar` 引用 post-state） |
| `invariants` | — | 数据不变式（pre 和 post 状态都必须满足） |
| `frame` | — | 允许修改的变量清单；未列入者的 primed 值自动加 `x' = x` 约束，捕获未声明副作用 |
| `nondet` | — | 非确定性返回变量；post 对这些变量做析取许可，同时做 demonic 安全检查（所有合法输出都不得违反不变式） |
| `enums` | — | 命名枚举定义，编码为 SMT Int 常量 |
| `structs` | — | 结构体定义，字段展平声明 |

### 4.2 StateMachine

```json
{
  "name": "counter_inductive",
  "states": ["ready", "counting", "done"],
  "initial": "ready",
  "transitions": [
    {"label": "inc", "from": "ready", "to": "counting",
     "guard": {"Cmp": {"lhs": {"Var": "counter"}, "op": "Lt", "rhs": {"IntLit": 100}}},
     "update": [{"Cmp": {"lhs": {"PrimedVar": "counter"}, "op": "Eq",
                         "rhs": {"Add": [{"Var": "counter"}, {"IntLit": 1}]}}}]}
  ],
  "forbidden": [],
  "reachable": ["counting", "done"],
  "vars": [{"name": "counter", "ty": "Int"}],
  "invariants": [ ... ],
  "ltl": [{"label": "counter_bounded", "formula": {"Always": { ... }}}]
}
```

- `forbidden`：安全属性——永不可达的状态。
- `reachable`：活性属性——有界内必须可达。
- `ltl`：时序属性，三种算子 `{"Always": pred}`、`{"Eventually": pred}`、`{"Until": {"hold": p, "until": q}}`，均有界（≤10 步）。
- 未被转移赋值的数据变量自动 stutter（`v_next = v_cur`）。
- 不变量验证：有界 BFS + **k-归纳**（1-induction，成功时报 `proven inductive (unbounded)`）。
- 活锁检测：搜索 `update==[]` 的无进展环（`s_k == s_0 ∧ ∀v: v_k == v_0`）。

### 4.3 ConcurrentSystem

```json
{
  "name": "train_gate_safe",
  "components": [{"name": "train", "machine": { ...StateMachine... }}],
  "vars": [],
  "joint_invariants": [ ... ]
}
```

每步恰一个组件发射一条转移，其余 stutter；共享变量未更新则保持。`MachineRef("gate")` / `StateRef{machine, state}` 引用组件当前状态槽。检查：联合不变式（≤12 步）、死锁、活锁（自环无更新转移）。

### 4.4 Protocol

```json
{
  "name": "payment_to_fulfilment",
  "producer": { ...Design... },
  "consumer": { ...Design... },
  "interface_vars": ["amount", "currency"]
}
```

编码为前缀变量（`P_in_x` / `P_out_x` / `C_in_x` / `C_out_x`）， obligation 为生产者 post ⇒ 消费者 pre。

---

## 5. 数据类型全集

| 类型 | JSON 写法 | Z3 sort | 备注 |
|---|---|---|---|
| `Int` | `"Int"` | Int | 无界整数 |
| `Bool` | `"Bool"` | Bool | |
| `Float` | `"Float"` | Real | `Abs/Floor/Ceil` 对负实数均正确；`Floor` 负数向下截断 |
| `Str` | `"Str"` | String | |
| `Char` | `"Char"` | String（长度 1） | `CharLit` 编码为单字符字符串 |
| `List(T)` | `{"List": "Int"}` | `(Seq T)` | |
| `Option(T)` | `{"Option": "Int"}` | 双变量：`x__some`(Bool) + `x`(T) | |
| `WInt{w}` | `{"WInt": {"width": 8}}` | `(_ BitVec w)` | 环绕算术，支持 8/16/32/64 位 |
| `Tuple` | `{"Tuple": {"fields": ["Int","Bool"]}}` | 展平：`t__0`, `t__1` | `TupleGet{tup, index}` 取分量 |
| `Result<T,E>` | `{"ResultT": {"ok": "Int", "err": "Int"}}` | 双变量：`r__ok`(Bool) + `r__val` | `IsOk` / `IsErr` / `OkVal` / `ErrVal` |
| `Map<K,V>` | `{"MapT": {"key": "Int", "val": "Int"}}` | `(Array K V)` | 完整 CRUD + 量词谓词，见 §6 |
| `Set<T>` | `{"SetT": {"elem": "Int"}}` | `(Array T Bool)` | 完整成员/子集/量词谓词，见 §6 |
| `Enum` | `{"EnumT": {"name": "Status"}}` | Int + 命名常量 | 变体声明为 `<Enum>_<variant>` Int 常量 |
| `Struct` | `{"StructT": {"name": "Account"}}` | 展平字段 | `FieldGet{rec, field}` → `s__<field>` |

---

## 6. 谓词与表达式全集

### Pred

| 谓词 | JSON 键 | 语义 / 编码 |
|---|---|---|
| 比较 | `Cmp` | `Eq/Ne/Lt/Le/Gt/Ge` |
| 逻辑 | `And` / `Or` / `Not` / `Implies` | |
| 常量 | `"True"` / `"False"` | |
| 字符串 | `StrContains` / `StrPrefix` / `StrSuffix` | `str.contains/prefixof/suffixof` |
| 序列 | `SeqContains` | `seq.contains (seq.unit e)` |
| Option | `IsSome` / `IsNone` | `x__some` |
| Result | `IsOk` / `IsErr` | `r__ok` |
| Map 成员 | `MapHasKey{map,key,sentinel}` | `(distinct (select m k) sentinel)`（哨兵近似） |
| Map 空 | `MapEmpty{map,sentinel[,bound]}` | 无 bound：Z3 forall；有 bound n：展开为 n 个等式合取 |
| Map 全称 | `MapForAll{map,key_var,sentinel,body[,bound]}` | 无 bound：Z3 forall；有 bound n：编码期展开为 n 个蕴含合取，**无量词** |
| Map 存在 | `MapExists{map,key_var,sentinel,body[,bound]}` | 无 bound：Z3 exists；有 bound n：展开为 n 个合取析取 |
| Set 成员 | `SetContains{set,elem}` | `(select s e)` |
| Set 子集 | `SetSubset{sub,sup[,bound]}` | 无 bound：Z3 forall；有 bound n：展开为 n 个蕴含合取 |
| Set 空 | `SetEmpty{set[,bound]}` | 无 bound：Z3 forall；有 bound n：展开为 n 个否定合取 |
| Set 存在 | `SetExists{set,elem_var,body[,bound]}` | 无 bound：Z3 exists；有 bound n：展开为 n 个合取析取 |
| 有界量词 | `ForAll{var,bound,body}` / `Exists` | 编码期展开为有限 And/Or（bound ≤ 64） |

> **bound 字段**：所有 Map/Set 量词谓词均支持可选的 `"bound": {"IntLit": n}` 字段。提供 bound = n 时，编码期展开为 n 项基础谓词——完全不产生 Z3 量化器，消除 Z3 量词不稳定的性能边界。推荐在 key 范围已知（如账户 ID 0–99、权限集合 0–7）时使用。

### Expr（算术与数据运算）

- 基础：`Var` / `PrimedVar` / `IntLit` / `BigLit` / `FloatLit` / `BoolLit` / `StrLit` / `CharLit`
  - `BigLit`：任意精度十进制整数字符串（绕过 Rust i64 限制），用于 uint256 等大整数常量
- 算术：`Add` `Sub` `Mul` `Div` `Mod` `Neg`（Int 与 Real 通用）；`IntDiv`（欧几里得整除）
- 浮点：`Abs` / `Floor` / `Ceil`（对负实数均正确）
- 位运算：`BitAnd` `BitOr` `BitXor` `Shl` `Shr`（64 位 int2bv 往返）
- 字符串：`StrLen` `StrConcat` `StrIndexOf` `StrSubstr` `StrReplace` `StrAt{s,i}`
- 序列：`SeqLen` `SeqNth` `SeqConcat`
- Map：`MapGet{map,key}` `MapSet{map,key,val}` `MapDelete{map,key,sentinel}`
- Set：`SetAdd{set,elem}` `SetRemove{set,elem}`
- Tuple/Struct/Enum/Result：`TupleGet{tup,index}` `FieldGet{rec,field}` `EnumVal{ty,variant}` `OkVal` `ErrVal`
- 并发：`MachineRef(name)` `StateRef{machine,state}`

---

## 7. 验证能力全集

| 能力 | 内容 |
|---|---|
| **函数验证** | pre/post 一致性（sat 查询）、不变式 |
| **精化验证** | pre 放宽、post 增强、safety、invariants 四 obligations |
| **vacuity 检查** | pre 不可满足 → `Vacuous specification`（规约永不可能触发） |
| **帧条件** | `frame` 字段外的 primed 变量自动 `x' = x` |
| **非确定性安全** | `nondet` 变量的 demonic 查询：迭代加宽（≤3 轮）找违反不变式的合法输出 |
| **反例最小化** | 整数反例值二分收敛到最小违反值，输出标注 `(minimised)`；`UTP_NO_MINIMISE=1` 旁路 |
| **状态机有界验证** | safety/liveness/invariants，≤10 步 BFS 符号编码 |
| **k-归纳** | 1-induction：假设不变式于 s0、发射一条转移、证 s1 不变式不可假——unsat 即无界证明 |
| **LTL** | `Always` / `Eventually` / `Until` 有界编码 |
| **活锁检测** | 无数据进展的状态环（机器）与自环无更新转移（并发） |
| **并发验证** | interleaving 乘积、联合不变式、死锁 |
| **协议兼容** | 生产者输出 ⊑ 消费者前置（接口变量前缀编码） |
| **规约完备性** | pre 过强（子句可移除启发式）、post 过弱（trivial post / 不变量缺口） |
| **批量验证** | `batch` 命令：目录内所有 JSON 按键自动识别类型，glob 过滤，聚合 SARIF 输出 |
| **规约语义 diff** | 双向 refine → EQUIVALENT / STRENGTHENING / BREAKING / INCOMPATIBLE |
| **Lean 证书** | check/refine 可产出 Lean 4 义务文件（omega 再证明，`lean file.lean` 退出码 0 即成功） |
| **Z3 证明捕获** | `--proof-out` 输出原始证明项、规则计数、Farkas 系数；`--farkas-out` 自动生成 Lean 定理 |

---

## 8. 输出格式

```powershell
# 文本（默认）
utp-verify check --spec spec.json

# JSON（机器可读 / MCP）
utp-verify check --spec spec.json --output json

# SARIF 2.1.0（GitHub Code Scanning）—— 全部命令均支持
utp-verify check     --spec spec.json --output sarif
utp-verify machine   --spec sm.json    --output sarif   # UTP002
utp-verify concurrent --spec sys.json  --output sarif   # UTP003
utp-verify protocol  --spec proto.json --output sarif   # UTP004
utp-verify complete  --spec spec.json --output sarif   # UTP005
```

SARIF 规则编号：`UTP001` check/refine、`UTP002` machine、`UTP003` concurrent、`UTP004` protocol、`UTP005` completeness。通过时单条 `level:"none"` 结果；失败时每条违规细节一个 `level:"error"` 结果。

**结果缓存（D2）**：以 spec（+imp）内容 SHA-256 + 命令为键，命中时直接输出 `✓ cached: <spec> (pass|fail)` 并复用退出码，不启动 Z3。缓存文件 `.utp-cache.json`；`--no-cache` 或 `UTP_NO_CACHE=1` 旁路。**注意**：SARIF 输出需加 `--no-cache`，否则被缓存命中短路。

**HTML 审计报告**：`tools/report_gen.py` 生成含 spec SHA-256、Z3 版本、UTC 时间戳、逐属性裁决与证据链的报告，满足 ISO 26262 / EU AI Act 式审计留痕要求。

---

## 9. Python 管线与 AI 功能

### 9.1 一键管线

```powershell
python run.py --file examples\banking.py --func transfer `
  --req "moves amount from fromBalance to toBalance, neither balance goes negative"
```

流程：签名提取 → LLM 规约合成 → Z3 验证 → 精化检查 → LLM 修复建议。失败时自动调用反例解释（可用 `--no-explain` 或 `UTP_NO_EXPLAIN=1` 关闭）。

### 9.1b 批量模式

```powershell
# 对整个目录的既有 spec 批量验证（类型自动识别）
python run.py --spec-dir examples --filter "solidity_*"

# 聚合 SARIF 输出（可直接上传 GitHub Code Scanning）
python run.py --spec-dir examples --sarif-out report.sarif
```

`--file`（单函数）与 `--spec-dir`（批量）互斥。批量模式底层调用 `utp-verify batch`，输出逐文件 ✓/✗ 与汇总行，任一失败退出码 1。

### 9.2 规约合成模式

```powershell
python synth.py auto        --file src.py       --func f --req "..."   # 语言自动检测
python synth.py function    --file src.py       --func f --req "..."
python synth.py typescript  --file src.ts       --func f --req "..."
python synth.py solidity    --file contract.sol --func f --req "..."
python synth.py machine     --desc "描述..."     --out sm.json
python synth.py verilog     --file rtl.v --module uart_rx --desc "..." --out hw.json
python synth.py concurrent  --desc "两线程共享互斥区..." --out sys.json
python synth.py from-tests  --tests cases.json  --func f --out spec.json
python synth.py voted       --file src.py       --func f --req "..."   # 多模型投票
python synth.py refine-loop --file src.py       --func f --req "..."   # 多轮交互精化
```

**多轮交互精化（refine-loop / E4）** — 累积自然语言约束循环合成验证：

```
utp-verify 检查结果 → 显示 → 用户输入一条额外约束 → 重新合成并重验证 → 循环
Enter 接受当前规约写出 --out；q 退出；上限 10 轮
--batch "c1|c2"       非交互批处理模式，管道分隔多条约束
UTP_FAKE_LLM=1        完全离线（使用内置 canned transfer 规约演练循环机制）
```

离线冒烟演示：

```powershell
$env:UTP_FAKE_LLM = "1"
python synth.py refine-loop --file examples\banking.py --func transfer `
  --req "transfer moves amount between accounts" `
  --batch "balances stay non-negative|amount must be positive" `
  --out examples\refine_loop_out.json
utp-verify check --spec examples\refine_loop_out.json  # exit 0
```

- **合成安全准则**：LLM 只见签名与需求，**函数体永不上传**。
- **验证闭环**：`synthesize_spec_verified` 将 Z3 失败细节回喂 LLM 续写对话，最多 3 轮。
- **多模型投票**：`UTP_MODELS=m1,m2,m3` 环境变量；候选按规范签名分组，优先选取通过 Z3 验证的多数组；返回 `_verified` 与 `_vote` 审计字段。
- **多轮交互精化（refine-loop）**：循环「合成 → 验证 → 展示结果 → 用户追加一条自然语言约束 → 再合成」，Enter 接受、q 退出、上限 10 轮；`--batch "c1|c2"` 支持离线批处理，`UTP_FAKE_LLM=1` 使用内置 canned 规约完全离线演练。
- **docstring 需求提取**：`--req-from-doc` 自动取函数 docstring / 签名前注释作为需求（显式 `--req` 优先）。
- **反例解释**：验证失败时 LLM 用自然语言说明触发值与失败义务。

### 9.3 测试推断

`from-tests` 从 `{inputs, outputs}` 用例对推断 Design 规约（示例 `examples/transfer_tests.json`）。

### 9.4 Solidity 安全增强

类型映射（`uint*/int*/address → Int`、`bool → Bool`、`string/bytes → Str`、`bytes32 → WInt(256)`、`mapping(K=>V) → MapT`），并自动生成安全提示附入 LLM 请求：public/external 暴露面、payable 转账、uint 减法下溢风险——促使合成规约包含非负前置与不变式。

### 9.5 Solidity 验证模板库（examples/solidity_*.json）

| 模板 | 验证点 |
|---|---|
| `solidity_cei_withdraw.json` | CEI（Checks-Effects-Interactions）提款：全局余额非负不变式（MapForAll）+ 重入锁前置 |
| `solidity_reentrancy_guard.json` | 重入锁：locked 前置 false / 后置释放 + 余额不变式 |
| `solidity_erc20_transfer.json` | ERC-20 transfer：嵌套 MapSet 双方余额更新 + 余额守恒不变式 |
| `solidity_uint32_add.json` | uint32 溢出防护：a+b ≤ 2³²-1 前置 + 结果界不变式 |
| `solidity_uint256_add.json` | uint256 溢出防护：同上，常量用 `BigLit` 表达 2²⁵⁶-1 |

模板均可直接 `utp-verify check --spec examples/solidity_*.json` 复验；也可作为 LLM 合成 Solidity 规约的参考骨架。

**API key 约定**：密钥只存 `.anthropic-key`（仓库根或用户主目录），或 `UTP_KEY_FILE` 指定路径；绝不进 CLI 参数或代码。中转端点与模型由 `UTP_API_BASE` / `UTP_MODEL` 配置。

---

## 10. 周边工具

| 工具 | 用途 |
|---|---|
| `tools/spec_diff.py` | 规约语义版本管理：双向 refine 分类（`--json`、`--watch` 2秒轮询重跑） |
| `tools/report_gen.py` | HTML 审计报告（SHA-256、Z3 版本、UTC 时间戳、证据链）|
| `vscode/utp-verify/` | VS Code 扩展（本地安装）：check / SARIF / batch 目录验证、保存时自动验证、内联反例标注 |
| `utp-mcp.exe` | MCP 服务器（stdio，8 个工具）：接入 Cursor / Claude Code / Codex CLI |
| `setup.ps1` | Windows 自动安装（Rust、Z3 5.5.0、环境变量）|

### VS Code 扩展本地安装

```powershell
cd vscode\utp-verify
code --extensionDevelopmentPath=.
```

扩展功能：
- 活跃编辑器文件必须以 `.json` 结尾
- `checkSpec`：运行 `utp-verify check --spec <file> --no-cache`，输出写入 "UTP Verify" 频道，`✗`/`?` 行映射为 Problems 面板诊断
- `sarif`：运行 SARIF 模式，可选择保存 `.sarif` 文件
- `batchDir`：目录选择器 → `utp-verify batch --dir <目录>`，逐文件 ✓/✗ 写入 Output 频道，汇总行以通知气泡展示
- **保存时自动验证**：配置 `utp-verify.autoVerify: true` 后，保存 `.json` 文件时若内容含 `pre`/`post`/`states`/`components`/`producer` 等 spec 特征键，自动静默运行 `check`，结果只进 Problems 面板与内联标注，不弹窗
- **内联反例标注**：验证失败时从输出提取 `counterexample: ...` 行，以斜体灰字附在文件首行行末（如 `⚡ from=10, amount=20`）；验证通过时自动清除
- 配置项：`utp-verify.exePath`、`utp-verify.z3Path`、`utp-verify.autoVerify`

### MCP 服务器（8 个工具）

`utp-mcp.exe` 以 stdio 暴露以下工具，供 Cursor / Claude Code / OpenAI Codex CLI 作为 skill 调用：

| 工具 | 功能 |
|---|---|
| `check_spec` | Design 一致性（pre/post/不变式） |
| `check_refinement` | 实现 Design 是否精化规约（4 obligations） |
| `check_machine` | 状态机 safety/liveness/不变式 |
| `check_protocol` | 两服务接口兼容 |
| `check_concurrent` | 并发联合不变式与死锁 |
| `check_complete` | 规约完备性（pre 过强 / post 过弱） |
| `batch_dir` | 目录批量验证（自动识别类型 + glob 过滤，返回逐文件结果与汇总） |
| `spec_diff` | 语义 diff：双向精化 → EQUIVALENT / STRENGTHENING / BREAKING / INCOMPATIBLE |

全部工具接受 JSON 字符串或 .json 文件路径。Codex CLI 接入（`~/.codex/config.toml`）：

```toml
[mcp_servers.utp-verify]
command = "E:\\Project\\UTP\\utp-verify\\target\\release\\utp-mcp.exe"
env = { UTP_Z3 = "E:\\Project\\UTP\\tools\\z3-5.5.0-x64-win\\bin\\z3.exe" }
```

---

## 11. 测试矩阵与 CI

本地完整回归覆盖 **92 个规约文件、62 个 pass 断言 + 21 个"必须失败"断言**（共 83 个方向）。方向断言是核心设计：**有缺陷的规约必须被拒绝**（exit 1）。

**最新回归结果（83/83 全绿）：**

| 类别 | 数量 | 范围 |
|---|---|---|
| Design check（PASS 类） | 42 | 基础类型、Map/Set、Solidity 模板、bounded 展开、BigLit |
| Design check（FAIL 类） | 15 | vacuous、frame violation、nondet violation、Map/Set 违规、bounded 违规 |
| Machine（PASS） | 7 | LTL、k-induction、livelock safe、struct var |
| Machine（FAIL） | 4 | buggy flow、ltl fail、livelock buggy/netchange |
| Concurrent（PASS/FAIL） | 8 | mutex、train gate、producer consumer（含 buggy/unsafe） |
| Protocol（PASS/FAIL） | 4 | compatible / incompatible |
| Complete（PASS/FAIL） | 3 | good / weak_post / strong_pre |

**代表方向节选：**

| 方向 | 命令 | 预期 |
|---|---|---|
| map_forall_bounded_test | check | PASS（bound=3 展开，无量词）|
| map_exists_bounded_fail | check | FAIL（bounded MapExists 检出违规）|
| set_subset_bounded_test | check | PASS |
| solidity_erc20_transfer | check | PASS（ERC-20 双方余额 MapSet）|
| solidity_uint256_add | check | PASS（BigLit 2²⁵⁶-1 常量）|
| solidity_cei_withdraw | check | PASS（CEI + MapForAll 不变式）|
| counter_inductive | machine | PASS（k-归纳无界证明）|
| livelock_netchange | machine | FAIL（零净变化活锁正确检出）|
| train_gate_safe | concurrent | PASS |
| train_gate_unsafe | concurrent | FAIL |

CI（GitHub Actions，Windows runner）完整流程：Rust 构建 → demo 回归 → 全矩阵方向断言（83 项）→ Batch 命令冒烟（solidity_* + SARIF 聚合）→ Lean 证书再证明 → Python 合成冒烟（含 spec_diff）。
| transfer_impl_buggy | refine | FAIL | ok (正确拒绝) |
| order_flow_buggy | machine | FAIL | ok (正确拒绝) |
| ltl_fail_test | machine | FAIL | ok (正确拒绝) |
| livelock_buggy | machine | FAIL | ok (正确拒绝) |
| train_gate_unsafe | concurrent | FAIL | ok (正确拒绝) |
| mutex_buggy | concurrent | FAIL | ok (正确拒绝) |
| protocol_incompatible | protocol | FAIL | ok (正确拒绝) |
| complete_weak_post | complete | FAIL | ok (正确拒绝) |
| complete_strong_pre | complete | FAIL | ok (正确拒绝) |

CI（GitHub Actions，Windows runner）完整流程：Rust 构建 -> demo 回归 -> 全矩阵方向断言（约 50 项）-> Lean 证书再证明 -> Python 合成冒烟（含 spec_diff）。

---

## 12. 文件布局

```
utp-verify/            Rust 核心
  src/main.rs          CLI: check/refine/machine/concurrent/protocol/complete/batch/demo
  src/mcp.rs           MCP 服务器（8 工具：5 个单项检查 + batch_dir / check_complete / spec_diff）
  src/ir/mod.rs        UTP 谓词 IR (Ty/Expr/Pred/Design/StateMachine/ConcurrentSystem/Protocol/LTL)
                       — 含 BigLit(String)、MapForAll/MapExists/MapEmpty/MapDelete/SetRemove/
                         SetEmpty/SetExists 全部 Map/Set 操作，含 bound 有限域展开
  src/smt/mod.rs       Design/精化/协议编码、完备性、非确定性安全、反例最小化
  src/smt/machine.rs   状态机: 有界验证、k-归纳、LTL、活锁
  src/smt/concurrent.rs 并发: interleaving、死锁、活锁
  src/smt/proof.rs     Z3 证明捕获与 Farkas->Lean
  src/lean_emit.rs     Lean 4 义务文件生成
  src/report/mod.rs    文本/JSON/SARIF 报告 (ruleId UTP001-005)
  src/cache.rs         SHA-256 结果缓存
synth.py               LLM 规约合成 (11语言、投票、闭环、refine-loop、docstring)
                       — SYSTEM_PROMPT 含全部类型/谓词/表达式（含 BigLit、bound、MapDelete/SetRemove）
run.py                 端到端管线（--file 单函数 / --spec-dir 批量）+ 反例解释
tools/spec_diff.py     规约语义 diff (EQUIVALENT/STRENGTHENING/BREAKING/INCOMPATIBLE)
tools/report_gen.py    HTML 审计报告
vscode/utp-verify/     VS Code 扩展 (本地安装，CommonJS，无编译步骤)
lean/                  已提交的 Lean 证书
examples/              92 个规约与源码示例 (含 banking.sol、solidity_*.json、*_bounded_*.json)
research/docs/         本文档 (Markdown)
.github/workflows/verify.yml  CI
.anthropic-key         API 密钥 (.gitignore，不入库)
```

---

## 13. 已知局限

1. **Floor/Ceil** 对所有实数（含负数）使用正确的数学定义。`Abs` 对 Int 和 Real 均有效。`IntDiv` 编码为 Z3 `(div a b)`（欧几里得整除，余数始终 ≥ 0）。
2. **Div** 统一编码为 `(/ a b)`（实数除法语义）；欧几里得整除请用 `IntDiv`。
3. **BigLit** 只支持十进制非负整数字符串。负大整数请用 `Neg(BigLit("..."))` 组合。
4. **MapHasKey** 以哨兵近似（Z3 数组是全函数，零值与"不存在"无法区分）。有限域场景（key ∈ [0..N)）可用 `MapEmpty/MapForAll` + `bound` 完全消除近似。
5. **Map/Set 量词的无界形式**（无 `bound` 字段）生成 Z3 universal/existential quantifier，Z3 对包含算术的量词可能返回 `unknown`；遇到此情况应加 `bound`。
6. **TupleLit** 不能脱离比较上下文独立编码；元组相等仅展开 arity ≤ 4。
7. **ErrVal** 与 OkVal 共享 `__val` 槽；需要单独检查错误载荷时需增加 `__errval` 展平槽。
8. **状态机** Struct/Tuple 类型变量完整支持；并发上下文暂不支持 Struct 变量（回落 Int）。
9. **量词**：有界 `ForAll/Exists` 展开上限 64；协议编码路径不支持显式量词。
10. **LTL/活锁均有界**（≤10/12 步）；`Until` 未检查"ψ 触发前 hold 曾为假"的形状；并发活锁只覆盖自环无更新转移。
11. **反例最小化** 仅作用于 `check_design` 整数反例；refine/protocol 反例与 Bool/String/数组分量不最小化。
12. **SARIF** 与缓存交互：缓存命中时短路 SARIF 输出，需 `--no-cache`。
13. **非确定性安全** 为迭代加宽的有界近似（每变量 ≤3 轮），非完备 demonic 量词消去。
14. **规约完备性** 为启发式：pre 子句"可移除"警告在多数含独立子句的一致规约上都会触发，应读作"建议复核"而非缺陷证明。
15. **Solidity** 解析不覆盖参数位置的元组/struct/数组类型（回落 Int）；mapping 类型正则要求单行书写；uint256 常量须手写 `BigLit` 字段（synth 合成的 LLM 输出已在 prompt 中提示）。
16. **多模型投票 / refine-loop** 依赖网络与中转可用性；离线演练走 `UTP_FAKE_LLM=1` canned 规约。
17. **batch 命令** `no_cache` 参数目前不透传到各子检查（所有批量检查均跳过缓存，行为等价）。
18. **MCP `batch_dir`** 只返回文本汇总，不产出聚合 SARIF 文件（需要文件输出时用 CLI `batch --sarif-out`）。
19. **VS Code 内联反例标注** 固定锚定在 spec 文件首行；spec JSON 无行号语义，无法定位到具体子句。

---

### MapHasKey 有界编码（2026-12-19 新增）

`MapHasKey` 新增可选 `bound` 字段。有 bound 时展开为有限析取（无量化器），精确覆盖有界 key 域：
`(or (and (= key 0) (distinct (select map 0) sentinel)) ... (and (= key n-1) ...))`。
无 bound 时维持原语义（哨兵近似）。Z3 unknown 时自动重试用 bound=8（`check`/`refine` 命令均已接入）。

### 理论证明文件（2026-12-19 新增）

| 文件 | 内容 | 状态 |
|---|---|---|
| `research/lean/csp_composable_refinement.lean` | 并发 shuffle 组合精化律（`shuffle_mono`） | ✅ EXIT 0 |
| `research/lean/higher_order_cert.lean`（+追加）| HO5 indexed-bound + HO6 strict-subid | ✅ EXIT 0 |
| `research/lean/refinement_chain_cert.lean` | refine-loop 有限终止，chain 长度 ≤ n+n² | ✅ EXIT 0 |

---

*本文档随实现同步更新；命令与字段以仓库内 README.md 与 CI 矩阵为准。*

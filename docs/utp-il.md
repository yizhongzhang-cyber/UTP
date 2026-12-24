# UTP-IL — 统一中间语言（v1）

阶段 1 的统一底座。五种前端（Python、TypeScript、Go、Java、C）都把源码函数
降级（lower）为 UTP-IL；语义层（P1-2/P1-3/P1-4）只面对 IL，不再面对任何
具体语言。旧翻译器（py_translate / ts_translate）在阶段 1 只作为对照物，
不参与新管线。

## 1. 设计原则

1. **单一来源**：任何验证结论（PROVED / REFUTED / UNSUPPORTED）都必须能追
   溯到 IL 节点与语义规则，不允许前端各自发明谓词。
2. **显式语言差异**：整数回绕、除法/取模语义是语言属性，不是表达式属性。
   它们记录在 IL 顶层的 `int_rule` / `div_rule` 中，节点本身保持中性。
3. **不猜测**：前端遇到无法确定语义的写法时产出 `Unsupported` 节点或直接
   报错，不生成"近似"的 IL。

## 2. 顶层结构

```json
{
  "name": "transfer",
  "lang": "python",
  "int_rule": { "kind": "bigint" },
  "div_rule": { "kind": "floor" },
  "params":  [{ "name": "from_balance", "ty": "Int" }],
  "returns": [{ "name": "new_from", "ty": "Int" }],
  "locals":  [{ "name": "tmp", "ty": "Int" }],
  "body":    [ <Stmt>, ... ],
  "il_version": 1
}
```

- `lang`：`python | typescript | go | java | c`。仅供报告与差分测试标注，
  语义只由 `int_rule` / `div_rule` 决定，且校验器强制两者匹配。
- `params` / `returns` / `locals`：变量表。返回值是命名槽位；多返回值语言
  （Go 的 `(int, int)`、Python 元组）就是多个返回槽位。**按位置对应**：规约
  的 returns 列表与 IL 的 returns 列表按序匹配（roadmap：规约按位置对应，
  另允许一份显式映射文件）。
- **参数不可赋值**：`params` 是前置状态可观测变量，只读。函数体内对参数名
  的 `Assign` 是校验错误。返回槽位与局部变量可赋值。
- `body`：语句序列。每条路径必须以 `Return` 或 `Unsupported` 结束；终止语句
  （Return/Unsupported，或双分支均终止的 If）之后不得再出现语句。

## 3. 类型

| IL 类型 | 含义 |
|---|---|
| `Int` | 数学整数（任意精度）；仅在 `bigint` 与 `safe_int` 规则下可用 |
| `WInt{width}` | 位宽 width 的二补码回绕整数（width ∈ 8/16/32/64）；仅在 `wrap` 与 `checked_c` 规则下可用，且 `checked_c` 下所有 WInt 的位宽必须等于规则的 width |
| `Bool` | 布尔 |
| `Tuple{tys}` | 多返回值的载体，仅出现在 Return 中 |

`wrap` / `checked_c` 规则下出现 `Int` 类型变量、`bigint` / `safe_int` 规则
下出现 `WInt` 类型变量，均为校验错误。字符串、浮点等类型留待阶段 2+（C08
之外不涉及），第一版不定义；IL 体内也不允许出现 `FloatLit`。

## 4. 整数规则 `int_rule`

| 规则 | 语言 | 语义 |
|---|---|---|
| `{"kind":"bigint"}` | Python | 数学整数，无回绕，溢出不可能。 |
| `{"kind":"wrap"}` | Go、Java | 二补码按**变量自身的 WInt 位宽**回绕（Java `int`→WInt32、`long`→WInt64；Go `int`→WInt64 等，由前端按声明类型给出）。运算结果的回绕位宽由操作数类型决定，P1-2/P1-4 按操作数位宽逐节点解释。**同一表达式中不同位宽的 WInt 混用（如 WInt32 + WInt64）的行为由前端负责：前端须插入显式转换节点，否则该表达式在语义层的位宽未定义；校验器不对位宽混用报错**。 |
| `{"kind":"safe_int"}` | TypeScript | TS 不用 wrap：在 ±(2^53−1)（即 ±9,007,199,254,740,991）以内按数学整数运算。**任何一步算术的中间或最终结果可能超出该范围时，前端必须判 Unsupported，或先生成 Check（如乘法前检查操作数界）再放行**。此外，TS 的 `/` 与 `%` 在 IL v1 中一律不支持——除非前端已证明操作数是安全整数（v1 没有该证明机制，因此校验器对 safe_int 规则下的 `Div` / `Mod` / `IntDiv` 节点直接报错；IEEE-754 Infinity/NaN 语义不在 v1 建模）。整数字面量绝对值超过 2^53−1 是校验错误（见 §8 规则 11b）。 |
| `{"kind":"checked_c","width":32}` | C | 有符号运算在无法证明不溢出时生成 `Check` 节点；未证明即失败。width 必须给出（如 `int`→32、`long long`→64），且所有变量的 WInt 位宽必须与之一致。特别地：`INT_MIN / -1` 与 `INT_MIN % -1` 同样必须生成 Check（除数为 `-1` 时必须伴随对被除数 ≠ INT_MIN 的检查）。 |

`wrap` 语义层编码：`(e mod 2^w)` 的二补码解释。验证条件生成时对每个算术
结果包裹 Wrap 谓词；Z3 用位向量或整式均可，由编码器决定，语义不变。

## 5. 除法与取模 `div_rule`

| 规则 | 语言 | `Div` | `Mod` |
|---|---|---|---|
| `{"kind":"floor"}` | Python | 向 −∞ 取整 | 余数符号随**除数** |
| `{"kind":"trunc"}` | Java / C / Go / TS | 向 0 截断 | 余数符号随**被除数** |

**节点语义**：IL 体内表示整除/取模使用共享表达式层的 `Div` 与 `Mod` 节点；
它们的含义由顶层 `div_rule` 决定——floor 即 Python 规则，trunc 即向零取
整、余数符号随被除数（C/Java/Go 规则）。阶段 0 `ir::Expr` 中的 `IntDiv` 是
**欧几里得语义**（`(div a b)`，余数落在 [0, |b|)），属规约侧遗留节点，与
IL 的 `Div`/`Mod` 不同：**IL 体内出现 `IntDiv` 节点是校验错误**。P1-2 解释
器与 P1-4 验证条件生成必须按 `div_rule` 实现 `Div`/`Mod`，不得直接套用现
有 Z3 欧几里得编码。

**除零**（按语言分别规定）：

- Python、Go、Java：除零是运行期异常（ZeroDivisionError / panic /
  ArithmeticException），IL 必须在含 `Div`/`Mod` 的语句**之前**生成
  `Check(除数 ≠ 0)`；缺 Check 即校验错误。
- C：除零是未定义行为，同样生成 `Check(除数 ≠ 0)`；加上 §4 的
  INT_MIN 检查。
- TypeScript：整数除法与取模在 v1 中不支持（见 §4 safe_int），不得以
  Check 替代建模。

Check 的结构匹配规则（校验器实现依据）：除数表达式 `D` 的守卫是一条在同行
为路径上先行的 `Check` 语句，其谓词中含 `Cmp{lhs: D, op: Ne, rhs: 0}`；
`D` 的同一性按 JSON 结构比较。C 的 INT_MIN 守卫为 `Cmp{lhs: 被除数,
op: Ne, rhs: −2^(w−1)}`，仅在除数为字面量 `-1` 时额外要求。

**守卫的路径与结构语义**（校验器实现依据）：

- **只认合取**：只有 Check 谓词顶层的 `Cmp{..,Ne,..}`，或 `And` 链中
  的合取项，才建立守卫。`Or` 的析取项、`Not` 与 `Implies` 内部的任何
  条件都不建立守卫——`Check(x ≠ 0 Or p)` 并不能推出 `x ≠ 0`。
- **按路径传播**：进入 If 分支时复制当前守卫集合，两分支各自累积；If
  结束后只保留**两分支都建立**的守卫。**即使某个分支以 Return 结束，合流
  规则不变——合流点仍只保留两分支共同建立的守卫；若前端需要在 If 之后使用
  仅某分支建立的守卫，须在合流后重新添加 Check。** 进入 Loop 体同理复制；
  循环结束后恢复进入前的集合——但凡循环体内（含 If 分支）赋值过的变量，
  凡其出现在守卫表达式中的，均不得恢复，以防守卫在恢复后已失效。
- **赋值作废守卫**：执行 `Assign(lhs = ...)` 后，所有守卫表达式中引用了
  `lhs` 的除零守卫和 INT_MIN 守卫均被删除——包括守卫表达式内部（非顶层）
  引用了 `lhs` 的情况。若此后需要再次除以该表达式，前端须重新发出 Check。
- **谓词与循环界内的除法**：`If.cond`、`Check.pred`、`Loop.start/end`
  中出现的 `Div`/`Mod` 同样受守卫约束；其中 `Check.pred` 内的除法只能
  使用该 Check **之前**已建立的守卫。
- **静态非零字面量豁免**：除数为非零整数字面量（如 `-1`、`3`）时无需
  运行期守卫。C 的 INT_MIN 守卫遵循同样的路径规则。

## 6. 语句节点（Stmt）

```json
{"Assign":  {"lhs":"x", "rhs": <Expr>}}
{"If":      {"cond": <Pred>, "then": [..], "else": [..]}}
{"Loop":    {"var":"i", "start": <Expr>, "end": <Expr>,
             "inclusive": false, "body": [..]}}
{"Check":   {"pred": <Pred>, "label":"div_by_zero"}}
{"Return":  {"values": [ <Expr>, ... ]}}
{"Unsupported": {"reason":"while-loop"}}
```

- **Assign**：单赋值目标；目标可以是局部变量或返回槽位，**不能是参数**。
  `Assign.rhs` 引用的每个变量都必须已声明（参数/局部/返回槽位，或处于作用
  域内的循环变量）。
- **If**：双分支，`else` 可为空数组；不做 else-if 语法糖，前端展开。分支内
  递归适用全部校验规则（包括嵌套循环检查）。
- **Loop**：第一版只有 bounded for 形态（`for i in [start,end)`，闭区间用
  `inclusive:true`）。`while` 及归纳不变量属阶段 3（P3-1），前端遇到一律
  `Unsupported`。约束：
  - 循环变量名不得遮蔽任何已声明变量；
  - 循环体内（含 If 分支）不得对循环变量赋值；
  - 循环结束后循环变量不得再被引用；
  - 循环体内不得嵌套 `Loop`（含 If 分支内的嵌套），也不得包含 `Return`
    （提前返回只允许出现在顺序语句与 If 分支中）；
  - `start` / `end` 表达式引用的变量必须已声明。
- **Check**：语义层把 `Check(p)` 编码为 "pre ⇒ p"，失败即整个设计不满足。
  它承载除零守卫、C 溢出与 INT_MIN 守卫、TS 安全整数界检查与显式 assert。
  `label` 仅供反例报告区分来源。
- **Return**：多值返回 = 多表达式列表，与 returns 槽位按位置对应；提前返回
  就是多条 Return 语句，各在各自的路径条件下。`Return.values` 引用的每个
  变量都必须已声明。
- **Unsupported**：显式占位。校验器允许它出现（差分测试能对"拒绝"计数），
  但语义层见到即整函数判 UNSUPPORTED，绝不静默跳过。

**终止性**：每个语句序列必须存在一条终止结构——`Return` / `Unsupported`，
或一个双分支均终止的 `If`；终止语句之后不得再有语句（校验错误）。

**谓词与表达式上下文**：`If.cond` / `Check.pred` 中引用的变量必须已声明；
IL 体内不允许出现 `PrimedVar`（后置变量只属于规约侧）。

## 7. 表达式与谓词节点

表达式（`Expr`）与谓词（`Pred`）复用阶段 0 的 `ir::Expr` / `ir::Pred`
（`IntLit`、`Add`、`Sub`、`Mul`、`Div`、`Mod`、`Cmp`、`And`、…），但：

- IL 体内禁用 `IntDiv`（欧几里得遗留，见 §5）、`PrimedVar`、`FloatLit`；
- `BigLit` 的内容必须是合法十进制整数字符串：允许前导负号；不允许前导
  `+`、空串、空格或任何非数字字符。校验按字符串进行，不限制数值范围
  （bigint 可承载任意位数）；safe_int 下另按字符串比较检查是否超出
  ±(2^53−1)；
- 前端对 `Div` / `Mod` 的使用必须满足 §5 的守卫要求；
- 量化节点（`ForAll`/`Exists`/`MapForAll`/`MapExists`/`SetExists`）的绑定
  变量不计入"引用的变量"，允许遮蔽程序变量。

## 8. JSON 编解码与校验（P1-1 交付物）

- Rust 类型：`utp-verify/src/il/mod.rs`，serde 序列化，字段名与本文档一致。
- 校验器（`il::validate`）逐条检查（每条都带节点路径，如 `body[2].then[0]`）：
  1. `il_version == IL_VERSION (=1)`；
  2. `lang` ↔ `int_rule`/`div_rule` 匹配（python→bigint+floor；
     typescript→safe_int+trunc；go/java→wrap+trunc；c→checked_c{width}+trunc）；
  3. `returns` 非空；
  4. 变量名在 params/returns/locals 间唯一；
  5. WInt 位宽 ∈ {8,16,32,64}；`wrap`/`checked_c` 下禁止 `Int` 类型变量、
     `checked_c` 下所有 WInt 位宽等于规则 width；`bigint`/`safe_int` 下禁止
     `WInt` 类型变量；
  6. 每条路径以 Return/Unsupported（或双分支终止的 If）结束；终止语句之后
     无语句；
  7. `Assign.lhs` 已声明且不是参数；`Assign.rhs`、`Return.values`、
     `If.cond`、`Check.pred`、`Loop.start/end` 中引用的每个变量都已声明；
  8. 循环变量在循环体内（含 If 分支）不被赋值；循环结束后不被引用；
  9. 嵌套循环检查递归进入 If 分支；
  10. `Return.values` 长度等于 returns 槽位数；
  11. Div/Mod 守卫（路径敏感）：python/go/java/c 下每个除数表达式必须被
      先行路径上的 Check 守卫（静态非零字面量豁免）；守卫按路径计算——If
      分支各自累积，合流后只保留两分支都建立的守卫；Loop 体内建立的守卫
      不传播到循环外；仅 `Check` 顶层条件或 `And` 合取项建立守卫（`Or`/
      `Not`/`Implies` 内部不算）；`If.cond`/`Check.pred`/`Loop.start`/
      `Loop.end` 中的除法同样受约束，`Check.pred` 只能使用该 Check 之前的
      守卫；C 下除数为 `-1` 还须有被除数 ≠ INT_MIN 守卫（同路径规则）；TS
      下 Div/Mod/IntDiv 一律拒绝；
      11b. safe_int 下整数字面量绝对值超过 2^53−1（9007199254740991）报错；
  12. IL 体内出现 `IntDiv`、`PrimedVar`、`FloatLit` 即报错；
  13. `Unsupported` 出现时其余结构仍全量校验。

## 9. 与语义层的衔接（P1-2/P1-4 预告，本文档不实现）

- 解释器（P1-2）：按 `int_rule`/`div_rule` 直接求值，供差分测试对照原语言
  运行结果。
- 验证条件生成（P1-4）：每条路径 `⌈pre ∧ path-cond ∧ checks⌉ ⇒ post`，环走
  闭式或显式展开（C06/C07 固定上限展开）；Div/Mod 按 div_rule 编码，不得复
  用欧几里得 IntDiv 的 Z3 编码。
- 差分框架：P1-2 完成后立即建立，默认关闭，显式开启并限时限内存限网络。

## 10. 版本

IL_VERSION = 1。任何字段级变更需升版本并进 roadmap 进度表。

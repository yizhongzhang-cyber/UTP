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
  "body":    [ <Stmt>, ... ]
}
```

- `lang`：`python | typescript | go | java | c`。仅供报告与差分测试标注，
  语义只由 `int_rule` / `div_rule` 决定。
- `params` / `returns` / `locals`：变量表。返回值是命名槽位；多返回值语言
  （Go 的 `(int, int)`、Python 元组）就是多个返回槽位。**按位置对应**：规约
  的 returns 列表与 IL 的 returns 列表按序匹配（roadmap：规约按位置对应，
  另允许一份显式映射文件）。
- `body`：语句序列。函数必须恰好有一个正常出口路径集合；所有路径以
  `Return` 结束。

## 3. 类型

| IL 类型 | 含义 |
|---|---|
| `Int` | 数学整数（任意精度） |
| `WInt{width}` | 位宽 width 的二补码回绕整数（width ∈ 8/16/32/64） |
| `Bool` | 布尔 |
| `Tuple{tys}` | 多返回值的载体，仅出现在 Return 中 |

字符串、浮点等类型留待阶段 2+（C08 之外不涉及），第一版不定义。

## 4. 整数规则 `int_rule`

| 规则 | 语言 | 语义 |
|---|---|---|
| `{"kind":"bigint"}` | Python | 数学整数，无回绕。溢出不可能。 |
| `{"kind":"wrap","width":N}` | Java / Go / TS | 二补码按位宽回绕（Java `int` → wrap 32；Go `int` 按目标平台，前端默认 64；TS `number` 超出 ±2^53 时前端必须判不支持——见阶段 0 已知限制）。 |
| `{"kind":"checked_c"}` | C | 有符号运算在无法证明不溢出时生成 `Check` 节点；未证明即失败（符合 roadmap：C 有符号溢出生成检查）。 |

`wrap` 语义层编码：`(e mod 2^w)` 的二补码解释。验证条件生成时对每个
算术结果包裹 Wrap 谓词；Z3 用位向量或整式均可，由编码器决定，语义不变。

## 5. 除法与取模 `div_rule`

| 规则 | 语言 | `Div` | `Mod` |
|---|---|---|---|
| `{"kind":"floor"}` | Python | 向 −∞ 取整 | 符号随除数 |
| `{"kind":"trunc"}` | Java / C / TS / Go | 向 0 截断 | 符号随被除数 |

除零：**所有语言一律生成 `Check(Denominator ≠ 0)`**——Java/TS 抛异常或得
Infinity，C 是未定义行为，Go panic；验证层必须显式证明除数非零，证明不了就
`REFUTED`（缺守卫）而不是臆测一个值。

C03（负数除法与取模）由此表驱动：同一 IL 节点在不同 `div_rule` 下得到不同
验证条件，这正是差分测试要覆盖的点。

## 6. 语句节点（Stmt）

```json
{"Assign":  {"lhs":"x", "rhs": <Expr>}}
{"If":      {"cond": <Pred>, "then": [..], "else": [..]}}
{"Loop":    {"kind":"bounded", "start": <Expr>, "end": <Expr>,
             "inclusive": false, "var":"i", "body": [..]}}
{"Check":   {"pred": <Pred>, "label":"div_by_zero"}}
{"Return":  {"values": [ <Expr>, ... ]}}
{"Unsupported": {"reason":"while-loop"}}
```

- **Assign**：单赋值目标。类型必须与变量表一致。
- **If**：双分支，`else` 可为空数组。不做 else-if 语法糖，前端展开。
- **Loop**：第一版只有 bounded for 形态（`for i in [start,end)`，闭区间用
  `inclusive:true`）。`while` 及归纳不变量属阶段 3（P3-1），前端遇到一律
  `Unsupported`。循环变量在循环后不可引用（阶段 0 结论的延续）。
- **Check**：语义层把 `Check(p)` 编码为 "pre ⇒ p"，失败即整个设计不满足——
  它是程序自带的断言（除零、C 溢出检查、显式 assert 都降到这里）。`label`
  仅供反例报告区分来源。
- **Return**：多值返回 = 多表达式列表，与 returns 槽位按位置对应。提前返回
  就是多条 Return 语句，各在各自的路径条件下。
- **Unsupported**：显式占位。校验器允许它出现（这样差分测试能对"拒绝"计
  数），但语义层见到即整函数判 UNSUPPORTED，绝不静默跳过。

## 7. 表达式与谓词节点

表达式（`Expr`）与谓词（`Pred`）**直接复用阶段 0 的 `ir::Expr` / `ir::Pred`**
（`IntLit`、`Add`、`Sub`、`Mul`、`Div`、`Mod`、`Cmp`、`And`、…）。
IL 不新造表达式语言；新增的只有：

- `Wrap{width, expr}` — wrap 规则下的取模解释（仅语义层内部生成，前端不写）；
- 前端对 `Div` / `Mod` 的使用必须先确认 `div_rule` 已声明。

## 8. JSON 编解码与校验（P1-1 交付物）

- Rust 类型：`utp-verify/src/il/mod.rs`，serde 序列化，字段名与本文档一致。
- 校验器（`il::validate`）逐条检查：
  1. `lang` 属于五种之一；`int_rule` 与 `lang` 匹配（python→bigint；
     java/go/typescript→wrap；c→checked_c）。前端不能给 Go 选 floor 除法以
     外的语义表，同理 java/c/typescript 必须 trunc，python 必须 floor——
     `div_rule` 与 `lang` 不匹配直接报错。
  2. `returns` 非空；所有路径可达一个 `Return`（纯结构可达性，不做类型推
     断）。
  3. 变量表内名字唯一；`Assign.lhs`、`Loop.var`、`Return` 引用的名字都已
     声明（params/locals/returns 槽位只可写一次语义由语义层管）。
  4. `Loop.var` 在循环体内不被赋值；`Loop` 体内不出现嵌套 `Loop`（阶段 0
     结论：嵌套循环闭式不可靠）与 `Loop.var` 的循环外引用。
  5. `Check` / `Assign.rhs` / `If.cond` 内不引用循环变量。
  6. `WInt` 位宽 ∈ {8,16,32,64}；`wrap` 规则必须给出位宽。
  7. `Unsupported` 出现时，其所在函数其余部分不做进一步语义检查（校验器仍
     全量检查结构合法性）。
- 任何一条不满足 → 校验错误，带节点路径（如 `body[2].then[0]`）。

## 9. 与语义层的衔接（P1-2/P1-4 预告，本文档不实现）

- 解释器（P1-2）：按 `int_rule`/`div_rule` 直接求值，供差分测试对照原语言
  运行结果。
- 验证条件生成（P1-4）：每条路径 `⌈pre ∧ path-cond ∧ checks⌉ ⇒ post`，环
  走闭式或显式展开（C06/C07 固定上限展开）。
- 差分框架：P1-2 完成后立即建立，默认关闭，显式开启并限时限内存限网络。

## 10. 版本

IL_VERSION = 1。任何字段级变更需升版本并进 roadmap 进度表。

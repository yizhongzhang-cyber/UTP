# UTP Verify

Formal verification for AI-generated code, grounded in He Jifeng & Hoare's Unifying Theories of Programming. Give it a function and a plain-English requirement; it proves whether the code satisfies the requirement or hands you a concrete counterexample.

**Why it exists**: vibe-coding tools generate code faster than humans can review it. Tests sample; this tool proves — for all inputs.

---

## Quick start (Windows)

```powershell
# 1. Prerequisites: Rust, Python 3.10+, Z3 5.5.0
#    Run the setup script (installs missing deps, sets UTP_Z3):
.\setup.ps1

# 2. Add your LLM key (OpenAI-compatible relay)
#    Edit .anthropic-key — replace the placeholder with your key

# 3. Smoke test
$env:UTP_Z3 = "E:\Project\UTP\tools\z3-5.5.0-x64-win\bin\z3.exe"
.\utp-verify\target\release\utp-verify.exe demo

# 4. Verify a real function (auto-detects language)
python run.py --file examples\banking.py --func transfer `
  --req "moves amount from fromBalance to toBalance, neither balance goes negative"
```

---

## Supported languages

| Language | Extension | Notes |
|---|---|---|
| Python | `.py` | AST-exact parsing |
| TypeScript / JavaScript | `.ts` `.tsx` `.js` | Regex |
| Go | `.go` | Regex |
| Java / Kotlin | `.java` `.kt` | Regex |
| C# | `.cs` | Regex, tuple returns |
| C / C++ | `.c` `.cpp` `.cc` `.h` `.hpp` | Regex |
| Verilog / SystemVerilog | `.v` `.sv` | Port extraction → StateMachine |
| VHDL | `.vhd` `.vhdl` | Port extraction → StateMachine |

---

## Verification types

| Type | What it checks | Command |
|---|---|---|
| **Function (Design)** | Pre/post conditions, data invariants, refinement | `check`, `refine` |
| **State machine** | Safety (forbidden states), liveness (reachable states), invariants | `machine` |
| **Concurrent system** | Joint invariants across interleaving components, deadlock | `concurrent` |
| **Protocol** | Service A's output satisfies service B's precondition | `protocol` |

---

## Core commands

### Synthesise + verify (one command)

```powershell
# Any language — auto-detected from extension
python run.py --file src\payments.py --func transfer \
  --req "moves amount between accounts, balances stay non-negative"

# Explicit language
python run.py --file src\banking.go --lang go --func Transfer \
  --req "..." --impl examples\transfer_impl_buggy.json
```

### Synthesise spec only

```powershell
# Function spec (Python)
python synth.py function --file src\payments.py --func transfer \
  --req "..." --out spec.json

# Any language (auto)
python synth.py auto --file src\banking.ts --func transfer \
  --req "..." --out spec.json

# State machine from description
python synth.py machine \
  --desc "Order flow: created → paid → shipped. Cancellation allowed before shipping." \
  --out order_sm.json

# Concurrent system from description
python synth.py concurrent \
  --desc "Two threads sharing a mutex-protected critical section." \
  --out mutex.json

# Hardware module (Verilog/VHDL)
python synth.py verilog --file rtl\uart_rx.v --module uart_rx \
  --desc "UART receiver: idle until start bit, samples 8 data bits, done state." \
  --out uart_sm.json
```

### Verify spec files directly

```powershell
# Check spec consistency
utp-verify check --spec spec.json

# Refinement: does implementation satisfy spec?
utp-verify refine --spec spec.json --imp impl.json

# Same checks, plus a standalone Lean 4 proof certificate
# (omega re-proof of the obligation; `lean file.lean` exits 0 on success)
utp-verify check --spec spec.json --lean-out cert.lean
utp-verify refine --spec spec.json --imp impl.json --lean-out cert.lean

# Z3 proof capture: raw proof terms per obligation, plus rule-count
# summaries and farkas coefficient runs when Z3 used an arith lemma
utp-verify check --spec spec.json --proof-out check.proof
utp-verify refine --spec spec.json --imp impl.json --proof-out refine.proof

# State machine
utp-verify machine --spec order_sm.json

# Concurrent system
utp-verify concurrent --spec mutex.json

# Protocol compatibility
utp-verify protocol --spec protocol.json
```

### MCP server (Cursor / Claude Code)

```powershell
# Add to ~/.cursor/mcp.json:
# { "mcpServers": { "utp-verify": {
#     "command": "E:\\Project\\UTP\\utp-verify\\target\\release\\utp-mcp.exe",
#     "env": { "UTP_Z3": "E:\\Project\\UTP\\tools\\z3-5.5.0-x64-win\\bin\\z3.exe" }
# }}}
```

Tools exposed: `check_spec`, `check_refinement`.

---

## Architecture

UTP Verify has three layers. The **IR layer** (Rust `ir/mod.rs`) encodes programs and specifications uniformly as UTP predicates over observation variables — `Pred` and `Expr` types that cover integer arithmetic, strings, sequences, and state machine references. The **SMT layer** (`smt/mod.rs`, `smt/machine.rs`, `smt/concurrent.rs`) translates these predicates to SMT-LIB2 and discharges proof obligations through a standalone Z3 executable; refinement checks use framed implication, state machines use bounded reachability, and concurrent systems use interleaving product construction. The **LLM synthesis layer** (`synth.py`) extracts function signatures from source files, sends only the signature and a natural-language requirement to an LLM, and parses the returned UTP Design JSON — the function body is never sent, so the spec is derived from intent, not from code.

---

## File layout

```
utp-verify/          Rust core (cargo build --release)
  src/main.rs        CLI: check / refine / machine / concurrent / protocol / demo
  src/mcp.rs         MCP server for Cursor / Claude Code
  src/ir/            UTP predicate IR
  src/smt/           Z3 encoding and dispatch
  src/report/        Result formatting
synth.py             LLM spec synthesis (Python)
run.py               End-to-end pipeline
examples/            Sample specs and source files
tools/z3-*/          Z3 binary (downloaded by setup.ps1)
.anthropic-key       LLM API key (never committed)
```

---

## Spec JSON format (quick reference)

```json
{
  "name": "transfer",
  "params":  [{"name": "from", "ty": "Int"}, {"name": "amount", "ty": "Int"}],
  "returns": [{"name": "from", "ty": "Int"}],
  "pre":  {"Cmp": {"lhs": {"Var": "from"}, "op": "Ge", "rhs": {"Var": "amount"}}},
  "post": {"Cmp": {"lhs": {"PrimedVar": "from"}, "op": "Eq",
                   "rhs": {"Sub": [{"Var": "from"}, {"Var": "amount"}]}}},
  "invariants": [
    {"Cmp": {"lhs": {"PrimedVar": "from"}, "op": "Ge", "rhs": {"IntLit": 0}}}
  ]
}
```

`Var` = pre-state value. `PrimedVar` = post-state value.

### Supported types

| Type | JSON syntax | Z3 encoding |
|---|---|---|
| `Int` | `"Int"` | Int |
| `Bool` | `"Bool"` | Bool |
| `Float` | `"Float"` | Real |
| `Str` | `"Str"` | String |
| `List(T)` | `{"List": "Int"}` | Seq |
| `Option(T)` | `{"Option": "Int"}` | dual-var (`x__some` Bool + `x` T) |
| `WInt{w}` | `{"WInt":{"width":8}}` | BitVec w |
| `Tuple` | `{"Tuple":{"fields":["Int","Bool"]}}` | flattened (`t__0`, `t__1`) |
| `Result<T,E>` | `{"ResultT":{"ok":"Int","err":"Int"}}` | dual-var (`r__ok` Bool + `r__val` T) |
| `Map<K,V>` | `{"MapT":{"key":"Int","val":"Int"}}` | Array K V |
| `Set<T>` | `{"SetT":{"elem":"Int"}}` | Array T Bool |
| `Enum` | `{"EnumT":{"name":"Status"}}` | Int (named constants) |
| `Struct` | `{"StructT":{"name":"Account"}}` | flattened fields |

### Extended predicates

| Predicate | JSON key | Meaning |
|---|---|---|
| Map membership | `MapHasKey` | `(select m k) ≠ sentinel` |
| Set membership | `SetContains` | `(select s e) = true` |
| Option presence | `IsSome` / `IsNone` | `x__some = true/false` |
| Result state | `IsOk` / `IsErr` | `r__ok = true/false` |
| Quantifier | `ForAll` / `Exists` | expanded over bounded range |

### Extended expressions

`Abs`, `Floor`, `Ceil` (Float only) · `MapGet` / `MapSet` · `SetAdd` · `TupleGet` · `FieldGet` · `EnumVal` · `OkVal` / `ErrVal` · `BitAnd` / `BitOr` / `BitXor` / `Shl` / `Shr`

### Design extensions

```json
{
  "name": "...",
  "params": [...], "returns": [...],
  "pre": "...", "post": "...",
  "invariants": [],
  "frame":   ["result"],
  "enums":   [{"name": "Status", "variants": ["Pending","Paid","Shipped"]}],
  "structs": [{"name": "Account", "fields": [{"name": "balance","ty":"Int"}]}]
}
```

`frame` — names of variables the function may modify; all others get `x'=x` constraints automatically.

### Output formats

```powershell
# Default human-readable text
utp-verify check --spec spec.json

# JSON (for tooling / MCP)
utp-verify check --spec spec.json --output json

# SARIF 2.1.0 (GitHub Code Scanning)
utp-verify check --spec spec.json --output sarif

# Skip Z3 if result is cached
utp-verify check --spec spec.json          # auto-caches in .utp-cache.json
utp-verify check --spec spec.json --no-cache  # bypass cache
```

### Python pipeline extras

```powershell
# Synthesise with multi-model voting (set UTP_MODELS=model1,model2,model3)
python synth.py voted --file src\pay.py --func transfer --req "..."

# Use docstring as requirement automatically
python synth.py auto --file src\pay.py --func transfer --req-from-doc

# Infer spec from test cases
python synth.py from-tests --tests examples\transfer_tests.json --func transfer

# Explain a counterexample in plain language (called automatically by run.py)
python run.py --file src\pay.py --func transfer --req "..."
# add --no-explain to skip LLM explanation
```

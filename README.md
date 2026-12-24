<p align="center">
  <img src="docs/assets/banner.png" alt="UTP Verify: formal verification for AI-generated code. Prove it. Don't just test it." width="920">
</p>

<p align="center">
  <a href="https://github.com/yizhongzhang-cyber/UTP/actions/workflows/verify.yml"><img src="https://github.com/yizhongzhang-cyber/UTP/actions/workflows/verify.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/yizhongzhang-cyber/UTP/releases/latest"><img src="https://img.shields.io/github/v/release/yizhongzhang-cyber/UTP?color=fb6712" alt="Release"></a>
  <img src="https://img.shields.io/badge/license-AGPL--3.0-2a1a12" alt="License AGPL-3.0">
  <img src="https://img.shields.io/badge/Z3-SMT-1f6feb" alt="Z3 SMT">
  <img src="https://img.shields.io/badge/Lean-4-5c4ee5" alt="Lean 4">
  <a href="https://yizhongzhang-cyber.github.io/UTP/"><img src="https://img.shields.io/badge/website-UTP%20Verify-fc9225" alt="Project website"></a>
</p>

# UTP Verify

**Version 0.10.0**

Formal verification experiments for AI-generated code, grounded in He Jifeng & Hoare's Unifying Theories of Programming. Point it at a vibe-coded project; it walks the source tree, builds an understanding of what the project does, checks the synthesised UTP specifications with Z3, and — for the supported source-language subset — refinement-checks translated code against those specifications.

**What this version can and cannot claim.** Verification of *code* (as opposed to specifications) is available only for the Python and TypeScript/JS translator subset listed below; anything outside that subset is reported as unsupported, not as verified. Project-wide scans verify specifications and any translatable functions — a run without an implementation checks spec consistency only and is reported as such. Machine cross-paradigm refinement is advisory. Probabilistic thresholds other than 0/1 have no sound semantics yet (see roadmap P0-6). "Verified" always means "discharged by Z3 under the stated obligations", never a general correctness proof.

### Language support levels (current, honest)

| Level | Languages |
|---|---|
| Spec → code refinement via deterministic translation (subset: straight-line, guarded branches, bounded counting loops, pure arithmetic/builtin calls) | Python, TypeScript/JavaScript |
| Spec paradigms checkable standalone (Design, StateMachine, Concurrent, Protocol, CSP, probabilistic) | JSON spec inputs |
| Discovery / spec synthesis only — **no code verification** | Go, Rust, Java, Kotlin, C#, C, C++, Solidity, Verilog, SystemVerilog, VHDL |

The unified predicate layer compiles Designs, StateMachines, ConcurrentSystems and Protocols into one predicate representation; Concurrent/Protocol compilation exists at library level only and is not exposed as a CLI command in this version.

### What's new in 0.10.0

- **Machine⊑Machine strengthened** — `check_unified_refinement` now runs three checks for Machine pairs: (1) Z3 step-relation predicate implication using the corrected **disjunctive** step encoding `∨_t (state=from ∧ guard ∧ state'=to ∧ updates)`; (2) initial-state name equality; (3) forbidden-state containment (`spec.forbidden ⊆ imp.forbidden`). The old implication-of-conjunctions encoding was semantically unsound for the refinement direction; the disjunctive form is correct UTP reactive semantics.
- **Concurrent and Protocol predicates (library level)** — `concurrent_to_upred` and `protocol_to_upred` compile those IRs into the unified predicate layer, with unit tests. They are **not yet wired into any CLI command**; users cannot invoke them in this version. Cross-paradigm refinement remains advisory only.
- Machine state matching currently uses state indexes; name-based matching is planned (roadmap P0-10).

### What's new in 0.9.0

- **TypeScript/JS source translation** (`tools/ts_translate.py`) — deterministic TypeScript function body → UTP Design JSON without an LLM. Supports `const`/`let` declarations, `+=`/`-=`/`*=`/`/=` assignments, `if/else`, bounded `for` loops with closed-form accumulation (same patterns as `py_translate`), ternary in `return` position, and `Math.floor/abs/min/max`. 63/63 tests.
- **`synth.py translate` auto-dispatch** — `python synth.py translate --file banking.ts --func transfer` now routes `.ts`/`.js` files to `ts_translate` automatically; `.py` files continue to use `py_translate`.
- **Updated examples** — `examples/banking.ts` extended with `transferBuggy`, `clampedDiscount`, `classify`, `sumRange`, `dotProduct`, `absVal`.

### What's new in 0.8.0

- **CI Z3 integration tests** — `verify.yml` now runs `cargo test --features z3_integration` on every push/PR, including the transfer correct/buggy regression pair. Unified-layer semantic regressions are caught by CI immediately.
- **Enum/Struct support in unified layer** — `UPred` now carries `enums` and `structs` from the source IR. `predicate_implication_check` merges both sides and passes them to `check_impl_typed`, so enum constants (`<ty>_<variant>`) and StructT field symbols are always declared before use. Designs and StateMachines with enum or struct fields no longer risk false passes or Z3 errors in cross-paradigm queries.

### What's new in 0.7.0

- **Unified predicate layer** — Design and StateMachine specs compile to a common `UPred` over an observation space. Design⊑Design delegates to the full legacy obligation set (pre-weakening, post-strengthening, safety, invariants) so the unified path is never weaker than the classic `refine` command.
- **`unified-refine` CLI subcommand** — `utp-verify unified-refine --chain req.json impl.json` checks every consecutive link in an ordered refinement chain. Design-to-Design links are the supported path in this release; mixed Design/StateMachine chains are accepted as input but are not yet a complete cross-paradigm proof.
- **MCP `check_refinement_chain`** — 11th MCP tool; accepts a JSON array of spec files and reports per-link ✓/✗. Design-to-Design links use the same obligations as `refine`.
- **spec_quality scorer** (`tools/spec_quality.py`) — scores postcondition coverage and precondition strength in [0, 1]; LOW_QUALITY (< 0.6) triggers automatic `--voted` re-run when `UTP_MODELS` is set.
- **`range(a,b)` and nested loops** (`py_translate`) — closed-form sum `m*a + m*(m-1)//2`; nested loop inner delta multiplied by outer count; `len/abs/min/max` as IR primitives. 63/63 tests.
- **Lean 4 termination/start-vacuity certificates** — `lean/HealthinessCert.lean` certifies the start-vacuity obligation (`¬ok ⊢ ¬ok'`) and the Total-termination claim (`ok ∧ pre ⊢ ok'`) propositionally; goals closed by `simp_all` or `omega`. **Note**: these are NOT proofs of UTP H1/H2 as defined in the theory. Proper H1 (`P = ok ⇒ P`) and H2 (`P[false/ok'] ⇒ P[true/ok']`) formalisation is deferred to roadmap task P1-3.
- **Benchmark suite** — `bench/specs/` expanded to 50 JSON specs covering all paradigms; `batch --dir bench/specs` runs in CI.

### What's new in 0.6.0

- **ok/ok' start-vacuity and termination check** — Design specs can declare `"ok_observable": true` and `"termination": "Total"`; the checker runs abort-path detection (zero divisors under the precondition). The conditions encoded are start-vacuity (`¬ok ⊢ ¬ok'`) and total-termination (`ok ∧ pre ⊢ ok'`), historically called "H1/H2" in this codebase but **not** the UTP H1/H2 predicate equations — that naming has been corrected.
- **Unified refinement query** — ok-observable spec+impl pairs collapse into one complete-implication Z3 query.
- **Bounded for-range translation** (`py_translate`) — `range(n)` closed-form sums; pure builtins `len/abs/min/max`.

### What's new in 0.5.2

- **Incremental scan**: file-hash change detection — `--resume` now re-verifies functions in modified files automatically; unchanged files are still skipped
- **Multi-model voting**: `--voted` flag in `run.py` and `tools/project_scan.py` calls `synthesize_spec_voted` for higher-accuracy specs (set `UTP_MODELS=gpt-4o,deepseek-chat`)
- **docs**: homepage hero and closed-loop diagram redesign

### What's new in 0.5.1

- **MCP agent JSON output** — all MCP verification tools now accept `"format": "json"`. The response is a structured object the calling AI (Cursor, Claude Code) can parse directly: `obligations[]` (each with status/label), `counterexample[]` (the exact Z3 witness values), and `next_steps[]` (concrete instructions — what failed, how to fix it, which tool to call again after editing). This closes the verify → fix → re-verify loop without any LLM inside the server.

### What's new in 0.5.0

- **Whole-project scan** — `python tools/project_scan.py --project ./my-app` discovers every function across 13 language extensions, runs the full pipeline, and produces a ledger + report. No manual `--func` per function.
- **Two-level AI understanding** — Pass 1 reads the directory tree, function signatures and README (never function bodies) in a single LLM call and returns a plain-English project summary, a module map, and a priority/orphan tag per function. Pass 2 injects that module context into each per-function intent inference, so intent accuracy improves substantially for functions that only make sense inside their module.
- **Persistent ledger (`ledger.json`)** — crash-safe register (台账) updated after each function. `--resume` resumes an interrupted scan; `--phase report` regenerates HTML from the ledger without re-verifying.
- **Project Understanding report section** — the HTML report opens with the AI-inferred project summary, module table, critical-path functions, and an orphan-function warning.
- **HTML gate report** (0.4.2) — `utp-verify gate --html-out report.html` — programmer-readable, works offline.
- **MCP markdown output** (0.4.2) — all MCP tools accept `"format": "markdown"` for GFM tables in Cursor/VS Code.
- **CSP trace-failure model** (0.4.1) — 7 obligations per reactive process.
- **Python source translation** (0.4.0) — `tools/py_translate.py`; 38/38 tests.

**Why it exists**: vibe-coding tools generate code faster than humans can review it. Tests sample; this tool proves — for all inputs — and tells the calling AI exactly what to fix.

<p align="center">
  <a href="https://yizhongzhang-cyber.github.io/UTP/">Website</a> ·
  <a href="https://github.com/yizhongzhang-cyber/UTP/releases/latest">Download v0.10.0</a> ·
  <a href="docs/README.md">中文文档</a> ·
  <a href="CONTRIBUTING.md">Contributing</a> ·
  <a href="docs/RELEASING.md">Releasing</a> ·
  <a href="ROADMAP.md">Roadmap</a> ·
  <a href="LICENSE">AGPL-3.0</a>
</p>

## Try the demo

The built-in demo needs no LLM key. `setup.ps1` installs Z3 and builds the verifier.

```powershell
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
.\setup.ps1
.\utp-verify\target\release\utp-verify.exe demo
```

Linux / macOS:

```bash
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
bash setup.sh
./utp-verify/target/release/utp-verify demo
```

The demo checks a correct bank transfer, then shows a concrete counterexample for a buggy one:

```
Case 1: Correct transfer implementation
✓ All properties verified for `transfer_correct`

Case 2: Buggy transfer (AI forgot balance check)
✗ Property violation found in `transfer_buggy`
  Counterexample:
    from' = - 1
    amount = 0
```

Downloads:

- Windows: [utp-verify-v0.10.0-windows-x64.zip](https://github.com/yizhongzhang-cyber/UTP/releases/download/v0.10.0/utp-verify-v0.10.0-windows-x64.zip)
- Linux: [utp-verify-v0.10.0-linux-x64.tar.gz](https://github.com/yizhongzhang-cyber/UTP/releases/download/v0.10.0/utp-verify-v0.10.0-linux-x64.tar.gz)

## Contents

- [Try the demo](#try-the-demo)
- [How it works](#how-it-works)
- [Quick start](#quick-start)
- [Verification report](#html-verification-report-v042)
- [Supported languages](#supported-languages)
- [Verification types](#verification-types)
- [Core commands](#core-commands)
- [Architecture](#architecture)
- [File layout](#file-layout)
- [Spec JSON format](#spec-json-format-quick-reference)
- [Examples](#examples)
- [License](#license)

---

## How it works

<p align="center">
  <img src="docs/assets/pipeline.png" alt="UTP Verify pipeline: requirement, LLM spec, UTP IR, Z3 and Lean 4, then proof, counterexample, or repair" width="920">
</p>

1. You provide a function and a plain-English requirement.
2. The LLM sees only the signature and the requirement, then writes a UTP Design spec.
3. The Rust core encodes the program and the spec as UTP predicates.
4. Z3 searches for a proof or a counterexample; Lean 4 independently checks the certificate.
5. A failing run can feed the counterexample back into a repair loop.

---

## Quick start

Clone this repository first:

```powershell
git clone https://github.com/yizhongzhang-cyber/UTP
cd UTP
```

### Windows

```powershell
# 1. Prerequisites: Rust, Python 3.10+, Z3 5.5.0
#    Run the setup script (installs missing deps, builds the binary, writes .utp-config.json):
.\setup.ps1

# 2. Add your LLM key — edit .utp-config.json and set "api_key"
#    (copy .utp-config.example.json as a starting point)

# 3. Smoke test
.\utp-verify\target\release\utp-verify.exe demo

# 4. Verify a real function (auto-detects language)
python run.py --file examples\banking.py --func transfer `
  --req "moves amount from fromBalance to toBalance, neither balance goes negative"
```

### Linux / macOS

```bash
# 1. Prerequisites: Rust, Python 3.10+, Z3 5.5.0
#    Run the setup script (installs missing deps, builds the binary, writes .utp-config.json):
bash setup.sh

# 2. Add your LLM key — edit .utp-config.json and set "api_key"
#    (copy .utp-config.example.json as a starting point)

# 3. Smoke test
./utp-verify/target/release/utp-verify demo

# 4. Verify a real function (auto-detects language)
python run.py --file examples/banking.py --func transfer \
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
| Solidity | `.sol` | Regex, signature + security notes (payable, uint underflow) |

---

## Verification types

| Type | What it checks | Command |
|---|---|---|
| **Function (Design)** | Pre/post conditions, data invariants, refinement | `check`, `refine` |
| **State machine** | Safety (forbidden states), liveness (reachable states), invariants, LTL, livelock | `machine` |
| **Concurrent system** | Joint invariants across interleaving components, deadlock, livelock | `concurrent` |
| **Protocol** | Service A's output satisfies service B's precondition | `protocol` |
| **Completeness** | Pre too strong (clause removable), post too weak (trivial or invariant gap) | `complete` |
| **Probabilistic** | Probability lower bound: post_certain must hold always, post_probable must hold for ≥ threshold fraction of outcomes | `probabilistic` |
| **Reactive / CSP** | R1 prefix closure, R2 extension freedom, R3min (empty trace), accept/refuse trace consistency, deadlock freedom | `csp` |
| **Batch** | Whole directory of JSON specs, auto-detects type, aggregated SARIF | `batch` |

---

## Core commands

### Synthesise + verify (one command)

```powershell
# Any language — auto-detected from extension
python run.py --file src\payments.py --func transfer \
  --req "moves amount between accounts, balances stay non-negative"

# Zero manual requirement: the LLM reads the body and infers the intent,
# then the spec is synthesised from the signature alone (v0.4.0)
python run.py --file src\payments.py --func transfer --infer-intent

# Deterministic impl side: translate the Python body to an implementation
# Design (no LLM) and refine-check it against the synthesised spec (v0.4.0)
python run.py --file src\payments.py --func transfer --infer-intent --from-source

# Explicit language
python run.py --file src\banking.go --lang go --func Transfer \
  --req "..." --impl examples\transfer_impl_buggy.json
```

### Verify a reactive/CSP process (v0.4.0)

```powershell
# Trace-model healthiness: R1 prefix closure, R2 extension freedom,
# R3min (empty trace), accept/refuse consistency, deadlock freedom
utp-verify csp --spec examples\csp_payment.json

# A broken process (a prefix of an accepted trace is refused) exits 1
utp-verify csp --spec examples\csp_payment_broken.json
```

The ReactiveDesign JSON declares an event `alphabet`, the finite traces the
process `accept`s, the traces it `refuse`s, a `trace_bound`, and an optional
`deadlock_free` claim. `batch` and `gate` auto-detect CSP specs via the
`alphabet` key and verify them the same way.

### Deterministic Python → impl Design (v0.4.0)

```powershell
# Translate a Python function body to an implementation Design JSON — no LLM
python synth.py translate --file examples\banking.py --func transfer \
  --out impl.json

# Optional: align the impl's return names with a synthesised spec
python synth.py translate --file examples\banking.py --func transfer \
  --spec-file transfer_spec.json --out impl.json

# Standalone translation of unsupported constructs fails loudly
python tools\test_py_translate.py   # 23/23 tests
```

The translator (`tools/py_translate.py`) covers straight-line assignments,
augmented assignments, and `if`/`elif`/`else` with path-merging into an
`Implies`-guarded postcondition. Loops, function calls, collection literals,
and attribute access raise `TranslationError` instead of guessing — the
deterministic path only makes claims it can prove.

### HTML verification report (v0.4.2)

One command produces a complete, human-readable verification report as a single self-contained HTML file — no web server, no external assets, opens offline in any browser:

```powershell
utp-verify gate --dir examples\ --html-out report.html
```

The report is written for programmers who have never heard of UTP. Reading order follows how a reviewer actually thinks:

| Section | What the reader sees |
|---|---|
| **00 · AI 代码理解** | For each verified object: the LLM-inferred plain-language description of what the code does (from `_inferred_intent`), plus the modelling summary and parameter list. For hand-written specs without intent, a plain description is derived from the model structure automatically. |
| **01 · 什么是形式化验证** | One paragraph contrasting tests (sampling) with this tool (exhaustive proof over all inputs). |
| **02 · 建模清单** | A table of every checked object — name, file, type (函数契约 / 状态机 / CSP 进程 / 并发系统 / 接口协议), key elements (params, states, transitions, event alphabet, interface vars), and pass/fail. |
| **03 · 验证结果明细** | Collapsible cards: each obligation in plain Chinese with its explanation, Z3-generated counterexamples in a highlighted code block, and fix suggestions. |
| **04 · 数字汇总** | Totals: checked / passed / failed / pass rate. |
| **05 · 总裁决** | Large PASS/FAIL verdict with actionable summary. |

👉 **[Live demo of the report](docs/report-demo.html)** — open in any browser, no server needed.

<details>
<summary><strong>报告结构预览（点击展开）</strong></summary>

```
┌─────────────────────────────────────────────────────────────────┐
│  🔍 UTP Verify — 形式化验证报告                 ✗ 存在失败      │
│  v0.5.1 · examples/ · 104 个规约                                │
│  ████████████████████████░░░░░░  78/104 通过 · 75%             │
├─────────────────────────────────────────────────────────────────┤
│  00 · AI 代码理解                                               │
│  ┌──────────────────────────────────────────────────────────┐  │
│  │ 💬 LLM 推断意图                                           │  │
│  │  transfer_spec.json  [函数契约]  ✓ 通过                   │  │
│  │  "这个函数执行银行转账：把 amount 从 from_balance 转移     │  │
│  │   到 to_balance，保证两个账户余额均 ≥ 0，总金额守恒。"    │  │
│  │  📐 前置条件 + 后置条件 + 2 条不变量                      │  │
│  │  🔑 参数：from_balance, to_balance, amount                │  │
│  └──────────────────────────────────────────────────────────┘  │
│  ┌──────────────────────────────────────────────────────────┐  │
│  │ 💬 LLM 推断意图                                           │  │
│  │  train_gate_unsafe.json  [并发系统]  ✗ 失败               │  │
│  │  "铁路道口安全控制：火车与闸门两个并发状态机，要求火车     │  │
│  │   进入道口时闸门必须关闭——此版本缺少同步，存在漏洞。"     │  │
│  └──────────────────────────────────────────────────────────┘  │
├─────────────────────────────────────────────────────────────────┤
│  02 · 建模清单（104 行，可按类型/结果筛选）                     │
│  # │ 文件名                    │ 类型   │ 建模对象        │ 结果│
│  1 │ transfer_spec.json        │ 函数契约│ transfer(...)  │ ✓  │
│  2 │ csp_payment.json          │ CSP进程 │ payment_process│ ✓  │
│  3 │ train_gate_unsafe.json    │ 并发系统│ train_gate     │ ✗  │
│  …                                                              │
├─────────────────────────────────────────────────────────────────┤
│  03 · 验证结果明细（可折叠卡片）                                │
│  ▼ train_gate_unsafe.json  [并发系统]  ✗ 失败                  │
│    ✗ 联合不变量违反 — train=in_crossing 时 gate 应=closed      │
│    🔍 Z3 反例：                                                 │
│       步骤1：train=approaching, gate=open                       │
│       步骤2：train=in_crossing,  gate=open ← 漏洞在此          │
│    ✓ 无死锁                                                     │
├─────────────────────────────────────────────────────────────────┤
│  04 · 数字汇总   05 · 总裁决                                    │
│  104规约  ✓78通过  ✗26失败  75%    ✗ 存在26项失败，需修复后部署 │
└─────────────────────────────────────────────────────────────────┘
```

</details>

The same gate run can emit SARIF, Lean certificates, and a JSON manifest alongside the HTML report:

```powershell
utp-verify gate --dir specs\ --sarif-out gate.sarif `
  --manifest-out gate-manifest.json --html-out report.html
```

Specs synthesised with `run.py --infer-intent` carry their inferred intent automatically, so section 00 fills with real pipeline output.

### Whole-project scan: discover, verify, ledger, report (v0.5.0)

Point the scanner at any source tree — it walks the directory, discovers every function across supported languages (Python, TypeScript/JS, Go, Rust, Java/Kotlin/C#, C/C++, Solidity), runs the full pipeline per function (LLM intent inference → spec synthesis → Z3 verification), and maintains a crash-safe ledger.

```powershell
# Full pipeline: scan → verify → report
python tools/project_scan.py --project ..\my-vibe-coded-app

# Dry-run: discover functions only, no LLM calls
python tools/project_scan.py --project .\examples --phase scan

# Resume an interrupted scan; skip already-verified functions
python tools/project_scan.py --project .\src --resume

# Regenerate the HTML report from the ledger without re-verifying
python tools/project_scan.py --project .\src --phase report
```

Outputs, all under `<project>/.utp/`:

| File | Purpose |
|---|---|
| `ledger.json` | Persistent register (台账) of every scanned function: id, file, language, status, intent, obligations, counterexample, spec path, timestamps. Updated after each function, so an interrupted scan resumes losslessly. |
| `specs/` | Synthesised spec JSONs, one per function (`<file>__<func>_spec.json`), each carrying `_inferred_intent`. |
| `scan-report.html` | Self-contained report built **from the ledger**: intent cards per function (section 00), expandable inventory table with Z3 counterexamples (section 01), overall verdict. |

Useful flags: `--langs .py,.ts` (extension filter), `--include-private`, `--max-funcs N` (cap the run), `--no-lean` (Z3 only), `--no-llm` (skip intent inference), `--force` (re-verify everything), `--exclude DIR` (skip extra dirs). Test directories (`test_*`, `*_test.*`, `*.spec.ts`), build artefacts (`node_modules`, `target`, `build`, `dist`), entry points (`main`/`init`) and dunder methods are skipped automatically.

### Batch verify a directory of specs

```powershell
# Verify every JSON spec in a directory (auto-detects design/machine/concurrent/protocol/csp)
python run.py --spec-dir examples\

# Equivalent direct binary call; write an aggregated SARIF file
utp-verify batch --dir examples\ --output results.txt --sarif-out results.sarif

# Filter to a subset by glob pattern
utp-verify batch --dir examples\ --filter "solidity_*" --output sarif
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

# Solidity function (also works with `synth auto --file contract.sol`)
python synth.py solidity --file examples\banking.sol --func transfer \
  --req "moves amount from the sender's balance to the recipient's, neither balance goes negative" \
  --out transfer_spec.json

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

# Ordered Design refinement chain (v0.7.0)
utp-verify unified-refine --chain req.json impl.json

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

### MCP server (Cursor / Claude Code / Codex CLI)

```jsonc
// Cursor / Claude Code — add to ~/.cursor/mcp.json:
{
  "mcpServers": {
    "utp-verify": {
      "command": "/path/to/utp-verify/target/release/utp-mcp",
      "env": { "UTP_Z3": "/path/to/z3" }
    }
  }
}
```

```toml
# OpenAI Codex CLI — add to ~/.codex/config.toml:
[mcp_servers.utp-verify]
command = "/path/to/utp-verify/target/release/utp-mcp"
env = { UTP_Z3 = "/path/to/z3" }
```

Replace `/path/to/utp-verify` with your install directory and `/path/to/z3` with the Z3 binary path set by `setup.sh` / `setup.ps1`. A local template is in `mcp-config.example.json`; copy it to `mcp-config.json` and fill in your own paths. `mcp-config.json` stays on your machine and is not committed.

Tools exposed (all accept a JSON string or a path to a .json file):

| Tool | Checks |
|---|---|
| `check_spec` | Design consistency (pre/post/invariants) |
| `check_refinement` | Implementation refines requirement spec |
| `check_machine` | StateMachine safety/liveness/invariants/LTL |
| `check_protocol` | Two-service interface compatibility |
| `check_concurrent` | Concurrent joint invariants & deadlock |
| `check_complete` | Spec completeness (pre too strong / post too weak) |
| `check_csp` | Reactive/CSP process healthiness (R1/R2/R3min, deadlock) |
| `check_csp_refinement` | CSP trace-inclusion refinement: Q ⊑_T P |
| `check_refinement_chain` | Ordered refinement chain; Design-to-Design uses the same obligations as `refine` |
| `batch_dir` | Batch-verify a directory (`dir`, optional `filter` glob) |
| `spec_diff` | Semantic diff: EQUIVALENT / STRENGTHENING / BREAKING / INCOMPATIBLE |

All tools that return a `Report` accept three output formats:

| `format` value | Output | Best for |
|---|---|---|
| `"text"` (default) | Plain text with ✓/✗ symbols | terminal, CI logs |
| `"markdown"` | GFM table | Cursor chat, VS Code Markdown preview, GitHub comments |
| `"json"` | Structured object | AI agents (Cursor, Claude Code) — parse obligations, counterexample, next steps programmatically |

**Agent JSON format** (`"format": "json"`) — the response the calling AI gets when verification fails:
```json
{
  "tool": "utp-verify",
  "design": "transfer",
  "passed": false,
  "obligations": [
    {"status": "passed", "label": "Precondition satisfiable"},
    {"status": "failed", "label": "Frame violation: untouched' ≠ untouched"}
  ],
  "counterexample": ["untouched = 0", "x = 0", "untouched' = 999"],
  "next_steps": [
    "Fix `transfer` so the failing obligations above hold for ALL inputs, not just the sampled ones.",
    "Repair the code in the editor/workspace yourself — do NOT ask this server to edit files.",
    "Reproduce with this counterexample input first: untouched = 0; x = 0; untouched' = 999",
    "After editing, call check_spec again with the updated spec to re-verify.",
    "Repeat until passed=true — only then is the fix proved, not merely tested."
  ]
}
```

The server stays LLM-free and only provides ground truth. The calling agent edits the code, then calls back — the loop closes without any LLM inside the verifier.

---

## Architecture

<p align="center">
  <img src="docs/assets/architecture.png" alt="UTP Verify architecture: LLM synthesis, UTP IR, and SMT/Z3 plus Lean 4, with CLI, pipeline, MCP, and report surfaces" width="920">
</p>

UTP Verify has three layers. The **IR layer** (Rust `ir/mod.rs`) encodes programs and specifications uniformly as UTP predicates over observation variables — `Pred` and `Expr` types that cover integer arithmetic, strings, sequences, maps, sets, bit-vectors, and state machine references, plus a `ReactiveDesign` type for CSP processes over the trace model. `BigLit` handles arbitrary-precision integer constants (uint256 scale). The **SMT layer** (`smt/mod.rs`, `smt/machine.rs`, `smt/concurrent.rs`) translates these predicates to SMT-LIB2 and discharges proof obligations through a standalone Z3 executable; refinement checks use framed implication, state machines use bounded reachability with optional k-induction, concurrent systems use interleaving product construction, reactive/CSP processes are checked against R1/R2/R3min healthiness and deadlock obligations over finite trace sets, and Map/Set quantifier predicates with a `bound` field are expanded inline to avoid Z3 quantifier instability. The **LLM synthesis layer** (`synth.py`) extracts function signatures from source files, sends only the signature and a natural-language requirement to an LLM, and parses the returned UTP Design JSON — the spec is derived from intent, not from code. The function body reaches the LLM in exactly one place: `--infer-intent` (and `auto-verify`), where it is read to produce a one-sentence requirement when the user supplies none; a deterministic translator (`tools/py_translate.py`) covers the opposite direction, turning straight-line and if/else Python bodies into implementation Designs without any LLM call.

---

## File layout

```
utp-verify/          Rust core (cargo build --release)
  src/main.rs        CLI: check / refine / machine / concurrent / protocol / complete / probabilistic / csp / batch / gate / demo
  src/mcp.rs         MCP server (11 tools) for Cursor / Claude Code / Codex CLI
  src/ir/            UTP predicate IR (14 types, BigLit, MapDelete, SetRemove)
  src/smt/           Z3 encoding and dispatch (bound expansion for Map/Set quantifiers)
  src/report/        Result formatting (SARIF, JSON, text)
synth.py             LLM spec synthesis (Python, 11 languages)
run.py               End-to-end pipeline (--file single / --spec-dir batch)
examples/            Sample specs and source files used by the README and CI
bench/               37 benchmark specs (functions / machines / concurrent / protocol / prob)
docs/                Markdown documentation, homepage, and README artwork
tools/               spec_diff.py, py_translate.py, and helper scripts
VERSION              Current software version
lean/                Lean 4 proof certificates emitted by the verifier
CONTRIBUTING.md      How to report bugs and send pull requests
docs/RELEASING.md    How to push updates, refresh the banner, and publish a release
ROADMAP.md           Public plan for the next releases
SECURITY.md          How to report a vulnerability
.utp-config.json     LLM + tool configuration (never committed — copy from .utp-config.example.json)
mcp-config.json      Local MCP client config (never committed — copy from mcp-config.example.json)
```

`download/` is a local installer cache and is not part of the public repository.

Check the installed version:

```powershell
.\utp-verify\target\release\utp-verify.exe --version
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
| `Char` | `"Char"` | String (len=1) |
| `List(T)` | `{"List": "Int"}` | Seq |
| `Option(T)` | `{"Option": "Int"}` | dual-var (`x__some` Bool + `x` T) |
| `WInt{w}` | `{"WInt":{"width":8}}` | BitVec w (8/16/32/64) |
| `Tuple` | `{"Tuple":{"fields":["Int","Bool"]}}` | flattened (`t__0`, `t__1`) |
| `Result<T,E>` | `{"ResultT":{"ok":"Int","err":"Int"}}` | dual-var (`r__ok` Bool + `r__val` T) |
| `Map<K,V>` | `{"MapT":{"key":"Int","val":"Int"}}` | Array K V |
| `Set<T>` | `{"SetT":{"elem":"Int"}}` | Array T Bool |
| `Enum` | `{"EnumT":{"name":"Status"}}` | Int (named constants) |
| `Struct` | `{"StructT":{"name":"Account"}}` | flattened fields |

### Extended predicates

| Predicate | JSON key | `bound` supported | Meaning |
|---|---|---|---|
| Map membership | `MapHasKey` | — | `(select m k) ≠ sentinel` |
| Map empty | `MapEmpty` | ✓ | all keys equal sentinel |
| Map universal | `MapForAll` | ✓ | ∀ keys present: body holds |
| Map existential | `MapExists` | ✓ | ∃ key present: body holds |
| Set membership | `SetContains` | — | `(select s e) = true` |
| Set subset | `SetSubset` | ✓ | ∀ e in sub: e in sup |
| Set empty | `SetEmpty` | ✓ | all elements false |
| Set existential | `SetExists` | ✓ | ∃ element: body holds |
| Option presence | `IsSome` / `IsNone` | — | `x__some = true/false` |
| Result state | `IsOk` / `IsErr` | — | `r__ok = true/false` |
| Quantifier | `ForAll` / `Exists` | ✓ | expanded over bounded range |

**`bound` field**: add `"bound": {"IntLit": n}` to any ✓ predicate to expand it into `n` base predicates at encode time — no Z3 quantifier is emitted, eliminating quantifier instability on small finite domains.

```json
{"MapForAll": {"map": {"Var": "balances"}, "key_var": "k",
               "sentinel": {"IntLit": 0},
               "body": {"Cmp": {"lhs": {"MapGet": {"map": {"Var": "balances"},
                                                   "key": {"Var": "k"}}},
                                "op": "Ge", "rhs": {"IntLit": 0}}},
               "bound": {"IntLit": 3}}}
```

### Extended expressions

| Expression | JSON key | Notes |
|---|---|---|
| Map read | `MapGet{map,key}` | `(select m k)` |
| Map write | `MapSet{map,key,val}` | `(store m k v)` |
| Map delete (sentinel write) | `MapDelete{map,key,sentinel}` | `(store m k s)` |
| Set add | `SetAdd{set,elem}` | `(store s e true)` |
| Set remove | `SetRemove{set,elem}` | `(store s e false)` |
| Arbitrary-precision integer | `{"BigLit": "115792..."}` | uint256-scale constants, bypasses i64 limit |
| Float ops | `Abs` / `Floor` / `Ceil` | Real only |
| Bit ops | `BitAnd` / `BitOr` / `BitXor` / `Shl` / `Shr` | WInt (BitVec) only |
| Tuple/Struct/Enum | `TupleGet` / `FieldGet` / `EnumVal` | index / field-name / variant |
| Result accessors | `OkVal` / `ErrVal` | value inside Ok/Err |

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

# SARIF 2.1.0 (GitHub Code Scanning) — works for ALL commands:
# check/refine → UTP001, machine → UTP002, concurrent → UTP003,
# protocol → UTP004, complete → UTP005, csp → UTP006
utp-verify check      --spec spec.json        --output sarif
utp-verify machine    --spec order_sm.json    --output sarif
utp-verify concurrent --spec mutex.json       --output sarif
utp-verify protocol   --spec protocol.json    --output sarif
# --sarif-out file.sarif writes the file as well; --no-cache forces a fresh Z3 run

# Batch: aggregate SARIF across a whole directory
utp-verify batch --dir examples\ --output results.txt --sarif-out results.sarif

# Skip Z3 if result is cached (default); bypass with --no-cache
utp-verify check --spec spec.json
utp-verify check --spec spec.json --no-cache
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

---

## Solidity verification templates

Ready-made specs in `examples/` cover the most common Solidity security patterns:

| File | Pattern verified |
|---|---|
| `solidity_uint32_add.json` | uint32 overflow guard (`a + b ≤ 2³²-1`) |
| `solidity_uint256_add.json` | uint256 overflow guard (`a + b ≤ 2²⁵⁶-1`, uses `BigLit`) |
| `solidity_cei_withdraw.json` | CEI (Checks-Effects-Interactions) withdraw + MapForAll balance ≥ 0 |
| `solidity_reentrancy_guard.json` | Reentrancy lock acquire/release + balance invariant |
| `solidity_erc20_transfer.json` | ERC-20 dual-balance MapSet + conservation invariant |

Use them as starting points for your own contract specs:

```powershell
# Verify the ERC-20 transfer template
utp-verify check --spec examples\solidity_erc20_transfer.json

# Synthesise a spec for your own Solidity function
python synth.py solidity --file contracts\Token.sol --func transfer \
  --req "moves amount from sender to recipient, neither balance goes negative" \
  --out transfer_spec.json
```

---

## Semantic spec diff

Detect semantic breaking changes between two versions of a spec:

```powershell
python tools/spec_diff.py examples/transfer_req_spec.json examples/transfer_impl_correct.json
python tools/spec_diff.py examples/transfer_req_spec.json examples/transfer_impl_buggy.json
```

Output shows whether the new spec is `EQUIVALENT`, `STRENGTHENING`, `BREAKING`, or `INCOMPATIBLE`
relative to the old one, plus individual pass/fail for each refinement direction.

```
Semantic diff: old.json -> new.json
Old spec:  ✓ consistent (transfer)
New spec:  ✓ consistent (transfer_buggy_impl)
New refines old: ✗
Old refines new: ✓
Classification: BREAKING
```

Flags:

| Flag | Effect |
|---|---|
| `--json` | Emit machine-readable JSON |
| `--exe path` | Override utp-verify binary location |
| `--z3 path` | Override Z3 binary (default: `UTP_Z3` env var) |
| `--watch` | Poll both files every 2 s and re-run on change |

Exit code is 0 for EQUIVALENT or STRENGTHENING, 1 for BREAKING / INCOMPATIBLE / invalid spec.

---

## Interactive spec refinement

Add natural-language constraints one round at a time. Each round re-synthesises
the spec with the accumulated requirement and re-verifies it with Z3; the final
accepted spec is written to `--out`.

```powershell
# Interactive mode: prompts "Add a constraint" after each verification round.
# Press Enter with no text to accept the current spec; type q to quit.
python synth.py refine-loop --file src\payments.py --func transfer `
  --req "moves amount between accounts" --out spec.json

# Batch (non-interactive): pipe-separated constraints, no prompts.
# Runs one extra round per constraint, writes --out after the last round.
python synth.py refine-loop --file src\payments.py --func transfer `
  --req "moves amount between accounts" `
  --batch "balances stay non-negative|amount must be positive" `
  --out spec.json
```

**Offline smoke test** (no LLM key or network required):

```powershell
$env:UTP_FAKE_LLM = "1"
# UTP_Z3 is set automatically by setup.ps1; override here if needed

python synth.py refine-loop `
  --file examples\banking.py --func transfer `
  --req "transfer moves amount between accounts" `
  --batch "balances stay non-negative|amount must be positive" `
  --out examples\refine_loop_out.json

# Verify the written spec — expect exit 0
utp-verify check --spec examples\refine_loop_out.json --no-cache
```

`UTP_FAKE_LLM=1` bypasses the LLM relay and returns a canned transfer spec
(identical to `examples/transfer_req_spec.json`). Useful for CI and local
offline testing.

---

## Code repair

When verification fails, feed the counterexample back to the LLM to automatically
repair the source function, then re-verify — up to `--max-rounds` times.

```powershell
# Repair a function that fails its requirement
python synth.py repair --file src/payments.py --func transfer `
  --req "moves amount between accounts, balances stay non-negative"

# Save the repaired function to a new file instead of overwriting
python synth.py repair --file src/payments.py --func transfer `
  --req "..." --out src/payments_fixed.py --max-rounds 3
```

Flags:

| Flag | Effect |
|------|--------|
| `--file` | Source file containing the function to repair |
| `--func` | Function name |
| `--req` | Natural-language requirement |
| `--out` | Output file (default: overwrites `--file`) |
| `--max-rounds` | Maximum repair iterations (default: 3) |
| `--lang` | Language override (default: auto-detected) |

The repair loop: synthesise spec → verify → if fail, ask LLM to fix code →
re-extract → re-verify → repeat.

---

## Probabilistic verification (pGCL probability obligations)

Verify that a postcondition holds with probability ≥ a given threshold.
Uses bounded outcome expansion: Z3 checks whether there exists an assignment
where at least ⌈threshold × outcomes⌉ of `outcomes` symbolic results satisfy
`post_probable`.

```powershell
utp-verify probabilistic --spec examples/prob_test.json
```

Spec format:

```json
{
  "type": "probabilistic",
  "name": "nonneg_probable",
  "params":  [{"name": "x",      "ty": "Int"}],
  "returns": [{"name": "result", "ty": "Int"}],
  "pre":           {"Cmp": {"lhs": {"Var":       "x"},      "op": "Ge", "rhs": {"IntLit": 0}}},
  "post_certain":  {"Cmp": {"lhs": {"PrimedVar": "result"}, "op": "Ge", "rhs": {"IntLit": -1000}}},
  "post_probable": {"Cmp": {"lhs": {"PrimedVar": "result"}, "op": "Ge", "rhs": {"IntLit": 0}}},
  "threshold": 0.8,
  "outcomes": 10
}
```

| Field | Meaning |
|-------|---------|
| `post_certain` | Must hold for **all** outcomes (classical Design check) |
| `post_probable` | Must hold for ≥ `threshold` fraction of `outcomes` |
| `threshold` | Probability lower bound (0.0–1.0) |
| `outcomes` | Number of symbolic outcomes to expand (default: 10) |

---

## VS Code extension

A lightweight extension lives in `vscode\utp-verify\`. It adds five commands:
`UTP: Verify current JSON spec` (runs `check` and turns `✗` / `?` output lines
into Problems-panel diagnostics), `UTP: Produce SARIF for current spec`
(runs `check --output sarif` and offers a Save dialog for the `.sarif` file),
`UTP: Batch verify a spec directory` (runs `batch --dir <dir>` and shows
the summary line as a notification), `UTP: Open watch config` (generates a
`.utp-watch.json` template), and `UTP: Repair current source file`
(counterexample-driven repair via the `synth.py repair` loop).

Two automatic behaviours:

- **Verify on save** — set `"utp-verify.autoVerify": true`. Saving a `.json`
  file whose content looks like a UTP spec (contains a `pre` / `post` /
  `states` / `components` / `producer` key) silently re-runs `check`; results
  go to the Problems panel only, no pop-up.
- **Inline counterexample** — when verification fails and the output contains
  a `counterexample: ...` line, the values are shown as an italic annotation
  at the end of the spec's first line (e.g. `⚡ from=10, amount=20`). The
  annotation is cleared automatically once the spec passes again.

Local run only, no marketplace install:

```powershell
cd vscode\utp-verify
code --extensionDevelopmentPath=.
```

Set `utp-verify.exePath` and `utp-verify.z3Path` in VS Code settings first
(`utp-verify.autoVerify` is optional, default off).
See `vscode\utp-verify\README.md` for details and F5 debugging.

### Auto-verify on source file save

Create a `.utp-watch.json` in your workspace root (run `UTP: Open watch config`
to generate a template), then saving any watched source file triggers automatic
verification via the `synth.py` pipeline:

```json
{
  "watches": [
    {
      "file": "src/payments.py",
      "func": "transfer",
      "req": "moves amount between accounts, balances stay non-negative"
    }
  ],
  "pythonPath": "python",
  "synthScript": ""
}
```

Results appear in the **Problems** panel under source `utp-verify-src`.
Run `UTP: Repair current file` (requires a matching watch entry) to trigger
the LLM repair loop directly from the editor.

---

## Examples

The `examples/` directory is included in this repository. It contains sample source files and JSON specs used by the commands above.

| File | Purpose |
|---|---|
| `examples/banking.py` | Sample transfer / discount functions |
| `examples/banking.sol` | Sample Solidity transfer function |
| `examples/transfer_req_spec.json` | Requirement spec for transfer |
| `examples/transfer_impl_correct.json` | Correct implementation spec |
| `examples/transfer_impl_buggy.json` | Buggy implementation spec |
| `examples/order_flow_correct.json` | State-machine example |
| `examples/prob_test.json` | Probabilistic verification example |
| `examples/csp_payment.json` | Passing reactive/CSP payment process |
| `examples/csp_payment_broken.json` | Broken CSP process (prefix refused) |
| `examples/solidity_erc20_transfer.json` | ERC-20 transfer template |

Run a ready-made spec:

```powershell
utp-verify check --spec examples\transfer_req_spec.json
utp-verify machine --spec examples\order_flow_correct.json
utp-verify csp --spec examples\csp_payment.json
```

---

## License

UTP Verify is dual-licensed. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

- **AGPL-3.0** (default, [LICENSE](LICENSE)) — free software, OSI-approved.
  You may use, study, modify, and redistribute it freely. If you build a
  product or service on it and expose it over a network, your own source
  must also be released under AGPL-3.0.
- **Commercial license** — if AGPL-3.0's copyleft does not fit your use
  case (closed-source commercial product, SaaS without source disclosure),
  a separate commercial license is available from the author,
  Dr. Yizhong Zhang (张逸中).

# UTP Verify Benchmark Suite

This directory contains a reproducible benchmark for the UTP Verify tool,
covering all verification types. Used for the STTT paper and open-source release.

## Structure

```
bench/
├── functions/              Python source functions (annotated)
│   ├── finance.py          Transfer, deposit, withdraw, interest, split
│   ├── arrays.py           Clamp, bounded_sum, safe_divide, abs, max
│   └── state_ops.py        Age, percentage, next_id, bounded_inc, fee
├── specs/                  JSON spec files (50 total)
│   ├── *_check.json        Function Design specs (A)
│   ├── ok_*_check.json     ok-observable Design specs (A2, v0.7.0)
│   ├── sm_*.json           State Machine specs (B)
│   ├── conc_*.json         Concurrent System specs (C)
│   ├── proto_*.json        Protocol specs (D)
│   ├── complete_*.json     Completeness specs (E)
│   └── prob_*.json         Probabilistic specs (F)
└── run_all.ps1             One-command benchmark runner
```

## Running the benchmark

```powershell
# From the repository root:
.\bench\run_all.ps1
```

Expected output: `47 通过  0 失败  3 不支持  0 跳过  (50 total)`

The three probabilistic specs (`prob_nonneg`, `prob_bounded`, `prob_monotone`) are UNSUPPORTED (exit 3) — probabilistic reasoning is not yet implemented.

Alternatively, use the built-in batch command:

```powershell
$env:UTP_Z3 = "tools\z3-5.5.0-x64-win\bin\z3.exe"
utp-verify\target\release\utp-verify.exe batch --dir bench\specs --no-cache
```

## Coverage

| Category | Count | Command | Description |
|---|---|---|---|
| A. Function Design | 15 | `check` | Pre/post conditions, arithmetic properties |
| A2. ok-observable Design | 4 | `check` | H1/H2 healthiness, Total termination (v0.7.0) |
| B. State Machines | 10 | `machine` | Safety, liveness, livelock, invariants |
| C. Concurrent Systems | 6 | `concurrent` | Mutual exclusion, deadlock, joint invariants |
| D. Protocol Compatibility | 4 | `protocol` | Service interface pre/post alignment |
| E. Completeness | 4 | `complete` | Pre/post tightness |
| F. Probabilistic | 3 | `probabilistic` | pGCL probability lower bound |
| G. Extra Design | 4 | `check` | swap, min, round_up, bounded_product (v0.7.0) |
| **Total** | **50** | | |

## Prerequisites

- `utp-verify` built: `cargo build --release --bin utp-verify` in `utp-verify/`
- Z3 at `tools/z3-5.5.0-x64-win/bin/z3.exe` (or set `UTP_Z3` env var)
- Lean 4 not required for this benchmark (Z3-only path)

## Benchmark description

### A. Function Design (check)
Tests arithmetic correctness properties on pure functions:
- Financial: transfer conservation, deposit monotonicity, withdrawal safety
- Numeric: clamp bounds, bounded sum, safe division, absolute value, max
- Validation: age bounds, percentage range, ID increment, fee calculation

### A2. ok-observable Design (check, v0.7.0)
Tests H1/H2 healthiness conditions and Total termination:
- `ok_transfer_check`: bank transfer with pre-condition guard
- `ok_safe_div_check`: integer division with positive divisor guard
- `ok_clamp_check`: clamp with lo ≤ hi guard
- `ok_abs_check`: absolute value, pre = True

### B. State Machines (machine)
Tests lifecycle correctness:
- Order: pending → paid → shipped → delivered (or cancelled)
- ATM: idle → pin_entry → dispensing with balance guard
- Door lock: locked/unlocked/alarm with attempt counter
- TCP connection: closed → syn_sent → established → fin_wait
- Traffic light, elevator, vending machine, single mutex
- Counter (zero/positive/overflow), toggle (off/on with count)

### C. Concurrent Systems (concurrent)
Tests joint invariants under interleaving:
- Producer/consumer, readers/writers, semaphore, pipeline, bank transfer, dining philosophers

### D. Protocol Compatibility (protocol)
Tests that producer postcondition implies consumer precondition:
- REST API, payment gateway, auth service, data pipeline

### E. Completeness (complete)
Tests pre/post clause necessity:
- `complete_good`, `complete_over_constrained`, `complete_under_constrained`, `complete_vacuous`

### F. Probabilistic (probabilistic)
Tests probability lower bounds via bounded outcome expansion:
- `prob_nonneg`, `prob_bounded`, `prob_monotone`

### G. Extra Design (check, v0.7.0)
Additional arithmetic correctness properties:
- `swap_check`: swap preserves sum
- `min_of_two_check`: minimum bounds
- `round_up_check`: round-up to multiple
- `bounded_product_check`: product within [0, 10000]

## Coverage

| Category | Count | Command | Description |
|---|---|---|---|
| A. Function Design | 15 | `check` | Pre/post conditions, arithmetic properties |
| B. State Machines | 8 | `machine` | Safety, liveness, livelock, invariants |
| C. Concurrent Systems | 6 | `concurrent` | Mutual exclusion, deadlock, joint invariants |
| D. Protocol Compatibility | 4 | `protocol` | Service interface pre/post alignment |
| E. Completeness | 1 | `complete` | Pre/post tightness |
| F. Probabilistic | 3 | `probabilistic` | pGCL probability lower bound (new) |
| **Total** | **37** | | |

## Prerequisites

- `utp-verify` built: `cargo build --release --bin utp-verify` in `utp-verify/`
- Z3 at `tools/z3-5.5.0-x64-win/bin/z3.exe` (or set `UTP_Z3` env var)
- Lean 4 not required for this benchmark (Z3-only path)

## Benchmark description

### A. Function Design (check)
Tests arithmetic correctness properties on pure functions:
- Financial: transfer conservation, deposit monotonicity, withdrawal safety
- Numeric: clamp bounds, bounded sum, safe division, absolute value, max
- Validation: age bounds, percentage range, ID increment, fee calculation

### B. State Machines (machine)
Tests lifecycle correctness:
- Order: pending → paid → shipped → delivered (or cancelled)
- ATM: idle → pin_entry → dispensing with balance guard
- Door lock: locked/unlocked/alarm with attempt counter
- TCP connection: closed → syn_sent → established → fin_wait
- Traffic light, elevator, vending machine, single mutex

### C. Concurrent Systems (concurrent)
Tests joint invariants under interleaving:
- Producer/consumer: queue size bounded [0, 3]
- Readers/writers: at most 1 writer, no concurrent read+write
- Semaphore (lock-based): mutual exclusion between two processes
- Two-stage pipeline: stages never run simultaneously
- Bank transfer: balances stay non-negative under concurrent threads
- Dining philosophers (2): no simultaneous eating

### D. Protocol Compatibility (protocol)
Tests that producer postcondition implies consumer precondition:
- REST API: request/response status compatibility
- Payment gateway: order/transaction/approval flow
- Auth service: token + validity handoff
- Data pipeline: source_id + record count handoff

### E. Completeness (complete)
Tests pre/post clause necessity:
- `complete_good.json`: square bound — both pre clauses are necessary

### F. Probabilistic (probabilistic) [new]
Tests probability lower bounds via bounded outcome expansion:
- `prob_nonneg`: result ≥ 0 with probability ≥ 0.8 (5 outcomes)
- `prob_bounded`: result in [0, cap] with probability ≥ 0.9 (10 outcomes)
- `prob_monotone`: result ≥ x with probability ≥ 0.7 (10 outcomes)

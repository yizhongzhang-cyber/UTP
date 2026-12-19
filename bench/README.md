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
├── specs/                  JSON spec files (37 total)
│   ├── *_check.json        Function Design specs (A)
│   ├── sm_*.json           State Machine specs (B)
│   ├── conc_*.json         Concurrent System specs (C)
│   ├── proto_*.json        Protocol specs (D)
│   ├── complete_*.json     Completeness specs (E)
│   └── prob_*.json         Probabilistic specs (F)
└── run_all.ps1             One-command benchmark runner
```

## Running the benchmark

```powershell
# From the project root:
Set-Location E:\Project\UTP
.\bench\run_all.ps1
```

Expected output: `37 passed  0 failed  0 skipped`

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

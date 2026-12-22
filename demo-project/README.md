# UTP Verify — Demo Project

A synthetic "vibe-coded" shop for demonstrating the project scanner.

```
shop/
  cart.py       add_item, remove_item, total_price
  discount.py   apply_discount, apply_coupon
  orders.py     create_order, cancel_order
  payments.py   process_payment, refund
```

Two seeded bugs (do not fix before running the scanner):
1. `cart.py::remove_item` — entry is never deleted when qty reaches zero
2. `discount.py::apply_coupon` — coupon can be applied more than once

## Scan commands

```powershell
# Phase 1: scan only (no LLM)
python ..\tools\project_scan.py --project . --no-llm --phase scan

# Full pipeline (needs API key in .anthropic-key)
python ..\tools\project_scan.py --project . --phase all
```

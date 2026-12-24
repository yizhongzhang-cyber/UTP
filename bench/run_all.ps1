# UTP Verify Benchmark Suite
# Run all benchmark specs and report pass/fail results.
# Usage: from the repository root, run .\bench\run_all.ps1

$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$root = Split-Path -Parent $root   # up one from bench/ to project root

$exe = Join-Path $root "utp-verify\target\release\utp-verify.exe"
$z3  = Join-Path $root "tools\z3-5.5.0-x64-win\bin\z3.exe"
$env:UTP_Z3 = $z3

$pass = 0; $fail = 0; $skip = 0

function Run-Spec($cmd, $spec, $expect_pass = $true) {
    $specPath = Join-Path $root "bench\specs\$spec"
    if (-not (Test-Path $specPath)) { $global:skip++; Write-Host "  SKIP  $spec (not found)"; return }
    $result = & $exe $cmd --spec $specPath --no-cache 2>&1
    $ok = ($LASTEXITCODE -eq 0)
    if ($ok -eq $expect_pass) {
        $global:pass++
        Write-Host "  PASS  $spec"
    } else {
        $global:fail++
        $verdict = if ($expect_pass) { "expected pass, got fail" } else { "expected fail, got pass" }
        Write-Host "  FAIL  $spec  ($verdict)"
        $result | Select-Object -First 3 | ForEach-Object { Write-Host "        $_" }
    }
}

Write-Host ""
Write-Host "============================================================"
Write-Host " UTP Verify Benchmark Suite v0.7.0"
Write-Host "============================================================"
Write-Host ""

Write-Host "--- A. Function Design (15) ---"
Run-Spec "check" "transfer_check.json"
Run-Spec "check" "deposit_check.json"
Run-Spec "check" "withdraw_check.json"
Run-Spec "check" "interest_check.json"
Run-Spec "check" "split_check.json"
Run-Spec "check" "clamp_check.json"
Run-Spec "check" "bounded_sum_check.json"
Run-Spec "check" "abs_val_check.json"
Run-Spec "check" "max_of_two_check.json"
Run-Spec "check" "safe_divide_check.json"
Run-Spec "check" "next_id_check.json"
Run-Spec "check" "bounded_inc_check.json"
Run-Spec "check" "fee_check.json"
Run-Spec "check" "percentage_check.json"
Run-Spec "check" "valid_age_check.json"

Write-Host ""
Write-Host "--- A2. ok-observable Design (4) [v0.7.0] ---"
Run-Spec "check" "ok_transfer_check.json"
Run-Spec "check" "ok_safe_div_check.json"
Run-Spec "check" "ok_clamp_check.json"
Run-Spec "check" "ok_abs_check.json"

Write-Host ""
Write-Host "--- B. State Machines (10) ---"
Run-Spec "machine" "sm_order.json"
Run-Spec "machine" "sm_mutex.json"
Run-Spec "machine" "sm_atm.json"
Run-Spec "machine" "sm_door_lock.json"
Run-Spec "machine" "sm_vending.json"
Run-Spec "machine" "sm_connection.json"
Run-Spec "machine" "sm_traffic_light.json"
Run-Spec "machine" "sm_elevator.json"
Run-Spec "machine" "sm_counter.json"
Run-Spec "machine" "sm_toggle.json"

Write-Host ""
Write-Host "--- C. Concurrent Systems (6) ---"
Run-Spec "concurrent" "conc_producer_consumer.json"
Run-Spec "concurrent" "conc_readers_writers.json"
Run-Spec "concurrent" "conc_semaphore.json"
Run-Spec "concurrent" "conc_pipeline.json"
Run-Spec "concurrent" "conc_bank_transfer.json"
Run-Spec "concurrent" "conc_dining_philosophers.json"

Write-Host ""
Write-Host "--- D. Protocol Compatibility (4) ---"
Run-Spec "protocol" "proto_rest_api.json"
Run-Spec "protocol" "proto_payment_gateway.json"
Run-Spec "protocol" "proto_auth.json"
Run-Spec "protocol" "proto_data_pipeline.json"

Write-Host ""
Write-Host "--- E. Completeness (4) ---"
Run-Spec "check" "complete_good.json"
Run-Spec "check" "complete_over_constrained.json"
Run-Spec "check" "complete_under_constrained.json"
Run-Spec "check" "complete_vacuous.json"

Write-Host ""
Write-Host "--- F. Probabilistic (3) ---"
# These specs have threshold=1.0 but NO implementation; the verifier correctly
# reports REFUTED (pre alone does not force post_probable). Verifier behaviour
# is correct — the bench expects failure (audit item 5).
Run-Spec "probabilistic" "prob_nonneg.json"   $false
Run-Spec "probabilistic" "prob_bounded.json"  $false
Run-Spec "probabilistic" "prob_monotone.json" $false

Write-Host ""
Write-Host "--- G. Extra Design (4) [v0.7.0] ---"
Run-Spec "check" "swap_check.json"
Run-Spec "check" "min_of_two_check.json"
Run-Spec "check" "round_up_check.json"
Run-Spec "check" "bounded_product_check.json"

Write-Host ""
Write-Host "============================================================"
$total = $pass + $fail + $skip
Write-Host " Results: $pass passed  $fail failed  $skip skipped  ($total total)"
Write-Host "============================================================"
Write-Host ""

if ($fail -gt 0) { exit 1 } else { exit 0 }


Write-Host ""
Write-Host "============================================================"
Write-Host " UTP Verify Benchmark Suite v0.7.0"
Write-Host "============================================================"
Write-Host ""

Write-Host "--- A. Function Design (15) ---"
Run-Spec "check" "transfer_check.json"
Run-Spec "check" "deposit_check.json"
Run-Spec "check" "withdraw_check.json"
Run-Spec "check" "interest_check.json"
Run-Spec "check" "split_check.json"
Run-Spec "check" "clamp_check.json"
Run-Spec "check" "bounded_sum_check.json"
Run-Spec "check" "abs_val_check.json"
Run-Spec "check" "max_of_two_check.json"
Run-Spec "check" "safe_divide_check.json"
Run-Spec "check" "next_id_check.json"
Run-Spec "check" "bounded_inc_check.json"
Run-Spec "check" "fee_check.json"
Run-Spec "check" "percentage_check.json"
Run-Spec "check" "valid_age_check.json"

Write-Host ""
Write-Host "--- A2. ok-observable Design (4) [v0.7.0] ---"
Run-Spec "check" "ok_transfer_check.json"
Run-Spec "check" "ok_safe_div_check.json"
Run-Spec "check" "ok_clamp_check.json"
Run-Spec "check" "ok_abs_check.json"

Write-Host ""
Write-Host "--- B. State Machines (10) ---"
Run-Spec "machine" "sm_order.json"
Run-Spec "machine" "sm_mutex.json"
Run-Spec "machine" "sm_atm.json"
Run-Spec "machine" "sm_door_lock.json"
Run-Spec "machine" "sm_vending.json"
Run-Spec "machine" "sm_connection.json"
Run-Spec "machine" "sm_traffic_light.json"
Run-Spec "machine" "sm_elevator.json"
Run-Spec "machine" "sm_counter.json"
Run-Spec "machine" "sm_toggle.json"

Write-Host ""
Write-Host "--- C. Concurrent Systems (6) ---"
Run-Spec "concurrent" "conc_producer_consumer.json"
Run-Spec "concurrent" "conc_readers_writers.json"
Run-Spec "concurrent" "conc_semaphore.json"
Run-Spec "concurrent" "conc_pipeline.json"
Run-Spec "concurrent" "conc_bank_transfer.json"
Run-Spec "concurrent" "conc_dining_philosophers.json"

Write-Host ""
Write-Host "--- D. Protocol Compatibility (4) ---"
Run-Spec "protocol" "proto_rest_api.json"
Run-Spec "protocol" "proto_payment_gateway.json"
Run-Spec "protocol" "proto_auth.json"
Run-Spec "protocol" "proto_data_pipeline.json"

Write-Host ""
Write-Host "--- E. Completeness (4) ---"
Run-Spec "check" "complete_good.json"
Run-Spec "check" "complete_over_constrained.json"
Run-Spec "check" "complete_under_constrained.json"
Run-Spec "check" "complete_vacuous.json"

Write-Host ""
Write-Host "--- F. Probabilistic (3) ---"
# These specs have threshold=1.0 but NO implementation; the verifier correctly
# reports REFUTED (pre alone does not force post_probable). Verifier behaviour
# is correct — the bench expects failure (audit item 5).
Run-Spec "probabilistic" "prob_nonneg.json"   $false
Run-Spec "probabilistic" "prob_bounded.json"  $false
Run-Spec "probabilistic" "prob_monotone.json" $false

Write-Host ""
Write-Host "--- G. Extra Design (4) [v0.7.0] ---"
Run-Spec "check" "swap_check.json"
Run-Spec "check" "min_of_two_check.json"
Run-Spec "check" "round_up_check.json"
Run-Spec "check" "bounded_product_check.json"

Write-Host ""
Write-Host "============================================================"
$total = $pass + $fail + $skip
Write-Host " Results: $pass passed  $fail failed  $skip skipped  ($total total)"
Write-Host "============================================================"
Write-Host ""

if ($fail -gt 0) { exit 1 } else { exit 0 }


$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$root = Split-Path -Parent $root   # up one from bench/ to project root

$exe = Join-Path $root "utp-verify\target\release\utp-verify.exe"
$z3  = Join-Path $root "tools\z3-5.5.0-x64-win\bin\z3.exe"
$env:UTP_Z3 = $z3

$pass = 0; $fail = 0; $skip = 0

function Run-Spec($cmd, $spec, $expect_pass = $true) {
    $specPath = Join-Path $root "bench\specs\$spec"
    if (-not (Test-Path $specPath)) { $global:skip++; Write-Host "  SKIP  $spec (not found)"; return }
    $result = & $exe $cmd --spec $specPath --no-cache 2>&1
    $ok = ($LASTEXITCODE -eq 0)
    if ($ok -eq $expect_pass) {
        $global:pass++
        Write-Host "  PASS  $spec"
    } else {
        $global:fail++
        $verdict = if ($expect_pass) { "expected pass, got fail" } else { "expected fail, got pass" }
        Write-Host "  FAIL  $spec  ($verdict)"
        $result | Select-Object -First 3 | ForEach-Object { Write-Host "        $_" }
    }
}

Write-Host ""
Write-Host "============================================================"
Write-Host " UTP Verify Benchmark Suite"
Write-Host "============================================================"
Write-Host ""

Write-Host "--- A. Function Design (15) ---"
Run-Spec "check" "transfer_check.json"
Run-Spec "check" "deposit_check.json"
Run-Spec "check" "withdraw_check.json"
Run-Spec "check" "interest_check.json"
Run-Spec "check" "split_check.json"
Run-Spec "check" "clamp_check.json"
Run-Spec "check" "bounded_sum_check.json"
Run-Spec "check" "abs_val_check.json"
Run-Spec "check" "max_of_two_check.json"
Run-Spec "check" "safe_divide_check.json"
Run-Spec "check" "next_id_check.json"
Run-Spec "check" "bounded_inc_check.json"
Run-Spec "check" "fee_check.json"
Run-Spec "check" "percentage_check.json"
Run-Spec "check" "valid_age_check.json"

Write-Host ""
Write-Host "--- B. State Machines (8) ---"
Run-Spec "machine" "sm_order.json"
Run-Spec "machine" "sm_mutex.json"
Run-Spec "machine" "sm_atm.json"
Run-Spec "machine" "sm_door_lock.json"
Run-Spec "machine" "sm_vending.json"
Run-Spec "machine" "sm_connection.json"
Run-Spec "machine" "sm_traffic_light.json"
Run-Spec "machine" "sm_elevator.json"

Write-Host ""
Write-Host "--- C. Concurrent Systems (6) ---"
Run-Spec "concurrent" "conc_producer_consumer.json"
Run-Spec "concurrent" "conc_readers_writers.json"
Run-Spec "concurrent" "conc_semaphore.json"
Run-Spec "concurrent" "conc_pipeline.json"
Run-Spec "concurrent" "conc_bank_transfer.json"
Run-Spec "concurrent" "conc_dining_philosophers.json"

Write-Host ""
Write-Host "--- D. Protocol Compatibility (4) ---"
Run-Spec "protocol" "proto_rest_api.json"
Run-Spec "protocol" "proto_payment_gateway.json"
Run-Spec "protocol" "proto_auth.json"
Run-Spec "protocol" "proto_data_pipeline.json"

Write-Host ""
Write-Host "--- E. Completeness (1) ---"
Run-Spec "complete" "complete_good.json"

Write-Host ""
Write-Host "--- F. Probabilistic (3) ---"
# These specs have threshold=1.0 but NO implementation; the verifier correctly
# reports REFUTED (pre alone does not force post_probable). Verifier behaviour
# is correct — the bench expects failure (audit item 5).
Run-Spec "probabilistic" "prob_nonneg.json"   $false
Run-Spec "probabilistic" "prob_bounded.json"  $false
Run-Spec "probabilistic" "prob_monotone.json" $false

Write-Host ""
Write-Host "============================================================"
$total = $pass + $fail + $skip
Write-Host " Results: $pass passed  $fail failed  $skip skipped  ($total total)"
Write-Host "============================================================"
Write-Host ""

if ($fail -gt 0) { exit 1 } else { exit 0 }

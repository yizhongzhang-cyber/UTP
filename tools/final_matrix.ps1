$ErrorActionPreference = "Continue"
$root = Split-Path -Parent $PSScriptRoot
$env:UTP_Z3 = Join-Path $root "tools\z3-5.5.0-x64-win\bin\z3.exe"
Set-Location (Join-Path $root "utp-verify")
$exe = ".\target\release\utp-verify.exe"

$cases = @(
  @{ spec = "examples\transfer_req_spec.json"; cmd = "check";     expect = 0 },
  @{ spec = "examples\float_test.json";        cmd = "check";     expect = 0 },
  @{ spec = "examples\tuple_test.json";        cmd = "check";     expect = 0 },
  @{ spec = "examples\map_test.json";          cmd = "check";     expect = 0 },
  @{ spec = "examples\set_test.json";          cmd = "check";     expect = 0 },
  @{ spec = "examples\subset_test.json";       cmd = "check";     expect = 0 },
  @{ spec = "examples\enum_test.json";         cmd = "check";     expect = 0 },
  @{ spec = "examples\struct_test.json";       cmd = "check";     expect = 0 },
  @{ spec = "examples\char_test.json";         cmd = "check";     expect = 0 },
  @{ spec = "examples\frame_test.json";        cmd = "check";     expect = 0 },
  @{ spec = "examples\nondet_safe.json";       cmd = "check";     expect = 0 },
  @{ spec = "examples\counter_inductive.json"; cmd = "machine";   expect = 0 },
  @{ spec = "examples\order_flow_correct.json";cmd = "machine";   expect = 0 },
  @{ spec = "examples\ltl_always_test.json";   cmd = "machine";   expect = 0 },
  @{ spec = "examples\ltl_eventually_test.json";cmd = "machine";  expect = 0 },
  @{ spec = "examples\ltl_until_test.json";    cmd = "machine";   expect = 0 },
  @{ spec = "examples\livelock_safe.json";     cmd = "machine";   expect = 0 },
  @{ spec = "examples\vending_machine.json";   cmd = "machine";   expect = 0 },
  @{ spec = "examples\train_gate_safe.json";   cmd = "concurrent";expect = 0 },
  @{ spec = "examples\mutex_correct.json";     cmd = "concurrent";expect = 0 },
  @{ spec = "examples\producer_consumer.json"; cmd = "concurrent";expect = 0 },
  @{ spec = "examples\protocol_compatible.json";cmd = "protocol"; expect = 0 },
  @{ spec = "examples\api_protocol.json";      cmd = "protocol";  expect = 0 },
  @{ spec = "examples\complete_good.json";     cmd = "complete";  expect = 0 },
  @{ spec = "examples\append_spec.json";       cmd = "check";     expect = 0 },
  @{ spec = "examples\truncate_spec.json";    cmd = "check";     expect = 0 },
  @{ spec = "examples\vacuous_test.json";      cmd = "check";     expect = 1 },
  @{ spec = "examples\frame_violation.json";   cmd = "check";     expect = 1 },
  @{ spec = "examples\subset_fail.json";       cmd = "check";     expect = 1 },
  @{ spec = "examples\nondet_violation.json";  cmd = "check";     expect = 1 },
  @{ spec = "examples\quantifier_fail.json";   cmd = "check";     expect = 1 }
)

$bad = 0
foreach ($c in $cases) {
  $full = Join-Path $root $c.spec
  & $exe $c.cmd --spec $full --no-cache *> $null
  $code = $LASTEXITCODE
  $ok = ($code -eq $c.expect)
  if (-not $ok) { $bad++ }
  $tag = if ($ok) { "OK  " } else { "BAD " }
  Write-Host ("{0} expect={1} got={2}  {3} {4}" -f $tag, $c.expect, $code, $c.cmd, $c.spec)
}

# special-case commands
& $exe refine --spec (Join-Path $root "examples\transfer_req_spec.json") --imp (Join-Path $root "examples\transfer_impl_buggy.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  refine transfer_impl_buggy" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe machine --spec (Join-Path $root "examples\order_flow_buggy.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  machine order_flow_buggy" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe machine --spec (Join-Path $root "examples\ltl_fail_test.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  machine ltl_fail_test" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe machine --spec (Join-Path $root "examples\livelock_buggy.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  machine livelock_buggy" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe concurrent --spec (Join-Path $root "examples\train_gate_unsafe.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  concurrent train_gate_unsafe" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe concurrent --spec (Join-Path $root "examples\mutex_buggy.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  concurrent mutex_buggy" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe protocol --spec (Join-Path $root "examples\protocol_incompatible.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  protocol protocol_incompatible" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe complete --spec (Join-Path $root "examples\complete_weak_post.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  complete complete_weak_post" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

& $exe complete --spec (Join-Path $root "examples\complete_strong_pre.json") --no-cache *> $null
$code = $LASTEXITCODE
if ($code -ne 1) { $bad++ }
Write-Host ("{0} expect=1 got={1}  complete complete_strong_pre" -f ($(if ($code -eq 1) {"OK  "} else {"BAD "}), $code))

Write-Host ("MISMATCHES: {0}" -f $bad)

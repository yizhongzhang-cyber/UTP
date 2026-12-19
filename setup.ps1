# UTP Verify — Windows setup script
# Run once to install dependencies and verify the installation.
# Usage: .\setup.ps1

$ErrorActionPreference = "Stop"
$ProjectRoot = $PSScriptRoot

function Write-Step($msg) { Write-Host "`n>> $msg" -ForegroundColor Cyan }
function Write-Ok($msg)   { Write-Host "   OK  $msg" -ForegroundColor Green }
function Write-Fail($msg) { Write-Host "   FAIL $msg" -ForegroundColor Red; exit 1 }

# ---------------------------------------------------------------------------
# 1. Rust
# ---------------------------------------------------------------------------
Write-Step "Checking Rust"
try {
    $v = (rustc --version 2>&1)
    Write-Ok $v
} catch {
    Write-Step "Installing Rust via rustup"
    $tmp = "$env:TEMP\rustup-init.exe"
    Invoke-WebRequest -Uri "https://win.rustup.rs/x86_64" -OutFile $tmp -UseBasicParsing
    & $tmp -y --default-host x86_64-pc-windows-msvc
    $env:PATH += ";$env:USERPROFILE\.cargo\bin"
    Write-Ok "Rust installed"
}

# ---------------------------------------------------------------------------
# 2. Python
# ---------------------------------------------------------------------------
Write-Step "Checking Python (3.10+)"
$py = $null
foreach ($cmd in @("python", "python3", "py")) {
    try {
        $ver = & $cmd --version 2>&1
        if ($ver -match "3\.(\d+)") {
            if ([int]$Matches[1] -ge 10) { $py = $cmd; break }
        }
    } catch {}
}
if ($null -eq $py) {
    Write-Fail "Python 3.10+ not found. Install from https://python.org and re-run."
}
Write-Ok "$py -> $(& $py --version)"

# Install requests if missing
& $py -m pip install requests -q

# ---------------------------------------------------------------------------
# 3. Z3
# ---------------------------------------------------------------------------
Write-Step "Checking Z3"
$z3Dir  = Join-Path $ProjectRoot "tools\z3-5.5.0-x64-win"
$z3Exe  = Join-Path $z3Dir "bin\z3.exe"

if (-not (Test-Path $z3Exe)) {
    Write-Step "Downloading Z3 5.5.0"
    $toolsDir = Join-Path $ProjectRoot "tools"
    New-Item -ItemType Directory -Force $toolsDir | Out-Null
    $zip = Join-Path $toolsDir "z3.zip"
    $ProgressPreference = "SilentlyContinue"
    Invoke-WebRequest `
        -Uri "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/z3-5.5.0-x64-win.zip" `
        -OutFile $zip -UseBasicParsing
    Expand-Archive -Path $zip -DestinationPath $toolsDir -Force
    Remove-Item $zip
    Write-Ok "Z3 extracted to $z3Dir"
} else {
    Write-Ok "Z3 already present at $z3Exe"
}

# ---------------------------------------------------------------------------
# 4. Build Rust binaries (release)
# ---------------------------------------------------------------------------
Write-Step "Building utp-verify (release)"
$env:PATH += ";$env:USERPROFILE\.cargo\bin"
Push-Location (Join-Path $ProjectRoot "utp-verify")
cargo build --release --bin utp-verify --bin utp-mcp 2>&1 | Tee-Object -Variable buildOut
if ($LASTEXITCODE -ne 0) { Write-Fail "cargo build failed" }
Pop-Location
Write-Ok "Binaries built"

# ---------------------------------------------------------------------------
# 5. Set UTP_Z3 for the current session
# ---------------------------------------------------------------------------
Write-Step "Setting UTP_Z3 environment variable"
$env:UTP_Z3 = $z3Exe
Write-Ok "UTP_Z3 = $z3Exe"

# Persist for user (optional)
[System.Environment]::SetEnvironmentVariable("UTP_Z3", $z3Exe, "User")
Write-Ok "Saved to user environment (new shells will pick it up automatically)"

# ---------------------------------------------------------------------------
# 6. Install Python deps
# ---------------------------------------------------------------------------
Write-Step "Installing Python dependencies"
python -m pip install -r (Join-Path $ProjectRoot "requirements.txt") -q
Write-Ok "requests installed"

# ---------------------------------------------------------------------------
# 7. LLM config
# ---------------------------------------------------------------------------
Write-Step "Checking LLM config"
$configFile    = Join-Path $ProjectRoot ".utp-config.json"
$configExample = Join-Path $ProjectRoot ".utp-config.example.json"
if (-not (Test-Path $configFile)) {
    Copy-Item $configExample $configFile
    Write-Host "   Created .utp-config.json — edit it to set your api_base, api_key and model." -ForegroundColor Yellow
} else {
    Write-Ok ".utp-config.json already exists"
}

# ---------------------------------------------------------------------------
# 8. Smoke test
# ---------------------------------------------------------------------------
Write-Step "Running smoke test (utp-verify demo)"
$verifyExe = Join-Path $ProjectRoot "utp-verify\target\release\utp-verify.exe"
& $verifyExe demo
if ($LASTEXITCODE -ne 0) { Write-Fail "Smoke test failed" }

Write-Host "`n==================================================" -ForegroundColor Green
Write-Host "  Setup complete!" -ForegroundColor Green
Write-Host ""
Write-Host "  Next steps:" -ForegroundColor Cyan
Write-Host "    1. Edit .utp-config.json  (set api_base, api_key, model)" -ForegroundColor Cyan
Write-Host "    2. python run.py --file examples\banking.py ``" -ForegroundColor Cyan
Write-Host "         --func transfer --req 'balances stay non-negative'" -ForegroundColor Cyan
Write-Host "==================================================" -ForegroundColor Green

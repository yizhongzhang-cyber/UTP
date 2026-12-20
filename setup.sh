#!/usr/bin/env bash
# UTP Verify — Linux / macOS setup script
# Usage: bash setup.sh
set -e

GREEN='\033[0;32m'; CYAN='\033[0;36m'; RED='\033[0;31m'; NC='\033[0m'
step()  { echo -e "\n${CYAN}>> $1${NC}"; }
ok()    { echo -e "   ${GREEN}OK${NC}  $1"; }
fail()  { echo -e "   ${RED}FAIL${NC} $1"; exit 1; }

PROJECT_ROOT="$(cd "$(dirname "$0")" && pwd)"

# ── 1. Rust ──────────────────────────────────────────────────────────────────
step "Checking Rust"
if ! command -v cargo &>/dev/null; then
    step "Installing Rust via rustup"
    curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
    source "$HOME/.cargo/env"
fi
ok "$(rustc --version)"

# ── 2. Python ────────────────────────────────────────────────────────────────
step "Checking Python 3.10+"
PY=""
for cmd in python3 python; do
    if $cmd -c "import sys; sys.exit(0 if sys.version_info >= (3,10) else 1)" 2>/dev/null; then
        PY=$cmd; break
    fi
done
[ -z "$PY" ] && fail "Python 3.10+ not found. Install via your package manager."
ok "$($PY --version)"
$PY -m pip install -r "$PROJECT_ROOT/requirements.txt" -q
ok "Python deps installed"

# ── 3. Z3 ────────────────────────────────────────────────────────────────────
step "Checking Z3"
Z3_VERSION="5.5.0"
Z3_DIR="$PROJECT_ROOT/tools/z3-$Z3_VERSION"

if [ ! -f "$Z3_DIR/bin/z3" ]; then
    step "Downloading Z3 $Z3_VERSION"
    mkdir -p "$PROJECT_ROOT/tools"
    OS=$(uname -s | tr '[:upper:]' '[:lower:]')
    ARCH=$(uname -m)
    if [ "$OS" = "linux" ] && [ "$ARCH" = "x86_64" ]; then
        URL="https://github.com/Z3Prover/z3/releases/download/z3-$Z3_VERSION/z3-$Z3_VERSION-x64-glibc-2.43.zip"
        ZNAME="z3-$Z3_VERSION-x64-glibc-2.43"
    elif [ "$OS" = "darwin" ] && [ "$ARCH" = "arm64" ]; then
        URL="https://github.com/Z3Prover/z3/releases/download/z3-$Z3_VERSION/z3-$Z3_VERSION-arm64-osx-13.3.zip"
        ZNAME="z3-$Z3_VERSION-arm64-osx-13.3"
    elif [ "$OS" = "darwin" ]; then
        URL="https://github.com/Z3Prover/z3/releases/download/z3-$Z3_VERSION/z3-$Z3_VERSION-x64-osx-13.3.zip"
        ZNAME="z3-$Z3_VERSION-x64-osx-13.3"
    else
        fail "Unsupported platform: $OS/$ARCH. Download Z3 manually from https://github.com/Z3Prover/z3/releases"
    fi
    curl -sL "$URL" -o "$PROJECT_ROOT/tools/z3.zip"
    unzip -q "$PROJECT_ROOT/tools/z3.zip" -d "$PROJECT_ROOT/tools/"
    mv "$PROJECT_ROOT/tools/$ZNAME" "$Z3_DIR"
    rm "$PROJECT_ROOT/tools/z3.zip"
    chmod +x "$Z3_DIR/bin/z3"
    ok "Z3 extracted to $Z3_DIR"
else
    ok "Z3 already present"
fi

export UTP_Z3="$Z3_DIR/bin/z3"

# ── 4. Build ──────────────────────────────────────────────────────────────────
step "Building utp-verify (release)"
cd "$PROJECT_ROOT/utp-verify"
cargo build --release --bin utp-verify
cd "$PROJECT_ROOT"
ok "Binary: utp-verify/target/release/utp-verify"

# ── 5. Config ──────────────────────────────────────────────────────────────────
step "Checking LLM config"
if [ ! -f "$PROJECT_ROOT/.utp-config.json" ]; then
    cp "$PROJECT_ROOT/.utp-config.example.json" "$PROJECT_ROOT/.utp-config.json"
    echo -e "   ${CYAN}Created .utp-config.json — edit it to set your API key and model.${NC}"
else
    ok ".utp-config.json already exists"
fi

# ── 6. Smoke test ──────────────────────────────────────────────────────────────
step "Running smoke test"
UTP_Z3="$UTP_Z3" "$PROJECT_ROOT/utp-verify/target/release/utp-verify" demo
ok "Smoke test passed"

echo -e "\n${GREEN}=================================================="
echo "  Setup complete!"
echo ""
echo "  Next steps:"
echo "  1. Edit .utp-config.json  — set api_base, api_key, model"
echo "  2. python run.py --file examples/banking.py \\"
echo "       --func transfer --req 'balances stay non-negative'"
echo -e "==================================================${NC}"

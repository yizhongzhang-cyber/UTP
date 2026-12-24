//! D2 — verification result cache.
//!
//! Records the verdict of a completed verification keyed by
//!   sha256(spec content) [+ sha256(imp content)] + command + z3-version + tool-version + encoder-version
//! into a JSON file `.utp-cache.json` stored next to the spec file.
//! On a cache hit the command re-prints the verdict and exits with the same
//! code without launching z3. Bypass with `--no-cache` or UTP_NO_CACHE=1.
//!
//! Security note (E6 / A6+A8):
//!   • When UTP_LENIENT_VARS=1 is set the verifier skips undeclared-variable
//!     checks. Those results must NEVER be reused in strict mode, so this module
//!     refuses to write them to cache.
//!   • ENCODER_VERSION must be bumped manually whenever the SMT encoding logic
//!     changes in a way that could change a verdict without changing CARGO_PKG_VERSION.

use std::path::{Path, PathBuf};

/// B8: Increment whenever the SMT encoding or translation semantics change in a
/// way that can alter verification results for previously cached specs, without
/// necessarily bumping CARGO_PKG_VERSION.  This invalidates stale cache entries.
const ENCODER_VERSION: &str = "2"; // B4: Abs scalar fix; B2/B3: div semantics

// ---------------------------------------------------------------------------
// SHA-256 (pure Rust, no external crate)
// ---------------------------------------------------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bitlen = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bitlen.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7)
                ^ w[i - 15].rotate_right(18)
                ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17)
                ^ w[i - 2].rotate_right(19)
                ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{:08x}", word));
    }
    out
}

// ---------------------------------------------------------------------------
// Cache store
// ---------------------------------------------------------------------------

/// B8: encoder revision, independent of CARGO_PKG_VERSION. Bump this manually
/// whenever the SMT encoding, translator semantics, or predicate compilation
/// changes in a way that could change a verdict — cached verdicts obtained
/// before the bump are then automatically invalidated.
const ENCODER_VERSION: &str = "2";

/// Query the actual Z3 binary version at runtime.
/// Falls back to "z3-unknown" on any error so the cache still works
/// even if Z3 is unavailable (lookups will just always miss).
fn z3_version_string(z3_path: &str) -> String {
    std::process::Command::new(z3_path)
        .arg("--version")
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|| "z3-unknown".into())
}

fn disabled(no_cache_flag: bool) -> bool {
    if no_cache_flag {
        return true;
    }
    std::env::var("UTP_NO_CACHE")
        .map(|v| v == "1")
        .unwrap_or(false)
}

fn cache_file(spec_path: &str) -> PathBuf {
    let p = Path::new(spec_path);
    let dir = p
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    dir.join(".utp-cache.json")
}

fn cache_key(spec_path: &str, imp_path: Option<&str>, command: &str) -> Option<String> {
    // E3: include the actual Z3 binary version and the utp-verify tool version
    // in the cache key so stale entries are automatically invalidated after any
    // Z3 or encoder upgrade.
    let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
    let z3_ver = z3_version_string(&z3);
    let tool_ver = env!("CARGO_PKG_VERSION");
    // B6: include whether lenient-vars mode is active, so a verdict obtained
    // with UTP_LENIENT_VARS=1 is never served back in strict mode.
    let lenient_flag = if std::env::var("UTP_LENIENT_VARS").as_deref() == Ok("1") {
        "lenient"
    } else {
        "strict"
    };

    let spec = std::fs::read_to_string(spec_path).ok()?;
    let mut key = sha256_hex(spec.as_bytes());
    if let Some(imp) = imp_path {
        let imp_content = std::fs::read_to_string(imp).ok()?;
        key.push_str(&sha256_hex(imp_content.as_bytes()));
    }
    key.push_str(command);
    key.push_str(&z3_ver);
    key.push_str(tool_ver);
    key.push_str(lenient_flag);
    // B8: encoder revision, independent of CARGO_PKG_VERSION. Bump this when
    // the SMT encoding or translation semantics change without a version bump,
    // so stale cached verdicts are invalidated.
    key.push_str(ENCODER_VERSION);
    Some(sha256_hex(key.as_bytes()))
}

/// Returns Some(passed) on a cache hit, None on a miss or when disabled.
pub fn lookup(spec_path: &str, imp_path: Option<&str>, command: &str, no_cache: bool) -> Option<bool> {
    if disabled(no_cache) {
        return None;
    }
    let key = cache_key(spec_path, imp_path, command)?;
    let path = cache_file(spec_path);
    let content = std::fs::read_to_string(path).ok()?;
    let root: serde_json::Value = serde_json::from_str(&content).ok()?;
    root.get(&key)?
        .get("passed")?
        .as_bool()
}

/// Records a verdict. Best-effort: IO failures are silently ignored.
pub fn record(spec_path: &str, imp_path: Option<&str>, command: &str, passed: bool, no_cache: bool) {
    if disabled(no_cache) {
        return;
    }
    // B6: never write lenient-vars verdicts to cache — they skip undeclared-
    // variable checks and must never be reused, even by later lenient runs.
    if std::env::var("UTP_LENIENT_VARS").as_deref() == Ok("1") {
        return;
    }
    let Some(key) = cache_key(spec_path, imp_path, command) else {
        return;
    };
    let path = cache_file(spec_path);
    let mut root: serde_json::Value = std::fs::read_to_string(&path)
        .ok()
        .and_then(|c| serde_json::from_str(&c).ok())
        .unwrap_or_else(|| serde_json::json!({}));
    if !root.is_object() {
        root = serde_json::json!({});
    }
    root.as_object_mut().unwrap().insert(
        key,
        serde_json::json!({ "command": command, "passed": passed }),
    );
    if let Ok(text) = serde_json::to_string_pretty(&root) {
        let _ = std::fs::write(&path, text);
    }
}

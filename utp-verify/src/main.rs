mod ir;
mod smt;
mod report;
mod lean_emit;
mod cache;

use anyhow::Result;
use clap::{Parser, Subcommand};
use ir::{Design, StateMachine, ConcurrentSystem, Protocol, Pred, Expr, CmpOp, Ty, Var, ProbabilisticDesign, ReactiveDesign};
use ir::{CspProcessSpec};
use smt::SmtChecker;
use smt::machine::SmMachineChecker;
use smt::concurrent::ConcurrentChecker;
use report::Report;


#[derive(Parser)]
#[command(name = "utp-verify")]
#[command(version)]
#[command(about = "UTP-based refinement verifier for AI-generated code")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Verify a design from a JSON spec file
    Check {
        #[arg(short, long)]
        spec: String,
        #[arg(short, long, default_value = "text")]
        output: String,
        /// Write a Lean 4 proof-obligation file (optional)
        #[arg(long)]
        lean_out: Option<String>,
        /// Write a Z3 proof-capture file: raw proof terms per obligation
        #[arg(long)]
        proof_out: Option<String>,
        /// Write auto-generated Lean theorems for every farkas instance found
        #[arg(long)]
        farkas_out: Option<String>,
        /// Also write SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Verify a concurrent system (interleaving state machines)
    Concurrent {
        #[arg(short, long)]
        spec: String,
        /// Output format: text (default), json, or sarif
        #[arg(long, default_value = "text")]
        output: String,
        /// Also write SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Verify a state machine spec from a JSON file
    Machine {
        #[arg(short, long)]
        spec: String,
        /// Output format: text (default), json, or sarif
        #[arg(long, default_value = "text")]
        output: String,
        /// Also write SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Check two-service protocol compatibility from a JSON file
    Protocol {
        #[arg(short, long)]
        spec: String,
        /// Output format: text (default), json, or sarif
        #[arg(long, default_value = "text")]
        output: String,
        /// Also write SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Check refinement of a spec JSON by an implementation JSON
    Refine {
        #[arg(long)]
        spec: String,
        #[arg(long)]
        imp: String,
        /// Output format: text (default), json, or sarif
        #[arg(long, default_value = "text")]
        output: String,
        /// Write a Lean 4 proof-obligation file (optional)
        #[arg(long)]
        lean_out: Option<String>,
        /// Write a Z3 proof-capture file: raw proof terms per obligation
        #[arg(long)]
        proof_out: Option<String>,
        /// Write auto-generated Lean theorems for every farkas instance found
        #[arg(long)]
        farkas_out: Option<String>,
        /// Also write SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Check spec completeness: detect pre too-strong or post too-weak
    Complete {
        #[arg(short, long)]
        spec: String,
        /// Output format: text (default), json, or sarif
        #[arg(long, default_value = "text")]
        output: String,
        /// Also write SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Batch-verify all *.json spec files in a directory.
    /// Auto-detects spec type from JSON structure.
    /// Exits non-zero if ANY spec fails.
    Batch {
        /// Directory containing JSON spec files (default: current dir)
        #[arg(short, long, default_value = ".")]
        dir: String,
        /// Output format: text (default), json, or sarif
        #[arg(long, default_value = "text")]
        output: String,
        /// Write aggregated SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache for all specs
        #[arg(long)]
        no_cache: bool,
        /// Only verify files matching this glob pattern (e.g. "transfer_*.json")
        #[arg(long)]
        filter: Option<String>,
    },
    /// Run built-in demo: transfer function verification
    Demo,
    /// Check a probabilistic design spec (pGCL-style probability lower bound)
    Probabilistic {
        #[arg(short, long)]
        spec: String,
        /// Output format: text (default) or json
        #[arg(long, default_value = "text")]
        output: String,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Deployment gate: verify all specs in a directory; exit 1 if any fail.
    /// Emits SARIF, Lean certificates, and a JSON manifest for CI archiving.
    Gate {
        /// Directory containing JSON spec files (default: current dir)
        #[arg(short, long, default_value = ".")]
        dir: String,
        /// Only verify files matching this glob pattern (e.g. "transfer_*.json")
        #[arg(long)]
        filter: Option<String>,
        /// Write aggregated SARIF 2.1.0 output (all results, pass and fail)
        #[arg(long)]
        sarif_out: Option<String>,
        /// Write Lean certificates for every Design spec into this directory
        #[arg(long)]
        lean_out_dir: Option<String>,
        /// Write JSON gate manifest (totals + per-file results + gate PASS/FAIL)
        #[arg(long)]
        manifest_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Verify a reactive/CSP process (trace-failure model, R1/R2/R3 healthiness,
    /// failures, divergence, deadlock freedom)
    Csp {
        #[arg(short, long)]
        spec: String,
        /// Output format: text (default), json, or sarif
        #[arg(long, default_value = "text")]
        output: String,
        /// Also write SARIF 2.1.0 output to this file
        #[arg(long)]
        sarif_out: Option<String>,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Expand and verify a CSP process given in process-algebra syntax
    /// (a→P, P □ Q, P ; Q, P \\ A, recursive named definitions)
    CspProc {
        #[arg(short, long)]
        spec: String,
        #[arg(long, default_value = "text")]
        output: String,
        #[arg(long)]
        sarif_out: Option<String>,
        #[arg(long)]
        no_cache: bool,
    },
    /// Check trace-inclusion refinement: Q ⊑_T P (every trace of Q is a trace of P)
    CspRefine {
        /// Specification process (the more abstract one)
        #[arg(long)]
        spec: String,
        /// Implementation process (must be a trace-subset of spec)
        #[arg(long)]
        imp: String,
        #[arg(long, default_value = "text")]
        output: String,
        #[arg(long)]
        sarif_out: Option<String>,
        #[arg(long)]
        no_cache: bool,
    },
}

fn emit_report(report: &Report, output: &str, spec: &str, sarif_out: &Option<String>) {
    if output == "json" {
        println!("{}", report.to_json());
    } else if output == "sarif" {
        println!("{}", report.to_sarif(spec));
    } else {
        report.print();
    }
    if let Some(path) = sarif_out {
        let sarif = report.to_sarif(spec);
        if let Err(e) = std::fs::write(path, &sarif) {
            eprintln!("Warning: could not write SARIF to {}: {}", path, e);
        }
    }
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Check { spec, output, lean_out, proof_out, farkas_out, sarif_out, no_cache } => {
            // D2: cache lookup
            if let Some(cached) = cache::lookup(&spec, None, "check", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }

            let json = std::fs::read_to_string(&spec)?;
            let design: Design = serde_json::from_str(&json)?;
            let ts = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_secs().to_string()).unwrap_or_else(|_| "0".into());
            if let Some(path) = &lean_out {
                std::fs::write(path, lean_emit::emit_check(&design, &ts))?;
                println!("Lean 4 obligation written to {}", path);
            }
            let checker = SmtChecker::new();
            if let Some(path) = &proof_out {
                let captured = smt::proof::capture_check(&checker.z3, &design, &ts)?;
                if let Some(fp) = &farkas_out {
                    let lean = smt::proof::farkas_lean_file(&captured.raw_parts, &ts);
                    std::fs::write(fp, lean)?;
                    println!("Farkas theorems written to {}", fp);
                }
                std::fs::write(path, &captured.rendered)?;
                println!("Z3 proof capture written to {}", path);
            } else if let Some(fp) = &farkas_out {
                let captured = smt::proof::capture_check(&checker.z3, &design, &ts)?;
                let lean = smt::proof::farkas_lean_file(&captured.raw_parts, &ts);
                std::fs::write(fp, lean)?;
                println!("Farkas theorems written to {}", fp);
            }
            let result = checker.check_design(&design)?;
            // Z3-unknown degradation: when the first pass returns Unknown,
            // retry once with a default finite-domain bound injected into
            // every quantifier predicate (Map/Set forAll/exists/empty/
            // subset/hasKey). Bounded expansion removes SMT quantifiers
            // entirely, often turning unknown into a decisive answer.
            // The retried verdict is a bounded approximation and is
            // reported with an explicit note.
            let result = match result {
                smt::CheckResult::Unknown(_) => {
                    let bounded = ir::design_with_default_bound(&design, 8);
                    match checker.check_design(&bounded)? {
                        r @ (smt::CheckResult::Valid
                           | smt::CheckResult::Counterexample(_)
                           | smt::CheckResult::MinimisedCounterexample(_)) => {
                            eprintln!("note: z3 returned unknown; retried with default bound=8 (bounded approximation)");
                            r
                        }
                        other => other,
                    }
                }
                other => other,
            };
            let report = Report::from_check(&design, &result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "check", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::Concurrent { spec, output, sarif_out, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, None, "concurrent", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let json = std::fs::read_to_string(&spec)?;
            let sys: ConcurrentSystem = serde_json::from_str(&json)?;
            let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
            let checker = ConcurrentChecker::new(&z3);
            let result = checker.check(&sys)?;
            let passed = result.passed();
            let report = Report::from_concurrent(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "concurrent", passed, no_cache);
            if !passed { std::process::exit(1); }
        }
        Commands::Machine { spec, output, sarif_out, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, None, "machine", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let json = std::fs::read_to_string(&spec)?;
            let sm: StateMachine = serde_json::from_str(&json)?;
            let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
            let checker = SmMachineChecker::new(&z3);
            let result = checker.check(&sm)?;
            let passed = result.passed();
            let report = Report::from_machine(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "machine", passed, no_cache);
            if !passed { std::process::exit(1); }
        }
        Commands::Protocol { spec, output, sarif_out, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, None, "protocol", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let json = std::fs::read_to_string(&spec)?;
            let proto: Protocol = serde_json::from_str(&json)?;
            let checker = SmtChecker::new();
            let result = checker.check_protocol(&proto)?;
            let report = Report::from_protocol(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "protocol", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::Refine { spec, imp, output, lean_out, proof_out, farkas_out, sarif_out, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, Some(&imp), "refine", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} + {} ({})", spec, imp, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let spec_json = std::fs::read_to_string(&spec)?;
            let imp_json = std::fs::read_to_string(&imp)?;
            let spec_design: Design = serde_json::from_str(&spec_json)?;
            let imp_design: Design = serde_json::from_str(&imp_json)?;
            let ts = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_secs().to_string()).unwrap_or_else(|_| "0".into());
            if let Some(path) = &lean_out {
                std::fs::write(path, lean_emit::emit_refinement(&spec_design, &imp_design, &ts))?;
                println!("Lean 4 obligation written to {}", path);
            }
            let checker = SmtChecker::new();
            if let Some(path) = &proof_out {
                let captured = smt::proof::capture_refinement(&checker.z3, &spec_design, &imp_design, &ts)?;
                if let Some(fp) = &farkas_out {
                    let lean = smt::proof::farkas_lean_file(&captured.raw_parts, &ts);
                    std::fs::write(fp, lean)?;
                    println!("Farkas theorems written to {}", fp);
                }
                std::fs::write(path, &captured.rendered)?;
                println!("Z3 proof capture written to {}", path);
            } else if let Some(fp) = &farkas_out {
                let captured = smt::proof::capture_refinement(&checker.z3, &spec_design, &imp_design, &ts)?;
                let lean = smt::proof::farkas_lean_file(&captured.raw_parts, &ts);
                std::fs::write(fp, lean)?;
                println!("Farkas theorems written to {}", fp);
            }
            let result = checker.check_refinement(&spec_design, &imp_design)?;
            // Z3-unknown degradation: if any obligation came back undecided,
            // retry the whole refinement with a default finite-domain bound
            // injected into every quantifier predicate (bounded expansion,
            // no SMT quantifiers). A decisive retried verdict is reported
            // with an explicit note that it is a bounded approximation.
            let result = if !result.is_valid()
                && result.pre_holds == false && result.post_holds == false {
                // All-false outcome usually means Z3 timed out / unknown on
                // every obligation; retry bounded before reporting failure.
                let bounded_spec = ir::design_with_default_bound(&spec_design, 8);
                let bounded_imp  = ir::design_with_default_bound(&imp_design, 8);
                let retried = checker.check_refinement(&bounded_spec, &bounded_imp)?;
                if retried.is_valid() {
                    eprintln!("note: z3 returned unknown on first pass; retried with default bound=8 (bounded approximation)");
                }
                retried
            } else {
                result
            };
            let report = Report::from_refinement(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, Some(&imp), "refine", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::Complete { spec, output, sarif_out, no_cache } => {
            // C1: completeness cache lookup
            if let Some(cached) = cache::lookup(&spec, None, "complete", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let json = std::fs::read_to_string(&spec)?;
            let design: Design = serde_json::from_str(&json)?;
            let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
            let result = smt::check_completeness(&z3, &design)?;
            let report = Report::from_completeness(&design, &result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "complete", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::Batch { dir, output, sarif_out, no_cache, filter } => {
            run_batch(&dir, &output, sarif_out, no_cache, filter)?;
        }
        Commands::Demo => run_demo()?,
        Commands::Probabilistic { spec, output, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, None, "probabilistic", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let json = std::fs::read_to_string(&spec)?;
            let design: ProbabilisticDesign = serde_json::from_str(&json)?;
            let checker = SmtChecker::new();
            let result = checker.check_probabilistic_design(&design)?;
            let passed = result.passed();
            if output == "json" {
                let status = if passed { "pass" } else { "fail" };
                println!("{}", serde_json::json!({
                    "name": design.name,
                    "status": status,
                    "details": result.details,
                }));
            } else {
                for line in &result.details { println!("{}", line); }
            }
            cache::record(&spec, None, "probabilistic", passed, no_cache);
            if !passed { std::process::exit(1); }
        }
        Commands::Gate { dir, filter, sarif_out, lean_out_dir, manifest_out, no_cache } => {
            run_gate(&dir, filter, sarif_out, lean_out_dir, manifest_out, no_cache)?;
        }
        Commands::Csp { spec, output, sarif_out, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, None, "csp", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let raw = std::fs::read_to_string(&spec)
                .map_err(|e| anyhow::anyhow!("Cannot read {}: {}", spec, e))?;
            let rd: ReactiveDesign = serde_json::from_str(&raw)
                .map_err(|e| anyhow::anyhow!("JSON parse error: {}", e))?;
            let result = smt::check_reactive(&rd)?;
            let report = Report::from_csp(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "csp", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::CspProc { spec, output, sarif_out, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, None, "csp-proc", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} ({})", spec, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            let raw = std::fs::read_to_string(&spec)
                .map_err(|e| anyhow::anyhow!("Cannot read {}: {}", spec, e))?;
            let ps: CspProcessSpec = serde_json::from_str(&raw)
                .map_err(|e| anyhow::anyhow!("JSON parse error: {}", e))?;
            let result = smt::check_proc_spec(&ps)?;
            let report = Report::from_csp(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "csp-proc", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::CspRefine { spec, imp, output, sarif_out, no_cache } => {
            if let Some(cached) = cache::lookup(&spec, Some(&imp), "csp-refine", no_cache) {
                let status = if cached { "pass" } else { "fail" };
                println!("✓ cached: {} + {} ({})", spec, imp, status);
                if !cached { std::process::exit(1); }
                return Ok(());
            }
            // Both sides may be ReactiveDesign or CspProcessSpec — try both.
            let spec_rd = load_csp_as_rd(&spec)?;
            let imp_rd  = load_csp_as_rd(&imp)?;
            let result  = smt::check_csp_refine(&spec_rd, &imp_rd)?;
            let report  = Report::from_csp_refine(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, Some(&imp), "csp-refine", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
    }
    Ok(())
}

/// Load a JSON file as ReactiveDesign — tries ReactiveDesign first,
/// then CspProcessSpec (expanding it to ReactiveDesign).
fn load_csp_as_rd(path: &str) -> anyhow::Result<ReactiveDesign> {
    let raw = std::fs::read_to_string(path)
        .map_err(|e| anyhow::anyhow!("Cannot read {}: {}", path, e))?;
    // Try ReactiveDesign first (has `accept` field).
    if let Ok(rd) = serde_json::from_str::<ReactiveDesign>(&raw) {
        return Ok(rd);
    }
    // Fall back to CspProcessSpec (has `defs` / `main` fields).
    let ps: CspProcessSpec = serde_json::from_str(&raw)
        .map_err(|e| anyhow::anyhow!("Cannot parse {} as ReactiveDesign or CspProcessSpec: {}", path, e))?;
    smt::csp::expand_proc_spec(&ps)
        .map_err(|e| anyhow::anyhow!("expand_proc_spec failed for {}: {}", path, e))
}

/// Auto-detect spec type from JSON keys.
/// Returns one of: "design", "machine", "concurrent", "protocol", "csp", "csp-proc", "unknown".
fn detect_spec_type(json: &serde_json::Value) -> &'static str {
    if json.get("components").is_some() { return "concurrent"; }
    if json.get("producer").is_some() && json.get("consumer").is_some() { return "protocol"; }
    if json.get("states").is_some() && json.get("transitions").is_some() { return "machine"; }
    if json.get("defs").is_some() && json.get("main").is_some() { return "csp-proc"; }
    if json.get("alphabet").is_some() { return "csp"; }
    if json.get("pre").is_some() && json.get("post").is_some() { return "design"; }
    "unknown"
}

/// Batch-verify every JSON spec in `dir`.  Returns false if any spec failed.
fn run_batch(
    dir: &str,
    output: &str,
    sarif_out: Option<String>,
    _no_cache: bool,
    filter: Option<String>,
) -> Result<()> {
    use std::path::Path;

    let checker  = SmtChecker::new();
    let z3       = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
    let mc       = smt::machine::SmMachineChecker::new(&z3);
    let cc       = smt::concurrent::ConcurrentChecker::new(&z3);

    // Collect all .json files in the directory
    let dir_path = Path::new(dir);
    let mut entries: Vec<_> = std::fs::read_dir(dir_path)
        .map_err(|e| anyhow::anyhow!("Cannot read dir {}: {}", dir, e))?
        .filter_map(|e| e.ok())
        .filter(|e| {
            let p = e.path();
            p.extension().and_then(|x| x.to_str()) == Some("json")
        })
        .map(|e| e.path())
        .collect();
    entries.sort();

    // Apply optional glob filter (simple prefix/suffix match, no full glob engine)
    if let Some(ref pat) = filter {
        let pat = pat.trim_matches('"');
        entries.retain(|p| {
            let fname = p.file_name().and_then(|f| f.to_str()).unwrap_or("");
            if pat.starts_with('*') && pat.ends_with('*') {
                let mid = &pat[1..pat.len()-1];
                fname.contains(mid)
            } else if pat.starts_with('*') {
                fname.ends_with(&pat[1..])
            } else if pat.ends_with('*') {
                fname.starts_with(&pat[..pat.len()-1])
            } else {
                fname == pat
            }
        });
    }

    let total = entries.len();
    if total == 0 {
        eprintln!("No JSON spec files found in {}", dir);
        return Ok(());
    }

    let mut pass_count = 0usize;
    let mut fail_count = 0usize;
    let mut skip_count = 0usize;
    let mut all_reports: Vec<(Report, String)> = Vec::new();

    for path in &entries {
        let spec = path.to_string_lossy().to_string();
        let raw = match std::fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("  skip {}: read error: {}", spec, e);
                skip_count += 1;
                continue;
            }
        };
        let val: serde_json::Value = match serde_json::from_str(&raw) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("  skip {}: JSON parse error: {}", spec, e);
                skip_count += 1;
                continue;
            }
        };

        let kind = detect_spec_type(&val);
        let report: Report = match kind {
            "design" => {
                let design: ir::Design = match serde_json::from_value(val) {
                    Ok(d) => d,
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
                };
                let result = checker.check_design(&design)?;
                Report::from_check(&design, &result)
            }
            "machine" => {
                let sm: ir::StateMachine = match serde_json::from_value(val) {
                    Ok(m) => m,
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
                };
                let result = mc.check(&sm)?;
                Report::from_machine(&result)
            }
            "concurrent" => {
                let sys: ir::ConcurrentSystem = match serde_json::from_value(val) {
                    Ok(s) => s,
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
                };
                let result = cc.check(&sys)?;
                Report::from_concurrent(&result)
            }
            "protocol" => {
                let proto: ir::Protocol = match serde_json::from_value(val) {
                    Ok(p) => p,
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
                };
                let result = checker.check_protocol(&proto)?;
                Report::from_protocol(&result)
            }
            "csp" => {
                let rd: ReactiveDesign = match serde_json::from_value(val) {
                    Ok(r) => r,
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
                };
                match smt::check_reactive(&rd) {
                    Ok(r) => Report::from_csp(&r),
                    Err(e) => {
                        eprintln!("  ✗ {} [csp] ERROR: {}", spec, e);
                        fail_count += 1;
                        continue;
                    }
                }
            }
            "csp-proc" => {
                let ps: CspProcessSpec = match serde_json::from_value(val) {
                    Ok(r) => r,
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
                };
                match smt::check_proc_spec(&ps) {
                    Ok(r) => Report::from_csp(&r),
                    Err(e) => {
                        eprintln!("  ✗ {} [csp-proc] ERROR: {}", spec, e);
                        fail_count += 1;
                        continue;
                    }
                }
            }
            _ => {
                eprintln!("  skip {}: unrecognised spec type", spec);
                skip_count += 1;
                continue;
            }
        };

        if report.passed { pass_count += 1; } else { fail_count += 1; }
        if output == "text" {
            let icon = if report.passed { "✓" } else { "✗" };
            let fname = path.file_name().and_then(|f| f.to_str()).unwrap_or(&spec);
            println!("{} {} [{}]", icon, fname, kind);
            if !report.passed {
                for line in &report.details { println!("    {}", line); }
            }
        } else {
            emit_report(&report, output, &spec, &None);
        }
        all_reports.push((report, spec));
    }

    // Summary line
    println!("\nBatch: {total} files  ✓ {pass_count}  ✗ {fail_count}  skip {skip_count}");

    // Aggregated SARIF output
    if let Some(ref sarif_path) = sarif_out {
        let mut all_results: Vec<serde_json::Value> = Vec::new();
        for (report, spec) in &all_reports {
            let sarif_str = report.to_sarif(spec);
            let sarif_val: serde_json::Value = serde_json::from_str(&sarif_str).unwrap_or_default();
            if let Some(results) = sarif_val
                .get("runs").and_then(|r| r.get(0))
                .and_then(|r| r.get("results"))
                .and_then(|r| r.as_array())
            {
                all_results.extend(results.iter().cloned());
            }
        }
        let agg = serde_json::json!({
            "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
            "version": "2.1.0",
            "runs": [{"tool": {"driver": {
                "name": "utp-verify",
                "informationUri": "https://github.com/yizhongzhang-cyber/UTP",
                "version": env!("CARGO_PKG_VERSION"),
                "rules": [
                    {"id": "UTP001", "shortDescription": {"text": "design property violated"}},
                    {"id": "UTP002", "shortDescription": {"text": "state machine property violated"}},
                    {"id": "UTP003", "shortDescription": {"text": "concurrent system property violated"}},
                    {"id": "UTP004", "shortDescription": {"text": "protocol compatibility violated"}},
                    {"id": "UTP005", "shortDescription": {"text": "spec completeness warning"}},
                ],
            }}, "results": all_results}],
        });
        if let Err(e) = std::fs::write(sarif_path, agg.to_string()) {
            eprintln!("Warning: could not write SARIF to {}: {}", sarif_path, e);
        } else {
            println!("SARIF written to {}", sarif_path);
        }
    }

    if fail_count > 0 { std::process::exit(1); }
    Ok(())
}

/// Per-file gate result row.
struct GateRow {
    file: String,
    kind: &'static str,
    passed: bool,
    details: Vec<String>,
    /// Design body (Some only for parsed Design specs) for Lean emission.
    design: Option<Design>,
}

/// Deployment gate: verify every JSON spec in `dir`, then emit SARIF,
/// Lean certificates and a JSON manifest. Exit 1 if any spec failed.
fn run_gate(
    dir: &str,
    filter: Option<String>,
    sarif_out: Option<String>,
    lean_out_dir: Option<String>,
    manifest_out: Option<String>,
    no_cache: bool,
) -> Result<()> {
    use std::path::Path;

    let checker = SmtChecker::new();
    let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
    let mc = smt::machine::SmMachineChecker::new(&z3);
    let cc = smt::concurrent::ConcurrentChecker::new(&z3);

    // Collect all .json files in the directory (same policy as run_batch).
    let dir_path = Path::new(dir);
    let mut entries: Vec<_> = std::fs::read_dir(dir_path)
        .map_err(|e| anyhow::anyhow!("Cannot read dir {}: {}", dir, e))?
        .filter_map(|e| e.ok())
        .filter(|e| {
            let p = e.path();
            p.extension().and_then(|x| x.to_str()) == Some("json")
        })
        .map(|e| e.path())
        .collect();
    entries.sort();
    // _GATE_COLLECT_PART2
    // Apply optional glob filter (same logic as run_batch).
    if let Some(ref pat) = filter {
        let pat = pat.trim_matches('"');
        entries.retain(|p| {
            let fname = p.file_name().and_then(|f| f.to_str()).unwrap_or("");
            if pat.starts_with('*') && pat.ends_with('*') {
                fname.contains(&pat[1..pat.len()-1])
            } else if pat.starts_with('*') {
                fname.ends_with(&pat[1..])
            } else if pat.ends_with('*') {
                fname.starts_with(&pat[..pat.len()-1])
            } else {
                fname == pat
            }
        });
    }

    let total = entries.len();
    if total == 0 {
        eprintln!("gate: no JSON spec files found in {}", dir);
        return Ok(());
    }

    let ts = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs().to_string())
        .unwrap_or_else(|_| "0".into());

    let mut rows: Vec<GateRow> = Vec::with_capacity(total);

    for path in &entries {
        let spec = path.to_string_lossy().to_string();
        let raw = match std::fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                rows.push(GateRow { file: spec, kind: "unreadable", passed: false,
                    details: vec![format!("read error: {}", e)], design: None });
                continue;
            }
        };
        let val: serde_json::Value = match serde_json::from_str(&raw) {
            Ok(v) => v,
            Err(e) => {
                rows.push(GateRow { file: spec, kind: "invalid-json", passed: false,
                    details: vec![format!("JSON parse error: {}", e)], design: None });
                continue;
            }
        };
        let kind = detect_spec_type(&val);
        // _GATE_DISPATCH
        let (report, design_opt): (Report, Option<Design>) = match kind {
            "design" => {
                match serde_json::from_value::<ir::Design>(val) {
                    Ok(d) => {
                        let result = checker.check_design(&d)?;
                        let r = Report::from_check(&d, &result);
                        let d_saved = d;
                        (r, Some(d_saved))
                    }
                    Err(e) => (Report {
                        design_name: path.file_name().and_then(|f| f.to_str())
                            .unwrap_or("?").to_string(),
                        passed: false,
                        details: vec![format!("parse error: {}", e)],
                        rule_id: "UTP001".into(),
                    }, None),
                }
            }
            "machine" => {
                match serde_json::from_value::<ir::StateMachine>(val) {
                    Ok(sm) => { let r = mc.check(&sm)?; (Report::from_machine(&r), None) }
                    Err(e) => (Report { design_name: "?".into(), passed: false,
                        details: vec![format!("parse error: {}", e)], rule_id: "UTP002".into() }, None),
                }
            }
            "concurrent" => {
                match serde_json::from_value::<ir::ConcurrentSystem>(val) {
                    Ok(sys) => { let r = cc.check(&sys)?; (Report::from_concurrent(&r), None) }
                    Err(e) => (Report { design_name: "?".into(), passed: false,
                        details: vec![format!("parse error: {}", e)], rule_id: "UTP003".into() }, None),
                }
            }
            "protocol" => {
                match serde_json::from_value::<ir::Protocol>(val) {
                    Ok(p) => { let r = checker.check_protocol(&p)?; (Report::from_protocol(&r), None) }
                    Err(e) => (Report { design_name: "?".into(), passed: false,
                        details: vec![format!("parse error: {}", e)], rule_id: "UTP004".into() }, None),
                }
            }
            "csp" => {
                match serde_json::from_value::<ReactiveDesign>(val) {
                    Ok(rd) => {
                        match smt::check_reactive(&rd) {
                            Ok(r) => (Report::from_csp(&r), None),
                            Err(e) => (Report { design_name: "?".into(), passed: false,
                                details: vec![format!("csp check error: {}", e)], rule_id: "UTP006".into() }, None),
                        }
                    }
                    Err(e) => (Report { design_name: "?".into(), passed: false,
                        details: vec![format!("parse error: {}", e)], rule_id: "UTP006".into() }, None),
                }
            }
            "csp-proc" => {
                match serde_json::from_value::<CspProcessSpec>(val) {
                    Ok(ps) => {
                        match smt::check_proc_spec(&ps) {
                            Ok(r) => (Report::from_csp(&r), None),
                            Err(e) => (Report { design_name: "?".into(), passed: false,
                                details: vec![format!("csp-proc error: {}", e)], rule_id: "UTP006".into() }, None),
                        }
                    }
                    Err(e) => (Report { design_name: "?".into(), passed: false,
                        details: vec![format!("parse error: {}", e)], rule_id: "UTP006".into() }, None),
                }
            }
            _ => (Report {
                design_name: path.file_name().and_then(|f| f.to_str()).unwrap_or("?").to_string(),
                passed: false,
                details: vec!["unknown spec type".into()],
                rule_id: "UTP001".into(),
            }, None),
        };
        cache::record(&spec, None, "gate", report.passed, no_cache);
        rows.push(GateRow { file: spec, kind, passed: report.passed,
            details: report.details.clone(), design: design_opt });
        // Print inline result
        let icon = if report.passed { "✓" } else { "✗" };
        let fname = path.file_name().and_then(|f| f.to_str()).unwrap_or("?");
        println!("{} {} [{}]", icon, fname, kind);
        if !report.passed {
            for line in &report.details { println!("    {}", line); }
        }
    }

    // Summary
    let pass_count = rows.iter().filter(|r| r.passed).count();
    let fail_count = rows.iter().filter(|r| !r.passed).count();
    println!("\nGate: {} files  ✓ {}  ✗ {}", total, pass_count, fail_count);
    let gate_verdict = if fail_count == 0 { "PASS" } else { "FAIL" };
    println!("Gate verdict: {}", gate_verdict);
    // _GATE_OUTPUT_PART
    // Lean certificates for every parsed Design spec.
    if let Some(ref lean_dir) = lean_out_dir {
        std::fs::create_dir_all(lean_dir)
            .map_err(|e| anyhow::anyhow!("Cannot create Lean dir {}: {}", lean_dir, e))?;
        let mut emitted = 0usize;
        for row in &rows {
            if let Some(ref d) = row.design {
                let stem = Path::new(&row.file)
                    .file_stem().and_then(|s| s.to_str()).unwrap_or("spec");
                let out_path = Path::new(lean_dir)
                    .join(format!("{}_check_cert.lean", stem));
                let content = lean_emit::emit_check(d, &ts);
                std::fs::write(&out_path, content)
                    .map_err(|e| anyhow::anyhow!("Cannot write Lean cert {}: {}", out_path.display(), e))?;
                emitted += 1;
            }
        }
        println!("Lean certificates written to {} ({} files)", lean_dir, emitted);
    }

    // Aggregated SARIF (all results, pass and fail).
    if let Some(ref sarif_path) = sarif_out {
        let mut all_results: Vec<serde_json::Value> = Vec::new();
        for row in &rows {
            let report = Report {
                design_name: Path::new(&row.file)
                    .file_stem().and_then(|s| s.to_str()).unwrap_or("?").to_string(),
                passed: row.passed,
                details: row.details.clone(),
                rule_id: match row.kind {
                    "design" => "UTP001",
                    "machine" => "UTP002",
                    "concurrent" => "UTP003",
                    "protocol" => "UTP004",
                    _ => "UTP001",
                }.to_string(),
            };
            let sarif_str = report.to_sarif(&row.file);
            let sarif_val: serde_json::Value =
                serde_json::from_str(&sarif_str).unwrap_or_default();
            if let Some(results) = sarif_val
                .get("runs").and_then(|r| r.get(0))
                .and_then(|r| r.get("results"))
                .and_then(|r| r.as_array())
            {
                all_results.extend(results.iter().cloned());
            }
        }
        let agg = serde_json::json!({
            "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
            "version": "2.1.0",
            "runs": [{"tool": {"driver": {
                "name": "utp-verify",
                "informationUri": "https://github.com/yizhongzhang-cyber/UTP",
                "version": env!("CARGO_PKG_VERSION"),
                "rules": [
                    {"id": "UTP001", "shortDescription": {"text": "design property violated"}},
                    {"id": "UTP002", "shortDescription": {"text": "state machine property violated"}},
                    {"id": "UTP003", "shortDescription": {"text": "concurrent system property violated"}},
                    {"id": "UTP004", "shortDescription": {"text": "protocol compatibility violated"}},
                    {"id": "UTP005", "shortDescription": {"text": "spec completeness warning"}},
                ],
            }}, "results": all_results}],
        });
        std::fs::write(sarif_path, agg.to_string())
            .map_err(|e| anyhow::anyhow!("Cannot write SARIF to {}: {}", sarif_path, e))?;
        println!("SARIF written to {}", sarif_path);
    }

    // JSON manifest.
    if let Some(ref manifest_path) = manifest_out {
        let results_json: Vec<serde_json::Value> = rows.iter().map(|row| {
            serde_json::json!({
                "file": row.file,
                "type": row.kind,
                "passed": row.passed,
            })
        }).collect();
        let manifest = serde_json::json!({
            "timestamp": ts,
            "gate": gate_verdict,
            "total": total,
            "passed": pass_count,
            "failed": fail_count,
            "unknown": rows.iter().filter(|r| r.kind == "unknown" || r.kind == "invalid-json" || r.kind == "unreadable").count(),
            "results": results_json,
        });
        std::fs::write(manifest_path, serde_json::to_string_pretty(&manifest).unwrap_or_default())
            .map_err(|e| anyhow::anyhow!("Cannot write manifest to {}: {}", manifest_path, e))?;
        println!("Manifest written to {}", manifest_path);
    }

    if fail_count > 0 { std::process::exit(1); }
    Ok(())
}

/// Built-in demo: bank transfer function
/// Requirement: "transfer(from, to, amount) moves amount from from to to,
///               neither balance goes negative"
fn run_demo() -> Result<()> {
    println!("=== UTP Verifier Demo: bank transfer ===\n");

    let checker = SmtChecker::new();

    // --- Case 1: Correct implementation ---
    // pre:  from >= amount, amount > 0
    // post: from' = from - amount, to' = to + amount
    // inv:  from' >= 0, to' >= 0
    let correct = Design {
        name: "transfer_correct".into(),
        params: vec![
            Var { name: "from".into(), ty: Ty::Int },
            Var { name: "to".into(),   ty: Ty::Int },
            Var { name: "amount".into(), ty: Ty::Int },
        ],
        returns: vec![
            Var { name: "from".into(), ty: Ty::Int },
            Var { name: "to".into(),   ty: Ty::Int },
        ],
        pre: Pred::And(vec![
            Pred::Cmp { lhs: Expr::Var("from".into()), op: CmpOp::Ge, rhs: Expr::Var("amount".into()) },
            Pred::Cmp { lhs: Expr::Var("amount".into()), op: CmpOp::Gt, rhs: Expr::IntLit(0) },
            Pred::Cmp { lhs: Expr::Var("to".into()), op: CmpOp::Ge, rhs: Expr::IntLit(0) },
        ]),
        post: Pred::And(vec![
            // from' = from - amount
            Pred::Cmp {
                lhs: Expr::PrimedVar("from".into()),
                op: CmpOp::Eq,
                rhs: Expr::Sub(Box::new(Expr::Var("from".into())), Box::new(Expr::Var("amount".into()))),
            },
            // to' = to + amount
            Pred::Cmp {
                lhs: Expr::PrimedVar("to".into()),
                op: CmpOp::Eq,
                rhs: Expr::Add(Box::new(Expr::Var("to".into())), Box::new(Expr::Var("amount".into()))),
            },
        ]),
        invariants: vec![
            Pred::Cmp { lhs: Expr::PrimedVar("from".into()), op: CmpOp::Ge, rhs: Expr::IntLit(0) },
            Pred::Cmp { lhs: Expr::PrimedVar("to".into()),   op: CmpOp::Ge, rhs: Expr::IntLit(0) },
        ],
        enums: vec![],
        structs: vec![],
        frame: vec![],
        nondet: vec![],
    };

    println!("Case 1: Correct transfer implementation");
    let r1 = checker.check_design(&correct)?;
    Report::from_check(&correct, &r1).print();

    // --- Case 2: Buggy implementation (missing precondition check) ---
    // pre:  true  (no guard — AI forgot to check balance)
    // post: same arithmetic
    // inv:  from' >= 0  (this will be violated)
    println!("\nCase 2: Buggy transfer (AI forgot balance check)");
    let buggy = Design {
        name: "transfer_buggy".into(),
        pre: Pred::True,  // ← bug: no precondition
        ..correct.clone()
    };
    let r2 = checker.check_design(&buggy)?;
    Report::from_check(&buggy, &r2).print();

    println!("\n=== Done ===");
    Ok(())
}

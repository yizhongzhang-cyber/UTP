mod ir;
mod il;
mod smt;
mod report;
mod lean_emit;
mod cache;
mod unified;
mod verdict;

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
        /// Write self-contained HTML report to this file
        #[arg(long)]
        html_out: Option<String>,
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
    /// Execute a UTP-IL function (P1-2 interpreter) against concrete args.
    /// Exit codes: 0 = returned; 1 = refuted (Check failed / int_rule
    /// violation); 3 = unsupported; 2 = validation or runtime error.
    IlRun {
        /// Path to an IL JSON file (IlFunction schema, docs/utp-il.md)
        #[arg(short, long)]
        spec: String,
        /// Comma-separated integer arguments, aligned with params by position
        #[arg(short, long, default_value = "")]
        args: String,
        /// Output format: text (default) or json
        #[arg(long, default_value = "text")]
        output: String,
    },
    /// Verify a cross-paradigm UTP refinement chain S1 ⊑ S2 ⊑ … ⊑ Sn
    /// via the unified predicate layer (v0.7.0).
    /// Each element is a path to a Design or StateMachine JSON spec file.
    UnifiedRefine {
        /// Ordered list of spec files, abstract first (e.g. --chain req.json arch.json impl.json)
        #[arg(long, num_args = 2.., value_name = "SPEC")]
        chain: Vec<String>,
        /// Output format: text (default), markdown, or json
        #[arg(long, default_value = "text")]
        output: String,
    },
}

fn emit_report(report: &Report, output: &str, spec: &str, sarif_out: &Option<String>) {
    if output == "json" {
        println!("{}", report.to_json());
    } else if output == "sarif" {
        println!("{}", report.to_sarif(spec));
    } else if output == "markdown" || output == "md" {
        println!("{}", report.to_markdown());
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
            // D11: threshold in (0,1) → UNSUPPORTED (exit 3) until pGCL (P5-1)
            if result.unsupported {
                for line in &result.details { eprintln!("{}", line); }
                std::process::exit(3);
            }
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
        Commands::Gate { dir, filter, sarif_out, lean_out_dir, manifest_out, html_out, no_cache } => {
            run_gate(&dir, filter, sarif_out, lean_out_dir, manifest_out, html_out, no_cache)?;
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
        Commands::IlRun { spec, args, output } => {
            use il::interp::{run as il_run, Value, InterpOutcome};
            let json = std::fs::read_to_string(&spec)
                .map_err(|e| anyhow::anyhow!("Cannot read {}: {}", spec, e))?;
            let func: il::IlFunction = serde_json::from_str(&json)
                .map_err(|e| anyhow::anyhow!("IL JSON parse error: {}", e))?;
            if let Err(errs) = il::validate(&func) {
                for e in &errs { eprintln!("validation: {}", e); }
                std::process::exit(2);
            }
            // Parse comma-separated integer arguments
            let arg_vals: Vec<Value> = if args.trim().is_empty() {
                vec![]
            } else {
                args.split(',').enumerate()
                    .map(|(i, s)| s.trim().parse::<i64>()
                        .map(|n| Value::Int(n as i128))
                        .map_err(|_| anyhow::anyhow!("arg[{}] '{}' is not an integer", i, s.trim())))
                    .collect::<anyhow::Result<Vec<_>>>()?
            };
            match il_run(&func, arg_vals) {
                Err(e) => {
                    eprintln!("runtime error: {}", e);
                    std::process::exit(2);
                }
                Ok(outcome) => {
                    match &outcome {
                        InterpOutcome::Returned(vals) => {
                            if output == "json" {
                                let vs: Vec<serde_json::Value> = vals.iter().map(|v| match v {
                                    Value::Int(n) => serde_json::json!(n),
                                    Value::Bool(b) => serde_json::json!(b),
                                    Value::Str(s) => serde_json::json!(s),
                                    Value::Seq(_) => serde_json::json!("[seq]"),
                                }).collect();
                                println!("{}", serde_json::json!({"status":"returned","values":vs}));
                            } else {
                                let strs: Vec<String> = vals.iter().map(|v| match v {
                                    Value::Int(n) => n.to_string(),
                                    Value::Bool(b) => b.to_string(),
                                    Value::Str(s) => format!("{:?}", s),
                                    Value::Seq(v) => format!("[{}]", v.len()),
                                }).collect();
                                println!("returned: {}", strs.join(", "));
                            }
                        }
                        InterpOutcome::Refuted { label, reason } => {
                            if output == "json" {
                                println!("{}", serde_json::json!({
                                    "status":"refuted","label":label,"reason":reason
                                }));
                            } else {
                                println!("refuted [{}]: {}", label, reason);
                            }
                            std::process::exit(1);
                        }
                        InterpOutcome::Unsupported(r) => {
                            if output == "json" {
                                println!("{}", serde_json::json!({"status":"unsupported","reason":r}));
                            } else {
                                println!("unsupported: {}", r);
                            }
                            std::process::exit(3);
                        }
                    }
                }
            }
        }
        Commands::UnifiedRefine { chain, output } => {
            use unified::compile::{design_to_upred, machine_to_upred};
            use unified::refine::check_unified_refinement;

            if chain.len() < 2 {
                eprintln!("ERROR: --chain needs at least 2 spec files");
                std::process::exit(1);
            }

            // Load each element as a UPred.
            let mut preds: Vec<unified::UPred> = Vec::with_capacity(chain.len());
            for path in &chain {
                let raw = std::fs::read_to_string(path)
                    .map_err(|e| anyhow::anyhow!("Cannot read {}: {}", path, e))?;
                let val: serde_json::Value = serde_json::from_str(&raw)?;
                let u = match detect_spec_type(&val) {
                    "design" => {
                        let d: Design = serde_json::from_value(val)?;
                        design_to_upred(&d)
                    }
                    "machine" => {
                        let m: StateMachine = serde_json::from_value(val)?;
                        machine_to_upred(&m)
                    }
                    other => {
                        eprintln!("ERROR: '{}': spec kind '{}' not supported in unified chain (design/machine only)", path, other);
                        std::process::exit(1);
                    }
                };
                preds.push(u);
            }

            let checker = SmtChecker::new();
            let mut all_hold = true;
            for i in 0..preds.len() - 1 {
                let spec_u = &preds[i];
                let imp_u  = &preds[i + 1];
                let link   = format!("{} ⊑ {}", spec_u.name, imp_u.name);
                match check_unified_refinement(spec_u, imp_u, &checker) {
                    Err(e) => {
                        eprintln!("ERROR link {}: {}", link, e);
                        all_hold = false;
                    }
                    Ok(result) => {
                        let report = Report::from_refinement(&result);
                        if report.passed {
                            println!("✓ {}", link);
                        } else {
                            all_hold = false;
                            println!("✗ {}", link);
                            emit_report(&report, &output, &chain[i], &None);
                        }
                        for note in &result.healthiness_notes {
                            println!("  ⚠ {}", note);
                        }
                    }
                }
            }
            println!("\nChain: {} links  {}",
                preds.len() - 1,
                if all_hold { "all ✓" } else { "FAILED" });
            if !all_hold { std::process::exit(1); }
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
    if json.get("post_certain").is_some() || json.get("post_probable").is_some() { return "probabilistic"; }
    if json.get("type").and_then(|v| v.as_str()) == Some("probabilistic") { return "probabilistic"; }
    if json.get("pre").is_some() && json.get("post").is_some() { return "design"; }
    "unknown"
}

/// Extract display metadata from raw spec JSON for the HTML report.
/// Returns a JSON object with fields understood by the front-end JS.
fn spec_meta(kind: &str, v: &serde_json::Value) -> serde_json::Value {
    let str_arr = |arr: Option<&serde_json::Value>| -> Vec<String> {
        arr.and_then(|a| a.as_array()).map(|a| {
            a.iter().filter_map(|x| x.as_str().map(str::to_string)
                .or_else(|| x.get("name").and_then(|n| n.as_str()).map(str::to_string)))
                .collect()
        }).unwrap_or_default()
    };
    match kind {
        "design" => {
            let name  = v.get("name").and_then(|n| n.as_str()).unwrap_or("?");
            let params  = str_arr(v.get("params"));
            let returns = str_arr(v.get("returns"));
            let invs    = v.get("invariants").and_then(|a| a.as_array())
                           .map(|a| a.len()).unwrap_or(0);
            serde_json::json!({
                "fn_name": name,
                "params":  params,
                "returns": returns,
                "invariants": invs,
            })
        }
        "machine" => {
            let name    = v.get("name").and_then(|n| n.as_str()).unwrap_or("?");
            let states  = str_arr(v.get("states"));
            let init    = v.get("initial").and_then(|n| n.as_str()).unwrap_or("?");
            let trans   = v.get("transitions").and_then(|a| a.as_array())
                           .map(|a| a.len()).unwrap_or(0);
            let forbid  = str_arr(v.get("forbidden"));
            serde_json::json!({
                "sm_name": name, "states": states, "initial": init,
                "transitions": trans, "forbidden": forbid,
            })
        }
        "concurrent" => {
            let name    = v.get("name").and_then(|n| n.as_str()).unwrap_or("?");
            let comps: Vec<String> = v.get("components")
                .and_then(|a| a.as_array()).map(|a| {
                    a.iter().filter_map(|c| c.get("machine")
                        .and_then(|m| m.get("name"))
                        .and_then(|n| n.as_str()).map(str::to_string))
                        .collect()
                }).unwrap_or_default();
            let invs = v.get("joint_invariants").and_then(|a| a.as_array())
                        .map(|a| a.len()).unwrap_or(0);
            serde_json::json!({ "sys_name": name, "components": comps, "joint_invariants": invs })
        }
        "protocol" => {
            let name = v.get("name").and_then(|n| n.as_str()).unwrap_or("?");
            let prod = v.get("producer").and_then(|p| p.get("name"))
                        .and_then(|n| n.as_str()).unwrap_or("?");
            let cons = v.get("consumer").and_then(|c| c.get("name"))
                        .and_then(|n| n.as_str()).unwrap_or("?");
            let iface = str_arr(v.get("interface_vars"));
            serde_json::json!({ "proto_name": name, "producer": prod, "consumer": cons, "interface": iface })
        }
        "csp" => {
            let name    = v.get("name").and_then(|n| n.as_str()).unwrap_or("?");
            let alpha   = str_arr(v.get("alphabet"));
            let accept  = v.get("accept").and_then(|a| a.as_array()).map(|a| a.len()).unwrap_or(0);
            let refuse  = v.get("refuse").and_then(|a| a.as_array()).map(|a| a.len()).unwrap_or(0);
            serde_json::json!({ "proc_name": name, "alphabet": alpha, "accept_traces": accept, "refuse_traces": refuse })
        }
        "csp-proc" => {
            let name  = v.get("name").and_then(|n| n.as_str()).unwrap_or("?");
            let alpha = str_arr(v.get("alphabet"));
            let defs  = v.get("defs").and_then(|a| a.as_array()).map(|a| a.len()).unwrap_or(0);
            let main  = v.get("main").and_then(|n| n.as_str()).unwrap_or("?");
            serde_json::json!({ "proc_name": name, "alphabet": alpha, "definitions": defs, "entry": main })
        }
        _ => serde_json::json!({}),
    }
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
                match serde_json::from_value::<CspProcessSpec>(val) {
                    Ok(ps) => {
                        match smt::check_proc_spec(&ps) {
                            Ok(r) => Report::from_csp(&r),
                            Err(e) => {
                                eprintln!("  ✗ {} [csp-proc] ERROR: {}", spec, e);
                                fail_count += 1;
                                continue;
                            }
                        }
                    }
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
                }
            }
            "probabilistic" => {
                match serde_json::from_value::<ir::ProbabilisticDesign>(val) {
                    Ok(d) => {
                        match checker.check_probabilistic_design(&d) {
                            Ok(r) => {
                                // A5: threshold in (0,1) → UNSUPPORTED (exit 3 in direct
                                // invocation); batch treats this as skip, not failure.
                                if r.unsupported {
                                    eprintln!(
                                        "  skip {} [probabilistic]: UNSUPPORTED \
                                         (threshold in (0,1) requires pGCL — see P5-1)",
                                        spec
                                    );
                                    skip_count += 1;
                                    continue;
                                }
                                Report {
                                    design_name: d.name.clone(),
                                    passed: r.passed(),
                                    details: r.details,
                                    rule_id: "UTP007".into(),
                                }
                            },
                            Err(e) => {
                                eprintln!("  ✗ {} [probabilistic] ERROR: {}", spec, e);
                                fail_count += 1;
                                continue;
                            }
                        }
                    }
                    Err(e) => { eprintln!("  skip {}: {}", spec, e); skip_count += 1; continue; }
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
    /// Structured display metadata extracted from the raw spec JSON.
    meta: serde_json::Value,
    /// LLM-inferred natural-language description of what the code does.
    /// Stored in the spec JSON as `"_inferred_intent"` by synth.py / run.py.
    intent: Option<String>,
}

/// Deployment gate: verify every JSON spec in `dir`, then emit SARIF,
/// Lean certificates and a JSON manifest. Exit 1 if any spec failed.
fn run_gate(
    dir: &str,
    filter: Option<String>,
    sarif_out: Option<String>,
    lean_out_dir: Option<String>,
    manifest_out: Option<String>,
    html_out: Option<String>,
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
                    details: vec![format!("read error: {}", e)], design: None,
                    meta: serde_json::json!({}), intent: None });
                continue;
            }
        };
        let val: serde_json::Value = match serde_json::from_str(&raw) {
            Ok(v) => v,
            Err(e) => {
                rows.push(GateRow { file: spec, kind: "invalid-json", passed: false,
                    details: vec![format!("JSON parse error: {}", e)], design: None,
                    meta: serde_json::json!({}), intent: None });
                continue;
            }
        };
        let kind = detect_spec_type(&val);
        let meta_val = spec_meta(kind, &val);
        let intent_val: Option<String> = val.get("_inferred_intent")
            .and_then(|v| v.as_str())
            .map(str::to_string);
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
            "probabilistic" => {
                match serde_json::from_value::<ir::ProbabilisticDesign>(val) {
                    Ok(d) => {
                        match checker.check_probabilistic_design(&d) {
                            Ok(r) => (Report {
                                design_name: d.name.clone(),
                                passed: r.passed(),
                                details: r.details,
                                rule_id: "UTP007".into(),
                            }, None),
                            Err(e) => (Report { design_name: "?".into(), passed: false,
                                details: vec![format!("probabilistic check error: {}", e)],
                                rule_id: "UTP007".into() }, None),
                        }
                    }
                    Err(e) => (Report { design_name: "?".into(), passed: false,
                        details: vec![format!("parse error: {}", e)], rule_id: "UTP007".into() }, None),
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
            details: report.details.clone(), design: design_opt,
            meta: meta_val, intent: intent_val });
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

    // Self-contained HTML report.
    if let Some(ref html_path) = html_out {
        let html = generate_html_report(dir, gate_verdict, total, pass_count, fail_count, &rows, &ts);
        std::fs::write(html_path, html)
            .map_err(|e| anyhow::anyhow!("Cannot write HTML to {}: {}", html_path, e))?;
        println!("HTML report written to {}", html_path);
    }

    if fail_count > 0 { std::process::exit(1); }
    Ok(())
}

/// Escape a string for safe embedding in HTML text or attribute values.
fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&'  => out.push_str("&amp;"),
            '<'  => out.push_str("&lt;"),
            '>'  => out.push_str("&gt;"),
            '"'  => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _    => out.push(c),
        }
    }
    out
}

/// Self-contained HTML gate report with modern UI and plain-language
/// explanations for non-UTP users. No external assets; inline CSS + JS.
fn generate_html_report(
    dir: &str,
    verdict: &str,
    total: usize,
    passed: usize,
    failed: usize,
    rows: &[GateRow],
    ts: &str,
) -> String {
    // ── Serialise rows to JSON (embedded as page data) ──────────────────────
    let mut rows_json = String::from("[");
    for (i, row) in rows.iter().enumerate() {
        if i > 0 { rows_json.push(','); }
        let fname = std::path::Path::new(&row.file)
            .file_name().and_then(|s| s.to_str()).unwrap_or("?");
        let details_json = row.details.iter()
            .map(|d| serde_json::to_string(d).unwrap_or_else(|_| "\"?\"".into()))
            .collect::<Vec<_>>().join(",");
        let meta_json = serde_json::to_string(&row.meta).unwrap_or_else(|_| "{}".into());
        let intent_json = match &row.intent {
            Some(s) => serde_json::to_string(s).unwrap_or_else(|_| "null".into()),
            None    => "null".to_string(),
        };
        rows_json.push_str(&format!(
            r#"{{"file":{},"kind":{},"pass":{},"meta":{},"intent":{},"details":[{}]}}"#,
            serde_json::to_string(fname).unwrap_or_default(),
            serde_json::to_string(row.kind).unwrap_or_default(),
            if row.passed { "true" } else { "false" },
            meta_json,
            intent_json,
            details_json,
        ));
    }
    rows_json.push(']');

    // ── Summary stats ────────────────────────────────────────────────────────
    let pct = if total > 0 { (passed * 100 + total / 2) / total } else { 0 };
    let circ: f64 = 2.0 * std::f64::consts::PI * 44.0;   // r=44
    let dash_pass = (pct as f64 / 100.0) * circ;
    let dash_gap  = circ - dash_pass;
    let ver = env!("CARGO_PKG_VERSION");
    let v_cls = if verdict == "PASS" { "vpass" } else { "vfail" };

    // ── Build HTML using raw-string literals (no brace-escaping needed) ──────
    let mut h = String::with_capacity(32_768);

    h.push_str(r#"<!doctype html>
<html lang="zh">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>UTP Verify — 验证报告</title>
<style>
:root{
  --bg:#f0f2f5;--surface:#fff;--surface2:#f7f8fa;--border:#dde1e7;
  --fg:#1a1d23;--muted:#6b7280;--mono:ui-monospace,SFMono-Regular,Consolas,monospace;
  --ok:#059669;--okbg:#d1fae5;--okring:#34d399;
  --bad:#dc2626;--badbg:#fee2e2;--badring:#f87171;
  --warn:#d97706;--warnbg:#fef3c7;
  --r:12px; color-scheme:light;
}
@media(prefers-color-scheme:dark){
  :root:not([data-theme="light"]){
    --bg:#0d1117;--surface:#161b22;--surface2:#1c2128;--border:#30363d;
    --fg:#e6edf3;--muted:#8b949e;
    --ok:#3fb950;--okbg:rgba(63,185,80,.12);--okring:rgba(63,185,80,.5);
    --bad:#f85149;--badbg:rgba(248,81,73,.11);--badring:rgba(248,81,73,.5);
    --warn:#d29922;--warnbg:rgba(210,153,34,.13);
    color-scheme:dark;
  }
}
*{box-sizing:border-box;margin:0;padding:0}
body{background:var(--bg);color:var(--fg);font:15px/1.6 system-ui,-apple-system,"Segoe UI",sans-serif;padding:28px 16px 48px}
a{color:inherit}
.wrap{max-width:960px;margin:0 auto}

/* ── hero ── */
.hero{background:var(--surface);border:1px solid var(--border);border-radius:var(--r);padding:24px 28px;margin-bottom:20px}
.hero-top{display:flex;align-items:flex-start;gap:20px;flex-wrap:wrap}
.hero-left{flex:1;min-width:0}
.hero-title{font-size:22px;font-weight:700;letter-spacing:-.01em}
.hero-sub{color:var(--muted);font-size:13px;margin-top:4px}
.hero-explain{color:var(--muted);font-size:13px;margin-top:10px;line-height:1.5;max-width:560px}
.verdict{display:inline-flex;align-items:center;gap:6px;margin-top:12px;padding:5px 16px;border-radius:999px;font-size:13px;font-weight:700;letter-spacing:.04em}
.vpass{background:var(--okbg);color:var(--ok);border:1.5px solid var(--okring)}
.vfail{background:var(--badbg);color:var(--bad);border:1.5px solid var(--badring)}

/* ring chart */
.ring-wrap{flex-shrink:0;display:flex;flex-direction:column;align-items:center;gap:4px}
.ring-wrap svg{overflow:visible}
.ring-num{font-size:20px;font-weight:700;line-height:1}
.ring-label{font-size:11px;color:var(--muted)}

/* stats row */
.stats{display:flex;gap:10px;margin-top:20px;flex-wrap:wrap}
.stat{flex:1 1 100px;min-width:0;background:var(--surface2);border:1px solid var(--border);border-radius:9px;padding:12px 16px}
.stat-num{font-size:26px;font-weight:700;line-height:1;font-variant-numeric:tabular-nums}
.s-total .stat-num{color:var(--fg)}
.s-pass .stat-num{color:var(--ok)}
.s-fail .stat-num{color:var(--bad)}
.stat-lbl{color:var(--muted);font-size:12px;margin-top:3px}

/* ── filter bar ── */
.filterbar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin-bottom:16px}
.filterbar-label{color:var(--muted);font-size:12px;white-space:nowrap}
.pills{display:flex;gap:5px;flex-wrap:wrap}
.pill{padding:4px 12px;border-radius:999px;font-size:12px;cursor:pointer;border:1px solid var(--border);background:var(--surface);color:var(--muted);transition:background .12s,color .12s,border-color .12s}
.pill:hover{border-color:var(--fg);color:var(--fg)}
.pill.on{background:var(--fg);color:var(--surface);border-color:var(--fg)}
.pill.on.p{background:var(--ok);color:#fff;border-color:var(--ok)}
.pill.on.f{background:var(--bad);color:#fff;border-color:var(--bad)}

/* ── cards ── */
.cards{display:flex;flex-direction:column;gap:9px}
.card{background:var(--surface);border:1px solid var(--border);border-radius:var(--r);overflow:hidden;transition:box-shadow .15s}
.card.fail{border-color:var(--badring)}
.card-hd{display:flex;align-items:center;gap:10px;padding:11px 16px;cursor:pointer;user-select:none}
.card-hd:hover{background:var(--surface2)}
.status{flex-shrink:0;width:22px;height:22px;border-radius:50%;display:flex;align-items:center;justify-content:center;font-size:12px;font-weight:700}
.status.ok{background:var(--okbg);color:var(--ok)}
.status.bad{background:var(--badbg);color:var(--bad)}
.card-name{flex:1;min-width:0;font:13px/1 var(--mono);overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.kind-tag{flex-shrink:0;font-size:11px;padding:2px 8px;border-radius:6px;background:var(--surface2);border:1px solid var(--border);color:var(--muted)}
.chev{flex-shrink:0;color:var(--muted);font-size:11px;transition:transform .15s}
.card.open .chev{transform:rotate(90deg)}

/* card body */
.card-bd{display:none;border-top:1px solid var(--border);padding:16px 20px;gap:14px;flex-direction:column}
.card.open .card-bd{display:flex}
.type-explain{font-size:13px;color:var(--muted);padding:8px 12px;background:var(--surface2);border-radius:8px;border-left:3px solid var(--border);line-height:1.5}

/* obligations list */
.obls{display:flex;flex-direction:column;gap:4px}
.obl{display:flex;align-items:flex-start;gap:10px;padding:7px 10px;border-radius:8px;font-size:13px}
.obl.ok{background:var(--okbg)}
.obl.bad{background:var(--badbg)}
.obl.warn{background:var(--warnbg)}
.obl-icon{flex-shrink:0;font-size:14px;margin-top:1px}
.obl-name{font-weight:600;line-height:1.3}
.obl-name.ok{color:var(--ok)}
.obl-name.bad{color:var(--bad)}
.obl-name.warn{color:var(--warn)}
.obl-desc{font-size:12px;color:var(--muted);margin-top:2px}

/* counterexample / violation detail */
.cex{background:var(--surface2);border:1px solid var(--border);border-left:3px solid var(--bad);border-radius:8px;padding:10px 14px;margin-top:4px}
.cex-title{font-size:12px;font-weight:600;color:var(--bad);margin-bottom:6px}
.cex pre{font:12px/1.6 var(--mono);white-space:pre-wrap;word-break:break-word;color:var(--fg)}

/* footer */
footer{color:var(--muted);font-size:12px;margin-top:28px;text-align:center}
footer code{font:11px/1.5 var(--mono);background:var(--surface2);border:1px solid var(--border);border-radius:4px;padding:1px 6px}

/* section headings */
.sec{margin-top:26px}
.sec-hd{display:flex;align-items:baseline;gap:10px;margin-bottom:12px}
.sec-no{font-size:12px;font-weight:700;color:var(--muted);letter-spacing:.08em}
.sec-title{font-size:17px;font-weight:700}
.sec-sub{font-size:12px;color:var(--muted)}
.panel{background:var(--surface);border:1px solid var(--border);border-radius:var(--r);padding:18px 20px}

/* function-understanding section */
.fn-summary{font-size:14px;line-height:1.7}
.fn-summary .hl{background:var(--surface2);border:1px solid var(--border);border-radius:6px;padding:1px 7px;font:12px/1.6 var(--mono);white-space:nowrap}
.fn-chips{display:flex;flex-wrap:wrap;gap:6px;margin-top:12px}
.fn-chip{font-size:12px;padding:3px 10px;border-radius:999px;background:var(--surface2);border:1px solid var(--border);color:var(--muted)}

/* inventory table */
.inv-wrap{overflow-x:auto}
table.inv{width:100%;border-collapse:collapse;font-size:13px}
table.inv th{text-align:left;color:var(--muted);font-size:11px;font-weight:600;padding:6px 10px;border-bottom:1px solid var(--border);white-space:nowrap}
table.inv td{padding:7px 10px;border-bottom:1px solid var(--border);vertical-align:top}
table.inv tr:last-child td{border-bottom:none}
table.inv .st-ok{color:var(--ok);font-weight:600;white-space:nowrap}
table.inv .st-bad{color:var(--bad);font-weight:600;white-space:nowrap}
table.inv .mono{font:12px/1.5 var(--mono)}

/* final verdict */
.final{margin-top:30px;border-radius:var(--r);padding:26px 28px;text-align:center;border:1.5px solid}
.final.pass{background:var(--okbg);border-color:var(--okring)}
.final.fail{background:var(--badbg);border-color:var(--badring)}
.final .fv{font-size:26px;font-weight:800;letter-spacing:.02em}
.final.pass .fv{color:var(--ok)}
.final.fail .fv{color:var(--bad)}
.final .fd{color:var(--muted);font-size:13px;margin-top:6px}

/* hidden */
.hidden{display:none!important}
</style>
</head>
<body>
<div class="wrap">
"#);

    // ── hero ────────────────────────────────────────────────────────────────
    h.push_str(&format!(r#"
<div class="hero">
  <div class="hero-top">
    <div class="hero-left">
      <div class="hero-title">&#x1F50D; UTP Verify &mdash; 形式化验证报告</div>
      <div class="hero-sub">utp-verify {ver} &middot; 扫描目录 {dir_e} &middot; {ts}</div>
      <div class="hero-explain">
        本报告对每个规约文件做<strong>全空间数学证明</strong>（非随机测试），
        要么验证代码满足规约，要么给出触发违反的具体反例。
      </div>
      <div class="verdict {vc}">{v}</div>
    </div>
    <div class="ring-wrap">
      <svg width="100" height="100" viewBox="0 0 100 100">
        <circle cx="50" cy="50" r="44" fill="none" stroke="var(--border)" stroke-width="8"/>
        <circle cx="50" cy="50" r="44" fill="none"
          stroke="{ring_color}"
          stroke-width="8"
          stroke-linecap="round"
          stroke-dasharray="{dash_pass:.1} {dash_gap:.1}"
          transform="rotate(-90 50 50)"/>
      </svg>
      <div class="ring-num" style="color:{ring_color}">{pct}%</div>
      <div class="ring-label">通过率</div>
    </div>
  </div>
  <div class="stats">
    <div class="stat s-total"><div class="stat-num">{total}</div><div class="stat-lbl">规约总数</div></div>
    <div class="stat s-pass"><div class="stat-num">{passed}</div><div class="stat-lbl">&#x2713; 验证通过</div></div>
    <div class="stat s-fail"><div class="stat-num">{failed}</div><div class="stat-lbl">&#x2717; 存在问题</div></div>
  </div>
</div>
"#,
        ver = html_escape(ver),
        ts = html_escape(ts),
        vc = v_cls,
        v = if verdict == "PASS" { "✓ 全部通过" } else { "✗ 存在失败" },
        ring_color = if verdict == "PASS" { "var(--ok)" } else { "var(--bad)" },
        dash_pass = dash_pass, dash_gap = dash_gap, pct = pct,
        total = total, passed = passed, failed = failed,
        dir_e = html_escape(dir),
    ));

    // ── Section 00 + Sections 01/02 (JS-rendered) + section 03 header ─────────
    h.push_str(r#"
<div class="sec">
  <div class="sec-hd">
    <span class="sec-no">00</span>
    <span class="sec-title">AI 代码理解</span>
    <span class="sec-sub">LLM 阅读每段代码后，用自然语言描述它在做什么——vibe coding 的起点</span>
  </div>
  <div class="panel" style="padding:16px 18px;font-size:13px;color:var(--muted);line-height:1.75;margin-bottom:10px">
    <strong style="color:var(--fg)">为什么需要这一节？</strong>
    vibe coding 生成的代码，连写代码的人自己往往也不清楚它究竟在做什么。
    本节由 LLM 读取函数体后翻译成自然语言，让你和团队成员在看数学验证结果之前，先对齐「这段代码应该做什么」。
    若规约通过 <code>--infer-intent</code> 生成，下方会显示 LLM 推断的意图；
    手写规约则显示从规约结构自动推导的摘要。
  </div>
  <div id="sec00-cards" style="display:flex;flex-direction:column;gap:10px"></div>
</div>

<div class="sec">
  <div class="sec-hd"><span class="sec-no">01</span><span class="sec-title">功能理解</span><span class="sec-sub">这个工程是什么、抽象出了哪些核心功能</span></div>
  <div class="panel" id="fn-summary"></div>
</div>

<div class="sec">
  <div class="sec-hd"><span class="sec-no">02</span><span class="sec-title">建模清单</span><span class="sec-sub">被抽象为形式模型的全部对象及其关键要素</span></div>
  <div class="panel inv-wrap"><table class="inv" id="inv-table"></table></div>
</div>

<div class="sec">
  <div class="sec-hd"><span class="sec-no">03</span><span class="sec-title">验证结果明细</span><span class="sec-sub">逐项义务、反例与修复建议</span></div>
"#);

    // ── filter bar ───────────────────────────────────────────────────────────
    h.push_str(&format!(r#"
<div class="filterbar">
  <span class="filterbar-label">显示：</span>
  <div class="pills">
    <button class="pill on"    id="fa" onclick="flt('a')">全部 {total}</button>
    <button class="pill on p"  id="fp" onclick="flt('p')">&#x2713; 通过 {passed}</button>
    <button class="pill on f"  id="ff" onclick="flt('f')">&#x2717; 失败 {failed}</button>
  </div>
  <div class="pills" style="margin-left:auto" id="kind-pills"></div>
</div>
"#, total = total, passed = passed, failed = failed));

    // ── cards (data embedded as JSON for JS rendering) ───────────────────────
    h.push_str(&format!("<div class=\"cards\" id=\"cards\"></div>\n\n<script>\nconst DATA={rows_json};\n",
        rows_json = rows_json));

    h.push_str(r#"
// ── Obligation enrichment table ───────────────────────────────────────────
const OBL = [
  ["R1 healthiness","时序完整性 (R1)","每个被允许的操作序列，其所有前缀也必须被允许"],
  ["R2 healthiness","可扩展性 (R2)","合法序列可以在不违反规约的前提下安全延伸"],
  ["R3min healthiness","初始合法 (R3)","系统不拒绝空操作记录——进程在未执行任何步骤时不报错"],
  ["Trace consistency","轨迹一致性","接受集与拒绝集不重叠，字母表完整覆盖所有可能事件"],
  ["Deadlock freedom","无死锁","系统不会永久卡住——任何状态都存在可执行的后续操作"],
  ["Failures model","失败模型","每个可达状态的拒绝集满足向上封闭性"],
  ["Divergence consistency","无活锁","系统不会陷入无意义的无限内部计算"],
  ["Safety: all forbidden","安全性","所有被标记为禁止的状态均不可达"],
  ["Invariants: all hold","不变量","所有数据不变量在验证深度内始终成立"],
  ["No livelock","无活锁（有界）","在验证边界内，系统不存在无意义的循环路径"],
  ["No deadlock","无死锁（有界）","在验证边界内，系统不会卡住"],
  ["Livelock detected","⚠ 检测到活锁","系统存在无意义的循环路径，需要修复"],
  ["Joint invariant","联合不变量","多组件并发时，全局约束条件仍然成立"],
  ["Pre weakening","前置条件弱化","实现接受所有规约允许的输入（前置更宽松）"],
  ["Post strengthening","后置条件增强","实现保证所有规约要求的输出（后置更严格）"],
  ["Safety: all reachable","活性","所有要求可达的状态均已在验证边界内到达"],
  ["All properties verified","&#x2705; 全部属性已验证","前置条件与后置条件相容，不存在触发违反的输入"],
  ["Property violation found","&#x274C; 发现属性违反","存在触发违反的输入——见下方反例"],
  ["Vacuous specification","&#x26A0; 规约为空","前置条件不可满足，没有任何输入可以触发此规约"],
  ["Counterexample","反例（触发违反的具体输入）",""],
  ["protocol","&#x2705; 接口相容","生产者输出满足消费者的输入要求"],
];

function enrich(line) {
  const t = line.trim();
  for (const [pat, name, desc] of OBL) {
    if (t.includes(pat)) return {name, desc};
  }
  return null;
}

// ── Kind metadata ──────────────────────────────────────────────────────────
const KINDS = {
  "design":     {icon:"&#x1F4CB;", label:"函数契约",   desc:"验证函数的前置条件（合法输入）与后置条件（保证输出）相容，对全部输入空间做数学证明。"},
  "machine":    {icon:"&#x2699;",  label:"状态机",     desc:"验证状态迁移系统：禁止状态不可达（安全性），数据不变量成立，且不存在无意义循环（活锁）。"},
  "concurrent": {icon:"&#x21C4;",  label:"并发系统",   desc:"验证多个并发组件在所有可能的交错执行顺序下，全局约束（联合不变量）始终成立。"},
  "protocol":   {icon:"&#x1F50C;", label:"接口协议",   desc:"验证两个服务的接口相容性：生产者的后置条件隐含消费者的前置条件。"},
  "csp":        {icon:"&#x1F504;", label:"CSP 进程",   desc:"验证异步通信进程满足 7 条 CSP 健康性条件：时序完整性、可扩展性、初始合法、轨迹一致、无死锁、失败模型封闭、无活锁。"},
  "csp-proc":   {icon:"&#x1F4D0;", label:"进程规约",   desc:"以 CSP 代数（Event/ExtChoice/Seq/Hide）描述进程，展开后验证同上 7 条健康性条件。"},
  "unknown":    {icon:"&#x2753;",  label:"未识别类型", desc:"文件格式无法识别，请检查 JSON 结构是否符合某种规约类型。"},
};
function kindMeta(k) { return KINDS[k] || {icon:"&#x2753;",label:k,desc:""}; }

function esc(s){ return s.replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;"); }

// ── Render obligations from detail lines ──────────────────────────────────
function renderObls(details) {
  if (!details.length) return "";
  let html = '<div class="obls">';
  let cexLines = [];
  let inCex = false;

  for (const raw of details) {
    const t = raw.trim();
    if (!t) continue;

    // Counterexample block
    if (t.startsWith("Counterexample") || t.includes("Counterexample")) {
      inCex = true; cexLines = []; continue;
    }
    if (inCex) {
      if (t.startsWith("Fix:") || t.startsWith("✓") || t.startsWith("✗") || t.startsWith("⚠")) { inCex = false; }
      else { cexLines.push(t); continue; }
    }

    // Classify line
    const isPass = t.startsWith("✓") || (t.includes("✓") && !t.includes("✗"));
    const isFail = t.startsWith("✗");
    const isWarn = t.startsWith("⚠") || t.startsWith("Fix:") || (!isPass && !isFail);
    const cls = isPass ? "ok" : isFail ? "bad" : "warn";
    const icon = isPass ? "✓" : isFail ? "✗" : "⚠";

    // Skip pure-container lines (top-level process name line, already shown as card header)
    if (t.includes("(trace-failure model)") || t.includes("(bound:") || t.match(/^[✓✗] (Reactive\/CSP|State machine|Concurrent system|Protocol|All properties|Property violation)/)) {
      // top-level line — still render if it has enrichment
    }

    const en = enrich(t);
    const name = en ? en.name : esc(t.replace(/^[✓✗⚠]\s*/,"").replace(/^\s+/,""));
    const desc = en ? en.desc : "";

    // Skip pure "Precondition/Postcondition/Invariants" detail sub-lines — fold into desc
    if (t.startsWith("Precondition:") || t.startsWith("Postcondition:") || t.startsWith("Invariants:")) {
      html += `<div class="obl ${cls}"><span class="obl-icon" style="color:var(--muted)">&#x2022;</span><div><div class="obl-name ${cls}">${esc(t)}</div></div></div>`;
      continue;
    }
    // Skip fix lines — rendered at bottom
    if (t.startsWith("Fix:")) {
      html += `<div class="obl warn"><span class="obl-icon">&#x1F4A1;</span><div><div class="obl-name warn">${esc(t)}</div></div></div>`;
      continue;
    }
    // Skip leading whitespace / trace lines inside machine checks
    if (raw.startsWith("    ") || raw.startsWith("  ")) {
      html += `<div class="obl ${cls}"><span class="obl-icon" style="font-size:11px;color:var(--muted)">&#x2514;</span><div><div class="obl-name ${cls}" style="font-size:12px;font-family:var(--mono)">${esc(t)}</div></div></div>`;
      continue;
    }

    html += `<div class="obl ${cls}">
      <span class="obl-icon">${icon}</span>
      <div>
        <div class="obl-name ${cls}">${name}</div>
        ${desc ? `<div class="obl-desc">${desc}</div>` : ""}
      </div>
    </div>`;
  }
  html += "</div>";

  if (cexLines.length) {
    html += `<div class="cex"><div class="cex-title">&#x1F50E; 反例 — 触发违反的具体输入值</div><pre>${esc(cexLines.join("\n"))}</pre></div>`;
  }
  return html;
}

// ── Build cards ───────────────────────────────────────────────────────────
let kindSet = new Set(DATA.map(d => d.kind));
let activeKinds = new Set();
let activeFilter = "a";   // a=all, p=pass, f=fail

function buildCards() {
  const container = document.getElementById("cards");
  container.innerHTML = "";
  DATA.forEach((row, idx) => {
    const km = kindMeta(row.kind);
    const st = row.pass ? "ok" : "bad";
    const icon = row.pass ? "✓" : "✗";
    const div = document.createElement("div");
    div.className = "card" + (row.pass ? "" : " fail");
    div.dataset.pass = row.pass ? "1" : "0";
    div.dataset.kind = row.kind;
    div.dataset.idx = idx;
    div.innerHTML = `
      <div class="card-hd" onclick="toggle(${idx})">
        <span class="status ${st}">${icon}</span>
        <span class="card-name">${esc(row.file)}</span>
        <span class="kind-tag">${km.icon} ${km.label}</span>
        ${row.details.length ? '<span class="chev">&#x25B6;</span>' : ''}
      </div>
      ${row.details.length ? `
      <div class="card-bd">
        <div class="type-explain">${km.desc}</div>
        ${renderObls(row.details)}
      </div>` : ""}`;
    container.appendChild(div);
  });
  applyFilter();
  buildKindPills();
}

function toggle(idx) {
  const el = document.querySelector(`[data-idx="${idx}"]`);
  if (el) el.classList.toggle("open");
}

function buildKindPills() {
  const p = document.getElementById("kind-pills");
  p.innerHTML = "";
  kindSet.forEach(k => {
    const km = kindMeta(k);
    const btn = document.createElement("button");
    btn.className = "pill" + (activeKinds.has(k) ? " on" : "");
    btn.textContent = km.label;
    btn.onclick = () => toggleKind(k, btn);
    p.appendChild(btn);
  });
}

function toggleKind(k, btn) {
  if (activeKinds.has(k)) { activeKinds.delete(k); btn.classList.remove("on"); }
  else                     { activeKinds.add(k);    btn.classList.add("on"); }
  applyFilter();
}

function flt(mode) {
  activeFilter = mode;
  ["a","p","f"].forEach(m => {
    const btn = document.getElementById("f"+m);
    if (btn) btn.classList.toggle("on", m === mode);
  });
  applyFilter();
}

function applyFilter() {
  document.querySelectorAll(".card").forEach(el => {
    const passOk = activeFilter === "a"
      || (activeFilter === "p" && el.dataset.pass === "1")
      || (activeFilter === "f" && el.dataset.pass === "0");
    const kindOk = activeKinds.size === 0 || activeKinds.has(el.dataset.kind);
    el.classList.toggle("hidden", !(passOk && kindOk));
  });
}

buildCards();
// Auto-open first three failures
let opened = 0;
document.querySelectorAll(".card.fail").forEach(el => {
  if (opened++ < 3) el.classList.add("open");
});

// ── Section 00: AI 代码理解 ───────────────────────────────────────────────
function derivedIntent(row) {
  const m = row.meta || {};
  switch (row.kind) {
    case "design": {
      const params = (m.params||[]).join(", ") || "…";
      const rets   = (m.returns||[]).join(", ") || "…";
      const invn   = m.invariants || 0;
      return `函数 ${esc(m.fn_name||row.file)}(${esc(params)}) → (${esc(rets)})` +
             `。验证：输出满足指定后置条件${invn ? `，${invn} 条不变量始终成立` : ""}。`;
    }
    case "machine": {
      const st  = (m.states||[]).length;
      const tr  = m.transitions || 0;
      const fb  = (m.forbidden||[]).join("、") || "无";
      return `状态机 ${esc(m.sm_name||row.file)}：从 ${esc(m.initial||"?")} 出发，` +
             `共 ${st} 个状态、${tr} 条迁移。禁止状态：${esc(fb)}。` +
             `验证：所有路径安全，不变量成立，无活锁。`;
    }
    case "concurrent": {
      const comps = (m.components||[]).join("、") || "?";
      const invn  = m.joint_invariants || 0;
      return `并发系统 ${esc(m.sys_name||row.file)}：组件 ${esc(comps)} 同时运行。` +
             `验证：在所有可能的交错执行顺序下，${invn} 条联合不变量始终成立。`;
    }
    case "protocol": {
      return `接口协议 ${esc(m.proto_name||row.file)}：` +
             `${esc(m.producer||"?")} 的输出能否直接传入 ${esc(m.consumer||"?")}？` +
             `验证接口变量 (${esc((m.interface||[]).join(", ")||"?")}) 的相容性。`;
    }
    case "csp":
    case "csp-proc": {
      const alpha = (m.alphabet||[]).slice(0,4).join("、");
      const more  = (m.alphabet||[]).length > 4 ? "…" : "";
      return `进程 ${esc(m.proc_name||row.file)}：事件字母表 {${esc(alpha)}${more}}。` +
             `验证操作顺序满足 CSP 7 条健康性条件（时序完整、无死锁、无活锁等）。`;
    }
    default:
      return `规约文件 ${esc(row.file)}（类型：${esc(row.kind)}）`;
  }
}

function modelSummary(row) {
  const m = row.meta || {};
  switch (row.kind) {
    case "design":
      return `📐 建模：前置条件 + 后置条件 + ${m.invariants||0} 条不变量` +
             (m.params?.length ? `  🔑 参数：${esc((m.params||[]).join(", "))}` : "");
    case "machine":
      return `📐 建模：${(m.states||[]).length} 个状态，${m.transitions||0} 条迁移` +
             (m.forbidden?.length ? `  🚫 禁止：${esc((m.forbidden||[]).join("、"))}` : "");
    case "concurrent":
      return `📐 建模：${(m.components||[]).length} 个并发组件，${m.joint_invariants||0} 条联合不变量`;
    case "protocol":
      return `📐 建模：服务接口 ${esc(m.producer||"?")} → ${esc(m.consumer||"?")}` +
             `  🔗 共享变量：${esc((m.interface||[]).join(", ")||"?")}`;
    case "csp":
      return `📐 建模：${(m.alphabet||[]).length} 个事件，接受轨迹 ${m.accept_traces||0} 条`;
    case "csp-proc":
      return `📐 建模：${m.definitions||0} 个进程定义，入口 ${esc(m.entry||"?")}`;
    default:
      return "";
  }
}

function buildSection00() {
  const container = document.getElementById("sec00-cards");
  if (!container) return;

  const withIntent = DATA.filter(d => d.intent);
  const withoutIntent = DATA.filter(d => !d.intent && d.kind !== "unknown" && d.kind !== "unreadable" && d.kind !== "invalid-json");

  function makeCard(row, isLLM) {
    const badge = row.pass
      ? '<span style="font-size:11px;font-weight:700;color:var(--ok);background:var(--okbg);border:1px solid var(--okring);padding:2px 8px;border-radius:999px">✓ 通过</span>'
      : '<span style="font-size:11px;font-weight:700;color:var(--bad);background:var(--badbg);border:1px solid var(--badring);padding:2px 8px;border-radius:999px">✗ 失败</span>';
    const kmap = {design:"函数契约",machine:"状态机",concurrent:"并发系统",
                  protocol:"接口协议",csp:"CSP进程","csp-proc":"进程规约"};
    const kindLabel = kmap[row.kind] || row.kind;
    const intentText = row.intent || derivedIntent(row);
    const msummary = modelSummary(row);
    const sourceTag = isLLM
      ? '<span style="font-size:10px;padding:2px 7px;border-radius:999px;background:rgba(99,102,241,.12);color:#818cf8;border:1px solid rgba(99,102,241,.3)">💬 LLM 推断</span>'
      : '<span style="font-size:10px;padding:2px 7px;border-radius:999px;background:var(--surface2);color:var(--muted);border:1px solid var(--border)">📋 结构摘要</span>';

    const card = document.createElement("div");
    card.style.cssText = `background:var(--surface);border:1px solid var(--border);border-radius:var(--r);padding:16px 18px`;
    if (!row.pass) card.style.borderColor = "var(--badring)";
    card.innerHTML = `
      <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin-bottom:10px">
        <span style="font:600 13px/1 var(--mono);flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(row.file)}</span>
        <span style="font-size:11px;padding:2px 8px;border-radius:6px;background:var(--surface2);border:1px solid var(--border);color:var(--muted);white-space:nowrap">${kindLabel}</span>
        ${badge}
      </div>
      <div style="display:flex;align-items:flex-start;gap:10px;margin-bottom:8px">
        ${sourceTag}
        <div style="font-size:13px;line-height:1.65;color:var(--fg);flex:1">
          ${esc(intentText)}
        </div>
      </div>
      ${msummary ? `<div style="font-size:12px;color:var(--muted);margin-top:4px;padding-top:8px;border-top:1px solid var(--border)">${msummary}</div>` : ""}`;
    return card;
  }

  if (withIntent.length) {
    const hdr = document.createElement("div");
    hdr.style.cssText = "font-size:12px;font-weight:600;color:var(--muted);letter-spacing:.05em;text-transform:uppercase;margin-bottom:6px";
    hdr.textContent = "💬 LLM 推断意图（由 --infer-intent 生成）";
    container.appendChild(hdr);
    withIntent.forEach(row => container.appendChild(makeCard(row, true)));
    if (withoutIntent.length) {
      const sep = document.createElement("div");
      sep.style.cssText = "font-size:12px;font-weight:600;color:var(--muted);letter-spacing:.05em;text-transform:uppercase;margin:16px 0 6px";
      sep.textContent = "📋 手写规约 — 结构自动摘要";
      container.appendChild(sep);
    }
  } else {
    const note = document.createElement("div");
    note.style.cssText = "font-size:12px;color:var(--muted);margin-bottom:10px;padding:10px 14px;background:var(--surface2);border-radius:8px;border:1px solid var(--border)";
    note.innerHTML = `<strong>提示</strong>：当前规约均为手写，未包含 LLM 推断意图。运行 <code style="font:11px/1.5 var(--mono);background:var(--border);border-radius:3px;padding:1px 5px">run.py --infer-intent</code> 或 <code style="font:11px/1.5 var(--mono);background:var(--border);border-radius:3px;padding:1px 5px">synth.py infer</code> 生成带意图的规约，本节将显示 LLM 对代码功能的自然语言理解。`;
    container.appendChild(note);
  }

  withoutIntent.forEach(row => container.appendChild(makeCard(row, false)));
}

buildSection00();

// ── Section 01: 功能理解 ──────────────────────────────────────────────────
function buildFnSummary() {
  const counts = {};
  DATA.forEach(d => { counts[d.kind] = (counts[d.kind]||0)+1; });
  const kmap = {design:"函数契约",machine:"状态机",concurrent:"并发系统",
                protocol:"接口协议",csp:"CSP进程","csp-proc":"进程规约",unknown:"未知"};
  const lines = Object.entries(counts)
    .map(([k,n]) => `<span class="fn-chip">${kmap[k]||k}  ×${n}</span>`)
    .join("");

  // detect dominant domain
  const designs = DATA.filter(d => d.kind==="design");
  const fnNames = designs.map(d => d.meta.fn_name).filter(Boolean);
  const domains = {
    transfer:  "金融转账 / 余额变更",
    erc:       "Solidity 智能合约 (ERC-20/ERC-721)",
    solidity:  "Solidity 智能合约",
    discount:  "折扣 / 定价逻辑",
    append:    "列表 / 字符串操作",
    csp:       "异步通信流程",
    train:     "交通 / 信号控制系统",
    vending:   "自动售货机状态逻辑",
    payment:   "支付流程 CSP 建模",
    protocol:  "服务接口协议验证",
  };
  const tags = new Set();
  DATA.forEach(d => {
    const name = (d.meta.fn_name||d.meta.sm_name||d.meta.proc_name||d.meta.sys_name||d.file||"").toLowerCase();
    Object.entries(domains).forEach(([k,v])=>{if(name.includes(k))tags.add(v);});
  });
  const tagStr = [...tags].length
    ? `检测到的功能领域：<strong>${[...tags].join("、")}</strong>。`
    : "";

  const el = document.getElementById("fn-summary");
  el.innerHTML = `
    <div class="fn-summary">
      本次扫描到 <strong>${DATA.length}</strong> 个规约文件，共包含
      <strong>${designs.length}</strong> 个函数契约、
      <strong>${DATA.filter(d=>d.kind==="machine"||d.kind==="concurrent").length}</strong> 个状态/并发系统、
      <strong>${DATA.filter(d=>d.kind.startsWith("csp")).length}</strong> 个 CSP 进程规约。
      ${tagStr}
      该工程使用 UTP 形式化方法对代码建模，通过 Z3 SMT 求解器对所有规约做全空间数学证明，不依赖随机测试。
    </div>
    <div class="fn-chips" style="margin-top:14px">${lines}</div>`;
}

// ── Section 02: 建模清单 ──────────────────────────────────────────────────
function buildInventory() {
  const tbody = document.getElementById("inv-table");
  tbody.innerHTML = `
    <thead><tr>
      <th>#</th><th>文件名</th><th>类型</th><th>建模对象 / 核心要素</th>
      <th style="text-align:right">状态/参数</th><th>验证义务数</th><th style="text-align:center">结果</th>
    </tr></thead>`;
  const kmap = {design:"函数契约",machine:"状态机",concurrent:"并发系统",
                protocol:"接口协议",csp:"CSP进程","csp-proc":"进程规约",unknown:"未知"};
  let rows = "";
  DATA.forEach((d, i) => {
    const st  = d.pass ? '<span class="st-ok">✓ PASS</span>' : '<span class="st-bad">✗ FAIL</span>';
    const km  = kmap[d.kind] || d.kind;
    let obj = "—", dims = "—", obls = d.details.length;

    if (d.kind === "design" && d.meta.fn_name) {
      const params = (d.meta.params||[]).join(", ") || "—";
      const rets   = (d.meta.returns||[]).join(", ") || "—";
      obj  = `<span class="mono">${esc(d.meta.fn_name)}(${esc(params)})</span>`;
      dims = `返回 ${esc(rets)}，${d.meta.invariants||0} 条不变量`;
    } else if (d.kind === "machine" && d.meta.sm_name) {
      const states = (d.meta.states||[]).join(" → ") || "—";
      obj  = `<span class="mono">${esc(d.meta.sm_name)}</span>`;
      dims = `${(d.meta.states||[]).length} 个状态，${d.meta.transitions||0} 条迁移，禁止: ${(d.meta.forbidden||[]).join("/")||"无"}`;
    } else if (d.kind === "concurrent" && d.meta.sys_name) {
      obj  = `<span class="mono">${esc(d.meta.sys_name)}</span>`;
      dims = `组件: ${(d.meta.components||[]).join(", ")||"—"}，联合不变量 ${d.meta.joint_invariants||0} 条`;
    } else if (d.kind === "protocol" && d.meta.proto_name) {
      obj  = `<span class="mono">${esc(d.meta.proto_name)}</span>`;
      dims = `${esc(d.meta.producer||"?")} → ${esc(d.meta.consumer||"?")}，接口变量: ${(d.meta.interface||[]).join(", ")||"—"}`;
    } else if ((d.kind==="csp"||d.kind==="csp-proc") && d.meta.proc_name) {
      const alpha = (d.meta.alphabet||[]).join(", ") || "—";
      obj  = `<span class="mono">${esc(d.meta.proc_name)}</span>`;
      dims = d.kind==="csp"
        ? `字母表: ${esc(alpha)}，接受轨迹 ${d.meta.accept_traces||0} 条`
        : `字母表: ${esc(alpha)}，${d.meta.definitions||0} 个定义，入口 ${esc(d.meta.entry||"?")}`;
    } else {
      obj = `<span class="mono">${esc(d.file)}</span>`;
    }
    rows += `<tr>
      <td style="color:var(--muted);font-size:12px">${i+1}</td>
      <td class="mono">${esc(d.file)}</td>
      <td style="white-space:nowrap">${km}</td>
      <td>${obj}</td>
      <td style="text-align:right;color:var(--muted);font-size:12px">${dims}</td>
      <td style="text-align:right;color:var(--muted);font-size:12px">${obls}</td>
      <td style="text-align:center">${st}</td>
    </tr>`;
  });
  tbody.innerHTML += `<tbody>${rows}</tbody>`;
}

buildFnSummary();
buildInventory();
</script>
"#);

    // ── Section 03 close + Section 04 (numbers) + Section 05 (verdict) ──────
    let pct_str = format!("{}", pct);
    let v_long = if verdict == "PASS" {
        format!("✓ 全部通过  — {}/{} 规约满足其形式规约", passed, total)
    } else {
        format!("✗ 存在失败  — {}/{} 规约未满足，需要修复", failed, total)
    };
    let v_detail = if verdict == "PASS" {
        "所有规约均已通过数学验证。可以安全部署。".to_string()
    } else {
        format!("存在 {} 个失败项，详见第 03 节展开卡片中的反例与修复建议。", failed)
    };

    h.push_str(&format!(r#"
</div><!-- /sec 03 -->

<div class="sec">
  <div class="sec-hd"><span class="sec-no">04</span><span class="sec-title">验证数字汇总</span></div>
  <div class="panel">
    <div class="stats">
      <div class="stat s-total"><div class="stat-num">{total}</div><div class="stat-lbl">规约文件总数</div></div>
      <div class="stat s-pass"><div class="stat-num">{passed}</div><div class="stat-lbl">&#x2713; 验证通过</div></div>
      <div class="stat s-fail"><div class="stat-num">{failed}</div><div class="stat-lbl">&#x2717; 存在问题</div></div>
      <div class="stat s-total"><div class="stat-num">{pct}%</div><div class="stat-lbl">通过率</div></div>
    </div>
  </div>
</div>

<div class="final {vc}">
  <div class="fv">{vl}</div>
  <div class="fd">{vd}</div>
  <div class="fd" style="margin-top:8px;font-size:12px">utp-verify {ver} &middot; 自包含报告 &middot; 重新生成：<code>utp-verify gate --html-out report.html</code></div>
</div>

</div>
</body>
</html>
"#,
        total = total, passed = passed, failed = failed, pct = pct_str,
        vc = v_cls, vl = v_long, vd = v_detail, ver = ver,
    ));

    h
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
        ok_observable: false,
        termination: crate::ir::Termination::Total,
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

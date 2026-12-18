mod ir;
mod smt;
mod report;
mod lean_emit;
mod cache;

use anyhow::Result;
use clap::{Parser, Subcommand};
use ir::{Design, StateMachine, ConcurrentSystem, Protocol, Pred, Expr, CmpOp, Ty, Var};
use smt::SmtChecker;
use smt::machine::SmMachineChecker;
use smt::concurrent::ConcurrentChecker;
use report::Report;


#[derive(Parser)]
#[command(name = "utp-verify")]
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
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Verify a state machine spec from a JSON file
    Machine {
        #[arg(short, long)]
        spec: String,
        /// Bypass the verification cache
        #[arg(long)]
        no_cache: bool,
    },
    /// Check two-service protocol compatibility from a JSON file
    Protocol {
        #[arg(short, long)]
        spec: String,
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
    /// Run built-in demo: transfer function verification
    Demo,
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
            let report = Report::from_check(&design, &result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, None, "check", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::Concurrent { spec, no_cache } => {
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
            for line in result.report() { println!("{}", line); }
            cache::record(&spec, None, "concurrent", passed, no_cache);
            if !passed { std::process::exit(1); }
        }
        Commands::Machine { spec, no_cache } => {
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
            for line in result.report() { println!("{}", line); }
            cache::record(&spec, None, "machine", passed, no_cache);
            if !passed { std::process::exit(1); }
        }
        Commands::Protocol { spec, no_cache } => {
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
            report.print();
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
            let report = Report::from_refinement(&result);
            emit_report(&report, &output, &spec, &sarif_out);
            cache::record(&spec, Some(&imp), "refine", report.passed, no_cache);
            if !report.passed { std::process::exit(1); }
        }
        Commands::Demo => run_demo()?,
    }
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

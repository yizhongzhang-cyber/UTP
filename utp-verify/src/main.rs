mod ir;
mod smt;
mod report;
mod lean_emit;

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
    },
    /// Verify a concurrent system (interleaving state machines)
    Concurrent {
        #[arg(short, long)]
        spec: String,
    },
    /// Verify a state machine spec from a JSON file
    Machine {
        #[arg(short, long)]
        spec: String,
    },
    /// Check two-service protocol compatibility from a JSON file
    Protocol {
        #[arg(short, long)]
        spec: String,
    },
    /// Check refinement of a spec JSON by an implementation JSON
    Refine {
        #[arg(long)]
        spec: String,
        #[arg(long)]
        imp: String,
        /// Write a Lean 4 proof-obligation file (optional)
        #[arg(long)]
        lean_out: Option<String>,
        /// Write a Z3 proof-capture file: raw proof terms per obligation
        #[arg(long)]
        proof_out: Option<String>,
    },
    /// Run built-in demo: transfer function verification
    Demo,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Check { spec, output, lean_out, proof_out } => {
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
                std::fs::write(path, captured)?;
                println!("Z3 proof capture written to {}", path);
            }
            let result = checker.check_design(&design)?;
            let report = Report::from_check(&design, &result);
            if output == "json" {
                println!("{}", report.to_json());
            } else {
                report.print();
            }
            if !report.passed { std::process::exit(1); }
        }
        Commands::Concurrent { spec } => {
            let json = std::fs::read_to_string(&spec)?;
            let sys: ConcurrentSystem = serde_json::from_str(&json)?;
            let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
            let checker = ConcurrentChecker::new(&z3);
            let result = checker.check(&sys)?;
            for line in result.report() { println!("{}", line); }
            if !result.passed() { std::process::exit(1); }
        }
        Commands::Machine { spec } => {
            let json = std::fs::read_to_string(&spec)?;
            let sm: StateMachine = serde_json::from_str(&json)?;
            let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
            let checker = SmMachineChecker::new(&z3);
            let result = checker.check(&sm)?;
            for line in result.report() {
                println!("{}", line);
            }
            if !result.passed() { std::process::exit(1); }
        }
        Commands::Protocol { spec } => {
            let json = std::fs::read_to_string(&spec)?;
            let proto: Protocol = serde_json::from_str(&json)?;
            let checker = SmtChecker::new();
            let result = checker.check_protocol(&proto)?;
            let report = Report::from_protocol(&result);
            report.print();
            if !report.passed { std::process::exit(1); }
        }
        Commands::Refine { spec, imp, lean_out, proof_out } => {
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
                std::fs::write(path, captured)?;
                println!("Z3 proof capture written to {}", path);
            }
            let result = checker.check_refinement(&spec_design, &imp_design)?;
            let report = Report::from_refinement(&result);
            report.print();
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

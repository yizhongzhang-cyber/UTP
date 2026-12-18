/// UTP-MCP: MCP server exposing the UTP verifier as tools
/// that Claude Code / Cursor can call directly.

mod ir;
mod smt;
mod report;

use rmcp::{
    ServerHandler,
    model::{ServerCapabilities, ServerInfo},
    schemars, tool,
    ServiceExt,
    transport::stdio,
};
use std::sync::Arc;

use ir::{Design, StateMachine, Protocol, ConcurrentSystem};
use smt::SmtChecker;
use smt::machine::SmMachineChecker;
use smt::concurrent::ConcurrentChecker;
use report::Report;

// ---------------------------------------------------------------------------
// Tool input schemas
// ---------------------------------------------------------------------------

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct CheckInput {
    /// UTP Design spec as a JSON string, or a path to a .json file
    spec: String,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct RefineInput {
    /// Requirement spec Design: JSON string or file path
    spec: String,
    /// Implementation Design to verify: JSON string or file path
    imp: String,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct MachineInput {
    /// UTP StateMachine spec as a JSON string, or a path to a .json file
    spec: String,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct ProtocolInput {
    /// UTP Protocol spec as a JSON string, or a path to a .json file
    spec: String,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct ConcurrentInput {
    /// UTP ConcurrentSystem spec as a JSON string, or a path to a .json file
    spec: String,
}

// ---------------------------------------------------------------------------
// Server
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct UtpServer {
    checker: Arc<SmtChecker>,
    z3: String,
}

impl UtpServer {
    fn new() -> Self {
        let z3 = std::env::var("UTP_Z3").unwrap_or_else(|_| "z3".to_string());
        Self { checker: Arc::new(SmtChecker::new()), z3 }
    }

    fn load_design(raw: &str) -> Result<Design, String> {
        Self::load_json(raw)
    }

    fn load_json<T: serde::de::DeserializeOwned>(raw: &str) -> Result<T, String> {
        if raw.trim_start().starts_with('{') {
            serde_json::from_str(raw).map_err(|e| format!("JSON parse error: {e}"))
        } else {
            let s = std::fs::read_to_string(raw.trim())
                .map_err(|e| format!("Cannot read file '{}': {e}", raw.trim()))?;
            serde_json::from_str(&s).map_err(|e| format!("JSON parse error in file: {e}"))
        }
    }
}

#[tool(tool_box)]
impl UtpServer {
    /// Verify that a UTP Design spec is internally consistent.
    #[tool(description = "Check a UTP Design spec for internal consistency (pre ∧ post satisfiable, invariants hold). Pass a JSON string or path to a spec .json file.")]
    fn check_spec(&self, #[tool(aggr)] input: CheckInput) -> String {
        let design = match Self::load_design(&input.spec) {
            Ok(d) => d,
            Err(e) => return format!("ERROR: {e}"),
        };
        match self.checker.check_design(&design) {
            Ok(result) => Report::from_check(&design, &result).details.join("\n"),
            Err(e) => format!("ERROR: verification failed: {e}"),
        }
    }

    /// Check that an implementation Design refines a requirement spec Design.
    #[tool(description = "Verify that an implementation Design refines a requirement spec using UTP refinement semantics (pre weakening, post strengthening, safety, invariants). Pass specs as JSON strings or file paths.")]
    fn check_refinement(&self, #[tool(aggr)] input: RefineInput) -> String {
        let spec = match Self::load_design(&input.spec) {
            Ok(d) => d,
            Err(e) => return format!("ERROR loading spec: {e}"),
        };
        let imp = match Self::load_design(&input.imp) {
            Ok(d) => d,
            Err(e) => return format!("ERROR loading impl: {e}"),
        };
        match self.checker.check_refinement(&spec, &imp) {
            Ok(result) => Report::from_refinement(&result).details.join("\n"),
            Err(e) => format!("ERROR: refinement check failed: {e}"),
        }
    }

    /// Verify a UTP StateMachine: safety (forbidden states unreachable), liveness (required states reachable), and invariants within the bounded depth.
    #[tool(description = "Verify a UTP StateMachine spec for safety, liveness, and data invariants using bounded reachability. Pass a JSON string or path to a .json file.")]
    fn check_machine(&self, #[tool(aggr)] input: MachineInput) -> String {
        let sm: StateMachine = match Self::load_json(&input.spec) {
            Ok(m) => m,
            Err(e) => return format!("ERROR: {e}"),
        };
        let checker = SmMachineChecker::new(&self.z3);
        match checker.check(&sm) {
            Ok(result) => result.report().join("\n"),
            Err(e) => format!("ERROR: machine check failed: {e}"),
        }
    }

    /// Check two-service protocol compatibility: producer outputs must satisfy consumer preconditions on shared interface variables.
    #[tool(description = "Verify that a producer service's postcondition implies a consumer service's precondition on the shared interface variables (UTP sequential composition feasibility). Pass a JSON string or file path.")]
    fn check_protocol(&self, #[tool(aggr)] input: ProtocolInput) -> String {
        let proto: Protocol = match Self::load_json(&input.spec) {
            Ok(p) => p,
            Err(e) => return format!("ERROR: {e}"),
        };
        match self.checker.check_protocol(&proto) {
            Ok(result) => Report::from_protocol(&result).details.join("\n"),
            Err(e) => format!("ERROR: protocol check failed: {e}"),
        }
    }

    /// Verify a ConcurrentSystem: joint invariants hold under all bounded interleavings, no deadlock.
    #[tool(description = "Verify joint invariants and deadlock-freedom of a ConcurrentSystem (interleaving state machines) up to a bounded depth. Pass a JSON string or file path.")]
    fn check_concurrent(&self, #[tool(aggr)] input: ConcurrentInput) -> String {
        let sys: ConcurrentSystem = match Self::load_json(&input.spec) {
            Ok(s) => s,
            Err(e) => return format!("ERROR: {e}"),
        };
        let checker = ConcurrentChecker::new(&self.z3);
        match checker.check(&sys) {
            Ok(result) => result.report().join("\n"),
            Err(e) => format!("ERROR: concurrent check failed: {e}"),
        }
    }
}

#[tool(tool_box)]
impl ServerHandler for UtpServer {
    fn get_info(&self) -> ServerInfo {
        ServerInfo {
            instructions: Some(
                "UTP formal verifier with five tools:\n\
                 • check_spec     — Design consistency (pre/post/invariants)\n\
                 • check_refinement — Implementation refines requirement spec\n\
                 • check_machine  — StateMachine safety/liveness/invariants\n\
                 • check_protocol — Two-service interface compatibility\n\
                 • check_concurrent — Concurrent system joint invariants & deadlock"
                    .into(),
            ),
            capabilities: ServerCapabilities::builder().enable_tools().build(),
            ..Default::default()
        }
    }
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    let service = UtpServer::new().serve(stdio()).await?;
    service.waiting().await?;
    Ok(())
}

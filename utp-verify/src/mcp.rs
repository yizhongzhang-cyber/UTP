/// UTP-MCP: MCP server exposing the UTP verifier as tools
/// that Claude Code / Cursor can call directly.

mod ir;
mod smt;
mod report;
mod unified;

use rmcp::{
    ServerHandler,
    model::{ServerCapabilities, ServerInfo},
    schemars, tool,
    ServiceExt,
    transport::stdio,
};
use std::sync::Arc;

use ir::{Design, StateMachine, Protocol, ConcurrentSystem, ReactiveDesign, CspProcessSpec};
use smt::SmtChecker;
use smt::machine::SmMachineChecker;
use smt::concurrent::ConcurrentChecker;
use report::Report;
use std::path::Path;

// ---------------------------------------------------------------------------
// Tool input schemas
// ---------------------------------------------------------------------------

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct CheckInput {
    /// UTP Design spec as a JSON string, or a path to a .json file
    spec: String,
    /// Output format: "text" (default), "markdown" (GFM table for Cursor/VS Code), or "json" (structured: obligations[], counterexample[], next_steps[] — lets the calling AI fix the code and re-verify) (GFM table, readable in Cursor/VS Code)
    format: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct RefineInput {
    /// Requirement spec Design: JSON string or file path
    spec: String,
    /// Implementation Design to verify: JSON string or file path
    imp: String,
    /// Output format: "text" (default), "markdown" (GFM table for Cursor/VS Code), or "json" (structured: obligations[], counterexample[], next_steps[] — lets the calling AI fix the code and re-verify)
    format: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct MachineInput {
    /// UTP StateMachine spec as a JSON string, or a path to a .json file
    spec: String,
    /// Output format: "text" (default), "markdown" (GFM table for Cursor/VS Code), or "json" (structured: obligations[], counterexample[], next_steps[] — lets the calling AI fix the code and re-verify)
    format: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct ProtocolInput {
    /// UTP Protocol spec as a JSON string, or a path to a .json file
    spec: String,
    /// Output format: "text" (default), "markdown" (GFM table for Cursor/VS Code), or "json" (structured: obligations[], counterexample[], next_steps[] — lets the calling AI fix the code and re-verify)
    format: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct ConcurrentInput {
    /// UTP ConcurrentSystem spec as a JSON string, or a path to a .json file
    spec: String,
    /// Output format: "text" (default), "markdown" (GFM table for Cursor/VS Code), or "json" (structured: obligations[], counterexample[], next_steps[] — lets the calling AI fix the code and re-verify)
    format: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct CspInput {
    /// UTP ReactiveDesign or CspProcessSpec as a JSON string, or a path to a .json file
    spec: String,
    /// Output format: "text" (default), "markdown" (GFM table for Cursor/VS Code), or "json" (structured: obligations[], counterexample[], next_steps[] — lets the calling AI fix the code and re-verify)
    format: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct CspRefineInput {
    /// Specification process: JSON string or file path (ReactiveDesign or CspProcessSpec)
    spec: String,
    /// Implementation process: must be a trace-subset of the spec
    imp: String,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct CompleteInput {
    /// UTP Design spec as a JSON string, or a path to a .json file
    spec: String,
    /// Output format: "text" (default), "markdown" (GFM table for Cursor/VS Code), or "json" (structured: obligations[], counterexample[], next_steps[] — lets the calling AI fix the code and re-verify)
    format: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct BatchInput {
    /// Directory path containing .json spec files to verify
    dir: String,
    /// Optional glob-style filter, e.g. "solidity_*" (prefix/suffix * supported)
    filter: Option<String>,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct SpecDiffInput {
    /// Requirement spec: JSON string or file path (the "old" / abstract spec)
    spec: String,
    /// Implementation spec: JSON string or file path (the "new" / concrete spec)
    imp: String,
}

#[derive(Debug, serde::Deserialize, schemars::JsonSchema)]
struct ChainInput {
    /// Ordered refinement chain S1 ⊑ S2 ⊑ ... ⊑ Sn, abstract spec first, concrete impl last.
    /// Each element is a JSON string or a path to a .json spec file.
    /// Designs and StateMachines mix freely — both compile to the unified predicate layer.
    chain: Vec<String>,
    /// Output format for failed links: "text" (default), "markdown", or "json"
    format: Option<String>,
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

    fn detect_spec_type(val: &serde_json::Value) -> &'static str {
        if val.get("components").is_some() { return "concurrent"; }
        if val.get("producer").is_some() && val.get("consumer").is_some() { return "protocol"; }
        if val.get("states").is_some() && val.get("transitions").is_some() { return "machine"; }
        if val.get("defs").is_some() && val.get("main").is_some() { return "csp-proc"; }
        if val.get("alphabet").is_some() { return "csp"; }
        if val.get("post_certain").is_some() || val.get("post_probable").is_some() { return "probabilistic"; }
        if val.get("type").and_then(|v| v.as_str()) == Some("probabilistic") { return "probabilistic"; }
        if val.get("pre").is_some() && val.get("post").is_some() { return "design"; }
        "unknown"
    }

    /// Load one refinement-chain element as a unified predicate. Both
    /// Designs and StateMachines compile to UPred; other spec kinds are
    /// rejected with an explicit error naming the unsupported paradigm.
    fn load_upred(raw: &str) -> Result<unified::UPred, String> {
        let v: serde_json::Value = Self::load_json(raw)?;
        match Self::detect_spec_type(&v) {
            "design" => {
                let d: Design = serde_json::from_value(v)
                    .map_err(|e| format!("parse Design: {e}"))?;
                Ok(unified::compile::design_to_upred(&d))
            }
            "machine" => {
                let m: StateMachine = serde_json::from_value(v)
                    .map_err(|e| format!("parse StateMachine: {e}"))?;
                Ok(unified::compile::machine_to_upred(&m))
            }
            other => Err(format!(
                "unsupported spec kind '{other}' in refinement chain — only design and machine compile to the unified layer"
            )),
        }
    }

    /// Render a Report as plain text (default), GFM Markdown, or structured
    /// agent JSON. When format = "json", the response is machine-parseable:
    /// obligations[], counterexample[], next_steps[] tell the calling AI
    /// exactly what failed and what to do next — it can then fix the code
    /// itself and call back to re-verify.
    fn render(r: &Report, format: Option<&str>) -> String {
        match format {
            Some("markdown") => r.to_markdown(),
            Some("json")     => r.to_agent_json(),
            _                => r.details.join("\n"),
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
            Ok(result) => Self::render(&Report::from_check(&design, &result), input.format.as_deref()),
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
            Ok(result) => Self::render(&Report::from_refinement(&result), input.format.as_deref()),
            Err(e) => format!("ERROR: refinement check failed: {e}"),
        }
    }

    /// Verify a UTP StateMachine: safety (forbidden states unreachable), liveness (required states reachable), and invariants within the bounded depth.
    #[tool(description = "Verify a UTP StateMachine spec for safety, liveness, and data invariants using bounded reachability. Pass a JSON string or path to a .json file. Optional format: \"markdown\".")]
    fn check_machine(&self, #[tool(aggr)] input: MachineInput) -> String {
        let sm: StateMachine = match Self::load_json(&input.spec) {
            Ok(m) => m,
            Err(e) => return format!("ERROR: {e}"),
        };
        let checker = SmMachineChecker::new(&self.z3);
        match checker.check(&sm) {
            Ok(result) => Self::render(&Report::from_machine(&result), input.format.as_deref()),
            Err(e) => format!("ERROR: machine check failed: {e}"),
        }
    }

    /// Check two-service protocol compatibility: producer outputs must satisfy consumer preconditions on shared interface variables.
    #[tool(description = "Verify that a producer service's postcondition implies a consumer service's precondition on the shared interface variables (UTP sequential composition feasibility). Pass a JSON string or file path. Optional format: \"markdown\".")]
    fn check_protocol(&self, #[tool(aggr)] input: ProtocolInput) -> String {
        let proto: Protocol = match Self::load_json(&input.spec) {
            Ok(p) => p,
            Err(e) => return format!("ERROR: {e}"),
        };
        match self.checker.check_protocol(&proto) {
            Ok(result) => Self::render(&Report::from_protocol(&result), input.format.as_deref()),
            Err(e) => format!("ERROR: protocol check failed: {e}"),
        }
    }

    /// Verify a ConcurrentSystem: joint invariants hold under all bounded interleavings, no deadlock.
    #[tool(description = "Verify joint invariants and deadlock-freedom of a ConcurrentSystem (interleaving state machines) up to a bounded depth. Pass a JSON string or file path. Optional format: \"markdown\".")]
    fn check_concurrent(&self, #[tool(aggr)] input: ConcurrentInput) -> String {
        let sys: ConcurrentSystem = match Self::load_json(&input.spec) {
            Ok(s) => s,
            Err(e) => return format!("ERROR: {e}"),
        };
        let checker = ConcurrentChecker::new(&self.z3);
        match checker.check(&sys) {
            Ok(result) => Self::render(&Report::from_concurrent(&result), input.format.as_deref()),
            Err(e) => format!("ERROR: concurrent check failed: {e}"),
        }
    }

    /// Check spec completeness: detect pre too strong or post too weak.
    #[tool(description = "Check a UTP Design spec for completeness: detects if the precondition is unnecessarily strong or the postcondition is too weak. Pass a JSON string or file path. Optional format: \"markdown\".")]
    fn check_complete(&self, #[tool(aggr)] input: CompleteInput) -> String {
        let design: Design = match Self::load_json(&input.spec) {
            Ok(d) => d,
            Err(e) => return format!("ERROR: {e}"),
        };
        match smt::check_completeness(&self.z3, &design) {
            Ok(result) => Self::render(&Report::from_completeness(&design, &result), input.format.as_deref()),
            Err(e) => format!("ERROR: completeness check failed: {e}"),
        }
    }

    /// Batch-verify all JSON spec files in a directory.
    #[tool(description = "Verify every .json spec file in a directory. Auto-detects spec type (design/machine/concurrent/protocol/csp) for each file. Accepts an optional glob-style filter (prefix/suffix * supported, e.g. \"solidity_*\"). Returns a per-file pass/fail summary and a totals line.")]
    fn batch_dir(&self, #[tool(aggr)] input: BatchInput) -> String {
        let dir_path = Path::new(&input.dir);
        let mut entries: Vec<_> = match std::fs::read_dir(dir_path) {
            Ok(rd) => rd
                .filter_map(|e| e.ok())
                .filter(|e| {
                    e.path().extension().and_then(|x| x.to_str()) == Some("json")
                })
                .map(|e| e.path())
                .collect(),
            Err(e) => return format!("ERROR: cannot read directory '{}': {e}", input.dir),
        };
        entries.sort();

        // Apply optional filter
        if let Some(ref pat) = input.filter {
            let pat = pat.trim_matches('"');
            entries.retain(|p| {
                let fname = p.file_name().and_then(|f| f.to_str()).unwrap_or("");
                if pat.starts_with('*') && pat.ends_with('*') {
                    fname.contains(&pat[1..pat.len() - 1])
                } else if pat.starts_with('*') {
                    fname.ends_with(&pat[1..])
                } else if pat.ends_with('*') {
                    fname.starts_with(&pat[..pat.len() - 1])
                } else {
                    fname == pat
                }
            });
        }

        if entries.is_empty() {
            return format!("No JSON spec files found in '{}'", input.dir);
        }

        let mc = SmMachineChecker::new(&self.z3);
        let cc = ConcurrentChecker::new(&self.z3);
        let mut lines: Vec<String> = Vec::new();
        let (mut pass, mut fail, mut skip) = (0usize, 0usize, 0usize);

        for path in &entries {
            let fname = path.file_name().and_then(|f| f.to_str()).unwrap_or("?");
            let raw = match std::fs::read_to_string(path) {
                Ok(s) => s,
                Err(e) => { lines.push(format!("skip {fname}: {e}")); skip += 1; continue; }
            };
            let val: serde_json::Value = match serde_json::from_str(&raw) {
                Ok(v) => v,
                Err(e) => { lines.push(format!("skip {fname}: JSON parse error: {e}")); skip += 1; continue; }
            };

            let kind = Self::detect_spec_type(&val);
            let report: Report = match kind {
                "design" => {
                    let d: Design = match serde_json::from_value(val) {
                        Ok(x) => x,
                        Err(e) => { lines.push(format!("skip {fname}: {e}")); skip += 1; continue; }
                    };
                    match self.checker.check_design(&d) {
                        Ok(r) => Report::from_check(&d, &r),
                        Err(e) => { lines.push(format!("✗ {fname} [design] ERROR: {e}")); fail += 1; continue; }
                    }
                }
                "machine" => {
                    let m: StateMachine = match serde_json::from_value(val) {
                        Ok(x) => x,
                        Err(e) => { lines.push(format!("skip {fname}: {e}")); skip += 1; continue; }
                    };
                    match mc.check(&m) {
                        Ok(r) => Report::from_machine(&r),
                        Err(e) => { lines.push(format!("✗ {fname} [machine] ERROR: {e}")); fail += 1; continue; }
                    }
                }
                "concurrent" => {
                    let s: ConcurrentSystem = match serde_json::from_value(val) {
                        Ok(x) => x,
                        Err(e) => { lines.push(format!("skip {fname}: {e}")); skip += 1; continue; }
                    };
                    match cc.check(&s) {
                        Ok(r) => Report::from_concurrent(&r),
                        Err(e) => { lines.push(format!("✗ {fname} [concurrent] ERROR: {e}")); fail += 1; continue; }
                    }
                }
                "protocol" => {
                    let p: Protocol = match serde_json::from_value(val) {
                        Ok(x) => x,
                        Err(e) => { lines.push(format!("skip {fname}: {e}")); skip += 1; continue; }
                    };
                    match self.checker.check_protocol(&p) {
                        Ok(r) => Report::from_protocol(&r),
                        Err(e) => { lines.push(format!("✗ {fname} [protocol] ERROR: {e}")); fail += 1; continue; }
                    }
                }
                "csp" => {
                    let rd: ReactiveDesign = match serde_json::from_value(val) {
                        Ok(x) => x,
                        Err(e) => { lines.push(format!("skip {fname}: {e}")); skip += 1; continue; }
                    };
                    match smt::check_reactive(&rd) {
                        Ok(r) => Report::from_csp(&r),
                        Err(e) => { lines.push(format!("✗ {fname} [csp] ERROR: {e}")); fail += 1; continue; }
                    }
                }
                "csp-proc" => {
                    let ps: CspProcessSpec = match serde_json::from_value(val) {
                        Ok(x) => x,
                        Err(e) => { lines.push(format!("skip {fname}: {e}")); skip += 1; continue; }
                    };
                    match smt::check_proc_spec(&ps) {
                        Ok(r) => Report::from_csp(&r),
                        Err(e) => { lines.push(format!("✗ {fname} [csp-proc] ERROR: {e}")); fail += 1; continue; }
                    }
                }
                _ => { lines.push(format!("skip {fname}: unrecognised spec type")); skip += 1; continue; }
            };

            let icon = if report.passed { pass += 1; "✓" } else { fail += 1; "✗" };
            lines.push(format!("{icon} {fname} [{kind}]"));
            if !report.passed {
                for d in &report.details { lines.push(format!("    {d}")); }
            }
        }

        let total = entries.len();
        lines.push(format!("\nBatch: {total} files  ✓ {pass}  ✗ {fail}  skip {skip}"));
        lines.join("\n")
    }

    /// Semantic diff between two Design specs: EQUIVALENT / STRENGTHENING / BREAKING / INCOMPATIBLE.
    #[tool(description = "Compare two UTP Design specs semantically using bidirectional refinement. Returns EQUIVALENT (mutual refinement), STRENGTHENING (new refines old), BREAKING (old refines new, new is weaker), or INCOMPATIBLE (neither direction). Pass specs as JSON strings or file paths.")]
    fn spec_diff(&self, #[tool(aggr)] input: SpecDiffInput) -> String {
        let old_spec: Design = match Self::load_json(&input.spec) {
            Ok(d) => d,
            Err(e) => return format!("ERROR loading spec: {e}"),
        };
        let new_spec: Design = match Self::load_json(&input.imp) {
            Ok(d) => d,
            Err(e) => return format!("ERROR loading imp: {e}"),
        };

        let new_refines_old = self.checker.check_refinement(&old_spec, &new_spec)
            .map(|r| r.is_valid())
            .unwrap_or(false);
        let old_refines_new = self.checker.check_refinement(&new_spec, &old_spec)
            .map(|r| r.is_valid())
            .unwrap_or(false);

        let classification = match (new_refines_old, old_refines_new) {
            (true,  true)  => "EQUIVALENT",
            (true,  false) => "STRENGTHENING",
            (false, true)  => "BREAKING",
            (false, false) => "INCOMPATIBLE",
        };
        format!(
            "New refines old: {}\nOld refines new: {}\nClassification: {}",
            if new_refines_old { "✓" } else { "✗" },
            if old_refines_new { "✓" } else { "✗" },
            classification,
        )
    }

    /// Verify a reactive/CSP process (trace-failure model: R1/R2/R3min, failures, divergence, deadlock).
    #[tool(description = "Verify a ReactiveDesign or CspProcessSpec: R1/R2/R3min healthiness, failures model, divergence consistency, deadlock freedom. Pass a JSON string or file path. CspProcessSpec (algebra form with 'defs'/'main') is expanded first.")]
    fn check_csp(&self, #[tool(aggr)] input: CspInput) -> String {
        let raw = match Self::load_json::<serde_json::Value>(&input.spec) {
            Ok(v) => v,
            Err(e) => return format!("ERROR: {e}"),
        };
        if raw.get("defs").is_some() {
            let ps: CspProcessSpec = match serde_json::from_value(raw) {
                Ok(p) => p,
                Err(e) => return format!("ERROR parsing CspProcessSpec: {e}"),
            };
            match smt::check_proc_spec(&ps) {
                Ok(result) => Self::render(&Report::from_csp(&result), input.format.as_deref()),
                Err(e) => format!("ERROR: CSP proc check failed: {e}"),
            }
        } else {
            let rd: ReactiveDesign = match serde_json::from_value(raw) {
                Ok(r) => r,
                Err(e) => return format!("ERROR parsing ReactiveDesign: {e}"),
            };
            match smt::check_reactive(&rd) {
                Ok(result) => Self::render(&Report::from_csp(&result), input.format.as_deref()),
                Err(e) => format!("ERROR: CSP check failed: {e}"),
            }
        }
    }

    /// Check CSP trace-inclusion refinement: Q ⊑_T P (every trace of Q is a trace of P).
    #[tool(description = "Verify Q ⊑_T P (trace-inclusion refinement): every trace of the implementation must also be a trace of the specification. Both sides accept ReactiveDesign or CspProcessSpec JSON strings or file paths.")]
    fn check_csp_refinement(&self, #[tool(aggr)] input: CspRefineInput) -> String {
        let load = |raw: &str| -> Result<ReactiveDesign, String> {
            let v: serde_json::Value = Self::load_json(raw)?;
            if v.get("defs").is_some() {
                let ps: CspProcessSpec = serde_json::from_value(v)
                    .map_err(|e| format!("parse CspProcessSpec: {e}"))?;
                smt::csp::expand_proc_spec(&ps)
                    .map_err(|e| format!("expand: {e}"))
            } else {
                serde_json::from_value(v).map_err(|e| format!("parse ReactiveDesign: {e}"))
            }
        };
        let spec_rd = match load(&input.spec) {
            Ok(r) => r,
            Err(e) => return format!("ERROR loading spec: {e}"),
        };
        let imp_rd = match load(&input.imp) {
            Ok(r) => r,
            Err(e) => return format!("ERROR loading imp: {e}"),
        };
        match smt::check_csp_refine(&spec_rd, &imp_rd) {
            Ok(result) => result.report().join("\n"),
            Err(e) => format!("ERROR: CSP refinement check failed: {e}"),
        }
    }

    /// Check a cross-paradigm UTP refinement chain S1 ⊑ S2 ⊑ … ⊑ Sn.
    #[tool(description = "Verify a UTP refinement chain S1 ⊑ S2 ⊑ … ⊑ Sn via the unified predicate layer. Each element can be a Design or StateMachine (JSON string or file path). Checks every consecutive link Si ⊑ Si+1 and reports each result. Healthiness (H1/H2) is included automatically for ok-observable Designs.")]
    fn check_refinement_chain(&self, #[tool(aggr)] input: ChainInput) -> String {
        if input.chain.len() < 2 {
            return "ERROR: refinement chain needs at least 2 elements (spec ⊑ impl)".into();
        }

        // Load all UPreds up front; bail on the first parse error.
        let mut preds: Vec<unified::UPred> = Vec::with_capacity(input.chain.len());
        for (i, raw) in input.chain.iter().enumerate() {
            match Self::load_upred(raw) {
                Ok(u) => preds.push(u),
                Err(e) => return format!("ERROR loading chain[{i}]: {e}"),
            }
        }

        // Check each consecutive link.
        let fmt = input.format.as_deref();
        let mut lines: Vec<String> = Vec::new();
        let mut all_hold = true;

        for i in 0..preds.len() - 1 {
            let spec = &preds[i];
            let imp  = &preds[i + 1];
            let link = format!("{} ⊑ {}", spec.name, imp.name);

            match unified::refine::check_unified_refinement(spec, imp, &self.checker) {
                Err(e) => {
                    lines.push(format!("✗ link {}: ERROR: {e}", link));
                    all_hold = false;
                }
                Ok(result) => {
                    if result.is_valid() {
                        lines.push(format!("✓ link {}", link));
                        if !result.healthiness_notes.is_empty() {
                            for n in &result.healthiness_notes {
                                lines.push(format!("  ⚠ {n}"));
                            }
                        }
                    } else {
                        all_hold = false;
                        let r = Report::from_refinement(&result);
                        lines.push(format!("✗ link {}", link));
                        match fmt {
                            Some("markdown") => lines.push(r.to_markdown()),
                            Some("json")     => lines.push(r.to_agent_json()),
                            _                => lines.extend(r.details),
                        }
                    }
                }
            }
        }

        lines.push(String::new());
        lines.push(format!(
            "Chain: {} links  {}",
            preds.len() - 1,
            if all_hold { "all ✓" } else { "FAILED — see above" },
        ));
        lines.join("\n")
    }
}

#[tool(tool_box)]
impl ServerHandler for UtpServer {
    fn get_info(&self) -> ServerInfo {
        ServerInfo {
            instructions: Some(
                "UTP formal verifier with eleven tools:\n\
                 • check_spec             — Design consistency (pre/post/invariants)\n\
                 • check_refinement       — Implementation refines requirement spec\n\
                 • check_machine          — StateMachine safety/liveness/invariants/LTL\n\
                 • check_protocol         — Two-service interface compatibility\n\
                 • check_concurrent       — Concurrent system joint invariants & deadlock\n\
                 • check_complete         — Spec completeness (pre too strong / post too weak)\n\
                 • check_csp              — Reactive/CSP process (R1/R2/R3min, failures, divergence, deadlock)\n\
                 • check_csp_refinement   — CSP trace-inclusion refinement Q ⊑_T P\n\
                 • check_refinement_chain — Unified cross-paradigm chain S1 ⊑ … ⊑ Sn (v0.7.0)\n\
                 • batch_dir              — Verify all JSON specs in a directory\n\
                 • spec_diff              — Semantic diff: EQUIVALENT/STRENGTHENING/BREAKING/INCOMPATIBLE"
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

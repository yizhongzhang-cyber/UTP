/// Report generation: formats verification results for humans and AI agents

use crate::smt::{CheckResult, CompletenessResult, ProtocolResult, RefinementResult, CspCheckResult, CspRefineResult};
use crate::smt::machine::SmCheckResult;
use crate::smt::concurrent::ConcurrentResult;
use crate::ir::Design;

pub struct Report {
    pub design_name: String,
    pub passed: bool,
    pub details: Vec<String>,
    /// SARIF ruleId: UTP001 check/refine, UTP002 machine, UTP003 concurrent, UTP004 protocol, UTP005 complete.
    pub rule_id: String,
}

impl Report {
    pub fn from_check(design: &Design, result: &CheckResult) -> Self {
        let details = match result {
            CheckResult::Valid => vec![
                format!("✓ All properties verified for `{}`", design.name),
                format!("  Precondition:  {}", describe_pred(&design.pre)),
                format!("  Postcondition: {}", describe_pred(&design.post)),
                if design.invariants.is_empty() {
                    "  Invariants: none".into()
                } else {
                    format!("  Invariants: {} checked", design.invariants.len())
                },
            ],
            CheckResult::Counterexample(witness) => {
                let mut d = vec![
                    format!("✗ Property violation found in `{}`", design.name),
                    "  Counterexample:".into(),
                ];
                for w in witness { d.push(format!("    {}", w)); }
                d.push("  Fix: review postcondition or implementation logic.".into());
                d
            }
            CheckResult::MinimisedCounterexample(witness) => {
                let mut d = vec![
                    format!("✗ Property violation found in `{}`", design.name),
                    "  Counterexample (minimised):".into(),
                ];
                for w in witness { d.push(format!("    {}", w)); }
                d.push("  Fix: review postcondition or implementation logic.".into());
                d
            }
            CheckResult::Unknown(reason) => vec![
                format!("? Verification inconclusive for `{}`", design.name),
                format!("  Reason: {}", reason),
            ],
            CheckResult::VacuousPre => vec![
                format!("✗ Vacuous specification detected in `{}`", design.name),
                "  ⚠ Precondition is unsatisfiable — spec is vacuous (no input can trigger it)".into(),
                "  Fix: review the precondition; it currently admits no inputs.".into(),
            ],
            CheckResult::HealthinessViolation(notes) => {
                let mut d = vec![
                    format!("✗ Healthiness violation (H1/H2) found in `{}`", design.name),
                ];
                for n in notes {
                    d.push(format!("  ⚠ {}", n.trim_start()));
                }
                d.push("  Fix: strengthen the precondition to exclude abort paths (e.g. require divisors to be nonzero), or mark the design Partial if non-termination is intended.".into());
                d
            },
        };
        Report {
            design_name: design.name.clone(),
            passed: matches!(result, CheckResult::Valid),
            details,
            rule_id: "UTP001".into(),
        }
    }

    pub fn from_refinement(result: &RefinementResult) -> Self {
        let passed = result.is_valid();
        let mut details = vec![format!(
            "{} `{}` refines `{}`",
            if passed { "✓" } else { "✗" },
            result.impl_name, result.spec_name
        )];
        if !result.pre_holds {
            details.push("  ✗ Precondition weakening failed: implementation is more restrictive than spec".into());
        }
        if !result.post_holds {
            details.push("  ✗ Postcondition strengthening failed: implementation does not guarantee spec".into());
        }
        if !result.safety_holds {
            details.push("  ✗ Safety obligation failed: implementation accepts inputs for which it cannot guarantee the spec's properties (e.g. missing guard)".into());
        }
        if !result.invariants_hold {
            details.push("  ✗ Invariant obligation failed: implementation does not preserve the spec's data invariants for all inputs it accepts".into());
        }
        // v0.6.0: unified single-query refinement verdict.
        if let Some(u) = result.unified_holds {
            if u {
                details.push("  ✓ Unified refinement query holds: spec.pre ∧ impl.post ⇒ impl.pre ∧ spec.post ∧ spec invariants (single Z3 implication)".into());
            } else {
                details.push("  ✗ Unified refinement query failed: there is a state satisfying spec.pre ∧ impl.post that violates impl.pre, spec.post, or the spec invariants".into());
            }
        }
        for note in &result.healthiness_notes {
            details.push(format!("  ✗ {}", note.trim_start()));
        }
        if passed {
            details.push("  ✓ All refinement obligations hold (pre, post, safety, invariants)".into());
        }
        Report { design_name: result.impl_name.clone(), passed, details, rule_id: "UTP001".into() }
    }

    pub fn from_protocol(result: &ProtocolResult) -> Self {
        let mut details = vec![format!(
            "{} Protocol `{}`: `{}` → `{}`",
            if result.passed { "✓" } else { "✗" },
            result.name, result.producer, result.consumer
        )];
        if result.passed {
            details.push(format!(
                "  ✓ `{}`'s outputs always satisfy `{}`'s preconditions on the interface",
                result.producer, result.consumer
            ));
        } else {
            details.push("  ✗ Interface incompatible: producer can emit a value the consumer rejects".into());
            if !result.counterexample.is_empty() {
                details.push("  Counterexample:".into());
                for w in &result.counterexample { details.push(format!("    {}", w)); }
            }
        }
        Report { design_name: result.name.clone(), passed: result.passed, details, rule_id: "UTP004".into() }
    }

    /// Build a Report from a state-machine result so SARIF/JSON output is available.
    pub fn from_machine(result: &SmCheckResult) -> Self {
        Report {
            design_name: result.name.clone(),
            passed: result.passed(),
            details: result.report(),
            rule_id: "UTP002".into(),
        }
    }

    /// Build a Report from a concurrent-system result so SARIF/JSON output is available.
    pub fn from_concurrent(result: &ConcurrentResult) -> Self {
        Report {
            design_name: result.name.clone(),
            passed: result.passed(),
            details: result.report(),
            rule_id: "UTP003".into(),
        }
    }

    /// Build a Report from a reactive/CSP process result.
    pub fn from_csp(result: &CspCheckResult) -> Self {
        Report {
            design_name: result.name.clone(),
            passed: result.passed(),
            details: result.report(),
            rule_id: "UTP006".into(),
        }
    }

    /// Build a Report from a CSP trace-inclusion refinement result.
    pub fn from_csp_refine(result: &CspRefineResult) -> Self {
        Report {
            design_name: result.impl_name.clone(),
            passed: result.passed,
            details: result.report(),
            rule_id: "UTP006".into(),
        }
    }

    /// Build a Report from a completeness analysis result.
    pub fn from_completeness(design: &Design, result: &CompletenessResult) -> Self {
        let passed = result.pre_warnings.is_empty()
            && result.post_warnings.is_empty()
            && !result.post_is_trivial;
        let header = format!(
            "{} Spec completeness: `{}`",
            if passed { "✓" } else { "✗" },
            design.name
        );
        let mut details = vec![header];
        if passed {
            details.push("✓ Spec completeness: no obvious gaps".into());
        } else {
            for w in &result.pre_warnings {
                details.push(format!("  ⚠ {}", w));
            }
            for w in &result.post_warnings {
                details.push(format!("  ✗ {}", w));
            }
        }
        Report {
            design_name: design.name.clone(),
            passed,
            details,
            rule_id: "UTP005".into(),
        }
    }

    pub fn print(&self) {
        for line in &self.details { println!("{}", line); }
    }

    /// Render as a Markdown table — readable in Cursor chat, VS Code Markdown preview,
    /// GitHub comments and any tool that renders GFM tables.
    pub fn to_markdown(&self) -> String {
        let status = if self.passed { "✅ PASS" } else { "❌ FAIL" };
        let mut md = format!(
            "## `{}` — {}\n\n| Obligation | Result | Detail |\n|---|---|---|\n",
            self.design_name, status
        );
        for line in &self.details {
            let stripped = line.trim();
            if stripped.is_empty() { continue; }
            // Parse "  ✓/✗/⚠ Label" lines into table rows.
            let (icon, rest) = if stripped.starts_with('✓') {
                ("✅", stripped.trim_start_matches('✓').trim())
            } else if stripped.starts_with('✗') {
                ("❌", stripped.trim_start_matches('✗').trim())
            } else if stripped.starts_with('⚠') {
                ("⚠️", stripped.trim_start_matches('⚠').trim())
            } else if stripped.starts_with('?') {
                ("❓", stripped.trim_start_matches('?').trim())
            } else {
                // Violation detail lines (start with "⚠ ") become italic sub-rows.
                md.push_str(&format!("| | | *{}* |\n", stripped.replace('|', "\\|")));
                continue;
            };
            // Split "Label — detail" or just use the whole as label.
            let (label, detail) = if let Some(pos) = rest.find(" — ") {
                (&rest[..pos], rest[pos + 3..].trim())
            } else if let Some(pos) = rest.find(": ") {
                (&rest[..pos + 1], rest[pos + 2..].trim())
            } else {
                (rest, "")
            };
            md.push_str(&format!(
                "| {} | {} | {} |\n",
                label.replace('|', "\\|"),
                icon,
                detail.replace('|', "\\|")
            ));
        }
        // Violations block
        if !self.passed {
            let viols: Vec<&str> = self.details.iter()
                .filter(|d| d.trim_start().starts_with('⚠'))
                .map(|d| d.trim_start().trim_start_matches('⚠').trim())
                .collect();
            if !viols.is_empty() {
                md.push_str("\n### Violations\n");
                for v in viols {
                    md.push_str(&format!("- {}\n", v));
                }
            }
        }
        md
    }

    /// Structured output for MCP agents: machine-parseable verdict,
    /// per-obligation status, counterexample lines and concrete next steps.
    /// The calling agent (Cursor / Claude Code) performs the code fix itself;
    /// the server stays LLM-free and only provides ground truth.
    pub fn to_agent_json(&self) -> String {
        let mut obligations: Vec<serde_json::Value> = Vec::new();
        let mut counterexample: Vec<String> = Vec::new();
        let mut in_cex = false;
        for line in &self.details {
            let s = line.trim_start();
            if s.starts_with("Counterexample") {
                in_cex = true;
                continue;
            }
            if in_cex {
                let body = s.trim();
                if body.starts_with("✗") || body.starts_with("Fix:") || body.starts_with("⚠") {
                    in_cex = false;
                } else if !body.is_empty() {
                    counterexample.push(body.to_string());
                    continue;
                }
            }
            let (status, rest) = if let Some(r) = s.strip_prefix('✓') {
                ("passed", r.trim())
            } else if let Some(r) = s.strip_prefix('✗') {
                ("failed", r.trim())
            } else if let Some(r) = s.strip_prefix('⚠') {
                ("warning", r.trim())
            } else if let Some(r) = s.strip_prefix('?') {
                ("unknown", r.trim())
            } else {
                continue;
            };
            obligations.push(serde_json::json!({
                "status": status,
                "label": rest,
            }));
        }
        let next_steps: Vec<String> = if self.passed {
            vec![
                "All obligations discharged — the spec/implementation pair is proved correct for every input.".into(),
                "Optionally re-run with a neighbouring spec to keep coverage growing.".into(),
            ]
        } else {
            let mut steps = vec![
                format!(
                    "Fix `{}` so the failing obligations above hold for ALL inputs, not just the sampled ones.",
                    self.design_name
                ),
                "Repair the code in the editor/workspace yourself — do NOT ask this server to edit files.".into(),
            ];
            if !counterexample.is_empty() {
                steps.push(format!(
                    "Reproduce with this counterexample input first: {}",
                    counterexample.join("; ")
                ));
            }
            steps.push(format!(
                "After editing, call the same UTP tool again with the updated spec/implementation to re-verify.",
            ));
            steps.push("Repeat until the tool returns passed=true — only then is the fix proved, not merely tested.".into());
            steps
        };
        serde_json::json!({
            "tool": "utp-verify",
            "design": self.design_name,
            "rule_id": self.rule_id,
            "passed": self.passed,
            "obligations": obligations,
            "counterexample": counterexample,
            "details": self.details,
            "next_steps": next_steps,
        })
        .to_string()
    }

    pub fn to_json(&self) -> String {
        serde_json::json!({
            "design": self.design_name,
            "passed": self.passed,
            "details": self.details,
        }).to_string()
    }

    /// SARIF 2.1.0 output for GitHub Code Scanning.
    pub fn to_sarif(&self, spec_path: &str) -> String {
        let uri = spec_path.replace('\\', "/");
        let rule_id = &self.rule_id;
        let results: Vec<serde_json::Value> = if self.passed {
            vec![serde_json::json!({
                "ruleId": rule_id,
                "level": "none",
                "message": { "text": format!("`{}` passed all verification obligations", self.design_name) },
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": uri}}}],
            })]
        } else {
            self.details.iter()
                .filter(|d| d.contains('✗') || d.contains('?') || d.contains('⚠'))
                .map(|d| {
                    let text = d.trim_start()
                        .trim_start_matches(|c: char| c == '✗' || c == '?' || c == '✓' || c == '⚠')
                        .trim_start();
                    serde_json::json!({
                        "ruleId": rule_id,
                        "level": "error",
                        "message": { "text": text },
                        "locations": [{"physicalLocation": {"artifactLocation": {"uri": uri}}}],
                    })
                }).collect()
        };
        let rule_desc = match rule_id.as_str() {
            "UTP001" => "design property violated",
            "UTP002" => "state machine property violated",
            "UTP003" => "concurrent system property violated",
            "UTP004" => "protocol compatibility violated",
            "UTP005" => "spec completeness warning",
            _        => "verification property violated",
        };
        serde_json::json!({
            "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
            "version": "2.1.0",
            "runs": [{"tool": {"driver": {
                "name": "utp-verify",
                "informationUri": "https://github.com/yizhongzhang-cyber/UTP",
                "version": env!("CARGO_PKG_VERSION"),
                "rules": [{"id": rule_id, "shortDescription": {"text": rule_desc}}],
            }}, "results": results}],
        }).to_string()
    }
}

fn describe_pred(pred: &crate::ir::Pred) -> String {
    use crate::ir::Pred;
    match pred {
        Pred::True => "true".into(),
        Pred::False => "false".into(),
        Pred::Cmp { lhs, op, rhs } => format!("{:?} {:?} {:?}", lhs, op, rhs),
        Pred::And(ps) => format!("({} conditions)", ps.len()),
        Pred::Or(ps) => format!("(any of {} conditions)", ps.len()),
        Pred::Not(_) => "negation".into(),
        Pred::Implies(_, _) => "implication".into(),
        Pred::StrContains { .. } => "str.contains".into(),
        Pred::StrPrefix { .. }   => "str.prefixof".into(),
        Pred::StrSuffix { .. }   => "str.suffixof".into(),
        Pred::SeqContains { .. } => "seq.contains".into(),
        Pred::ForAll { var, bound, .. } => format!("∀{}∈[0..{:?})", var, bound),
        Pred::Exists { var, bound, .. } => format!("∃{}∈[0..{:?})", var, bound),
        Pred::IsSome { opt } => format!("isSome({:?})", opt),
        Pred::IsNone { opt } => format!("isNone({:?})", opt),
        Pred::IsOk  { res }  => format!("isOk({:?})", res),
        Pred::IsErr { res }  => format!("isErr({:?})", res),
        Pred::MapHasKey { .. } => "map.hasKey".into(),
        Pred::SetContains { .. } => "set.contains".into(),
        Pred::SetSubset { .. }   => "set.subset".into(),
        Pred::MapEmpty { .. }    => "map.empty".into(),
        Pred::MapForAll { .. }   => "map.forall".into(),
        Pred::SetEmpty { .. }    => "set.empty".into(),
        Pred::MapExists { .. }   => "map.exists".into(),
        Pred::SetExists { .. }   => "set.exists".into(),
    }
}


#[cfg(test)]
mod agent_json_tests {
    use super::*;

    fn failing_report() -> Report {
        Report {
            design_name: "transfer".into(),
            passed: false,
            details: vec![
                "✗ Property violation found in `transfer`".into(),
                "  Counterexample:".into(),
                "    from = 0".into(),
                "    amount = 5".into(),
                "  Fix: review postcondition or implementation logic.".into(),
            ],
            rule_id: "UTP001".into(),
        }
    }

    #[test]
    fn agent_json_failed_has_counterexample_and_steps() {
        let js: serde_json::Value =
            serde_json::from_str(&failing_report().to_agent_json()).unwrap();
        assert_eq!(js["tool"], "utp-verify");
        assert_eq!(js["design"], "transfer");
        assert_eq!(js["passed"], false);
        assert_eq!(js["rule_id"], "UTP001");
        let cex = js["counterexample"].as_array().unwrap();
        assert!(cex.iter().any(|w| w.as_str().unwrap().contains("amount = 5")));
        let steps = js["next_steps"].as_array().unwrap();
        assert!(steps.iter().any(|s| s.as_str().unwrap().contains("re-verify")));
        assert!(steps.iter().any(|s| s.as_str().unwrap().contains("passed=true")));
    }

    #[test]
    fn agent_json_passed_has_positive_steps() {
        let r = Report {
            design_name: "ok_fn".into(),
            passed: true,
            details: vec!["✓ All properties verified for `ok_fn`".into()],
            rule_id: "UTP001".into(),
        };
        let js: serde_json::Value = serde_json::from_str(&r.to_agent_json()).unwrap();
        assert_eq!(js["passed"], true);
        assert_eq!(js["counterexample"].as_array().unwrap().len(), 0);
        let steps = js["next_steps"].as_array().unwrap();
        assert!(steps.iter().any(|s| s.as_str().unwrap().contains("proved correct")));
    }

    #[test]
    fn agent_json_obligations_parsed_from_details() {
        let r = Report {
            design_name: "m".into(),
            passed: false,
            details: vec![
                "✓ Precondition satisfiable".into(),
                "✗ Postcondition strengthening failed".into(),
            ],
            rule_id: "UTP001".into(),
        };
        let js: serde_json::Value = serde_json::from_str(&r.to_agent_json()).unwrap();
        let obls = js["obligations"].as_array().unwrap();
        assert_eq!(obls.len(), 2);
        assert_eq!(obls[0]["status"], "passed");
        assert_eq!(obls[1]["status"], "failed");
    }
}

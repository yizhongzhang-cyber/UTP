/// Report generation: formats verification results for humans and AI agents

use crate::smt::{CheckResult, ProtocolResult, RefinementResult};
use crate::ir::Design;

pub struct Report {
    pub design_name: String,
    pub passed: bool,
    pub details: Vec<String>,
}

impl Report {
    pub fn from_check(design: &Design, result: &CheckResult) -> Self {
        match result {
            CheckResult::Valid => Report {
                design_name: design.name.clone(),
                passed: true,
                details: vec![
                    format!("✓ All properties verified for `{}`", design.name),
                    format!("  Precondition:  {}", describe_pred(&design.pre)),
                    format!("  Postcondition: {}", describe_pred(&design.post)),
                    if design.invariants.is_empty() {
                        "  Invariants: none".into()
                    } else {
                        format!("  Invariants: {} checked", design.invariants.len())
                    },
                ],
            },
            CheckResult::Counterexample(witness) => Report {
                design_name: design.name.clone(),
                passed: false,
                details: {
                    let mut d = vec![
                        format!("✗ Property violation found in `{}`", design.name),
                        "  Counterexample:".into(),
                    ];
                    for w in witness {
                        d.push(format!("    {}", w));
                    }
                    d.push("  Fix: review postcondition or implementation logic.".into());
                    d
                },
            },
            CheckResult::Unknown(reason) => Report {
                design_name: design.name.clone(),
                passed: false,
                details: vec![
                    format!("? Verification inconclusive for `{}`", design.name),
                    format!("  Reason: {}", reason),
                ],
            },
            CheckResult::VacuousPre => Report {
                design_name: design.name.clone(),
                passed: false,
                details: vec![
                    format!("✗ Vacuous specification detected in `{}`", design.name),
                    "  ⚠ Precondition is unsatisfiable — spec is vacuous (no input can trigger it)".into(),
                    "  Fix: review the precondition; it currently admits no inputs.".into(),
                ],
            },
        }
    }

    pub fn from_refinement(result: &RefinementResult) -> Self {
        let passed = result.is_valid();
        let mut details = vec![
            format!(
                "{} `{}` refines `{}`",
                if passed { "✓" } else { "✗" },
                result.impl_name,
                result.spec_name
            ),
        ];
        if !result.pre_holds {
            details.push(
                "  ✗ Precondition weakening failed: implementation is more restrictive than spec"
                    .into(),
            );
        }
        if !result.post_holds {
            details.push(
                "  ✗ Postcondition strengthening failed: implementation does not guarantee spec"
                    .into(),
            );
        }
        if !result.safety_holds {
            details.push(
                "  ✗ Safety obligation failed: implementation accepts inputs for which it cannot guarantee the spec's properties (e.g. missing guard)".into(),
            );
        }
        if !result.invariants_hold {
            details.push(
                "  ✗ Invariant obligation failed: implementation does not preserve the spec's data invariants for all inputs it accepts".into(),
            );
        }
        if passed {
            details.push("  ✓ All refinement obligations hold (pre, post, safety, invariants)".into());
        }
        Report {
            design_name: result.impl_name.clone(),
            passed,
            details,
        }
    }

    pub fn from_protocol(result: &ProtocolResult) -> Self {
        let mut details = vec![format!(
            "{} Protocol `{}`: `{}` → `{}`",
            if result.passed { "✓" } else { "✗" },
            result.name,
            result.producer,
            result.consumer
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
                for w in &result.counterexample {
                    details.push(format!("    {}", w));
                }
            }
        }
        Report {
            design_name: result.name.clone(),
            passed: result.passed,
            details,
        }
    }

    pub fn print(&self) {
        for line in &self.details {
            println!("{}", line);
        }
    }

    pub fn to_json(&self) -> String {
        serde_json::json!({
            "design": self.design_name,
            "passed": self.passed,
            "details": self.details,
        })
        .to_string()
    }

    /// D4 — SARIF 2.1.0 output for GitHub Code Scanning.
    /// One result object per failing detail line (level "error"); when the
    /// verification passed, a single success result with level "none" is
    /// emitted so tooling can see the run happened.
    pub fn to_sarif(&self, spec_path: &str) -> String {
        // SARIF artifact URIs are paths: use forward slashes regardless of host OS.
        let uri = spec_path.replace('\\', "/");
        let results: Vec<serde_json::Value> = if self.passed {
            vec![serde_json::json!({
                "ruleId": "UTP001",
                "level": "none",
                "message": { "text": format!("`{}` passed all verification obligations", self.design_name) },
                "locations": [{ "physicalLocation": { "artifactLocation": { "uri": uri } } }],
            })]
        } else {
            self.details
                .iter()
                .filter(|d| d.contains('✗') || d.contains('?'))
                .map(|d| {
                    let text = d
                        .trim_start()
                        .trim_start_matches(|c: char| c == '✗' || c == '?' || c == '✓' || c == '⚠')
                        .trim_start();
                    serde_json::json!({
                        "ruleId": "UTP001",
                        "level": "error",
                        "message": { "text": text },
                        "locations": [{ "physicalLocation": { "artifactLocation": { "uri": uri } } }],
                    })
                })
                .collect()
        };
        serde_json::json!({
            "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
            "version": "2.1.0",
            "runs": [{
                "tool": {
                    "driver": {
                        "name": "utp-verify",
                        "informationUri": "https://github.com/",
                        "version": "0.1.0",
                        "rules": [{
                            "id": "UTP001",
                            "shortDescription": { "text": "design property violated" },
                        }],
                    },
                },
                "results": results,
            }],
        })
        .to_string()
    }
}

fn describe_pred(pred: &crate::ir::Pred) -> String {
    use crate::ir::Pred;
    match pred {
        Pred::True => "true".into(),
        Pred::False => "false".into(),
        Pred::Cmp { lhs, op, rhs } => {
            format!("{:?} {:?} {:?}", lhs, op, rhs)
        }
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
        Pred::SetSubset { .. } => "set.subset(unimplemented)".into(),
    }
}

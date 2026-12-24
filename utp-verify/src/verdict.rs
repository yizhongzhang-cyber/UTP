/// Unified verdict vocabulary for UTP Verify (P0-2).
///
/// Every verification result — whether it comes from a spec-only check,
/// a refinement, source translation, or the probabilistic checker — maps
/// to one of these six outcomes.  Callers that expose the verdict to users
/// should use `as_str()` for display and `exit_code()` for the process
/// exit code.

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Verdict enum
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Verdict {
    /// All obligations discharged for the stated subject and scope.
    Proved,
    /// A concrete counterexample was found.
    Refuted,
    /// Obligations discharged only within explicitly stated bounds
    /// (e.g. loop unrolling depth, integer range).
    Bounded,
    /// The input contains language or semantic features not yet supported.
    Unsupported,
    /// The solver timed out or returned `unknown`.
    Unknown,
    /// The tool or its environment encountered an internal error.
    Error,
}

impl Verdict {
    /// Process exit code matching the new `verify-source` command contract.
    /// The classic `check`/`refine`/`machine` commands keep 0/1 compatibility;
    /// new commands should use this.
    pub fn exit_code(self) -> i32 {
        match self {
            Verdict::Proved     => 0,
            Verdict::Refuted    => 1,
            Verdict::Bounded    => 2,
            Verdict::Unsupported => 3,
            Verdict::Unknown    => 3,
            Verdict::Error      => 4,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Verdict::Proved      => "PROVED",
            Verdict::Refuted     => "REFUTED",
            Verdict::Bounded     => "BOUNDED",
            Verdict::Unsupported => "UNSUPPORTED",
            Verdict::Unknown     => "UNKNOWN",
            Verdict::Error       => "ERROR",
        }
    }
}

impl std::fmt::Display for Verdict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

// ---------------------------------------------------------------------------
// Toolchain version record
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ToolchainInfo {
    pub utp: String,
    pub frontend: String,
    pub z3: String,
}

// ---------------------------------------------------------------------------
// VerdictReport — full structured result per §4 of the supplement
// ---------------------------------------------------------------------------

/// Subject of the proof: what was actually verified.
/// Only `code` may carry the "PROVED" label for code correctness claims.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Subject {
    /// A source-code implementation was checked against the spec.
    Code,
    /// A model (Design / StateMachine) was checked.
    Model,
    /// Only the spec itself was checked (consistency / well-formedness).
    Spec,
}

impl Default for Subject {
    fn default() -> Self { Subject::Spec }
}

/// How the spec was produced.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SpecSource {
    HumanConfirmed,
    InferredFromBody,
    LlmSynthesised,
    Unknown,
}

impl Default for SpecSource {
    fn default() -> Self { SpecSource::Unknown }
}

/// Termination status recorded with a verdict.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Termination {
    Proved,
    Unknown,
    NotApplicable,
}

impl Default for Termination {
    fn default() -> Self { Termination::NotApplicable }
}

/// Full structured verdict as defined in supplement §4.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct VerdictReport {
    /// The overall verdict.
    pub verdict: Option<Verdict>,
    /// What was checked.
    pub subject: Subject,
    /// Whether termination was proved alongside correctness.
    pub termination: Termination,
    /// Any `Assume` predicates that were added (weakens the conclusion).
    #[serde(default)]
    pub assumptions: Vec<String>,
    /// Non-null when verdict == Bounded: description of the bound.
    pub bounds: Option<String>,
    /// Non-null when verdict == Refuted: a witness for the counterexample.
    pub counterexample: Option<serde_json::Value>,
    /// Non-null when counterexample != null: how to replay it in the
    /// source language (or null / "not_replayed").
    pub replay: Option<String>,
    /// How the spec was produced.
    pub spec_source: SpecSource,
    /// Versions of the tool components used.
    pub toolchain: ToolchainInfo,
}

#[allow(dead_code)] // constructors used by upcoming verify-source command (P1-10)
impl VerdictReport {
    pub fn unsupported(reason: impl Into<String>) -> Self {
        VerdictReport {
            verdict: Some(Verdict::Unsupported),
            subject: Subject::Code,
            assumptions: vec![reason.into()],
            ..Default::default()
        }
    }

    pub fn spec_consistent() -> Self {
        VerdictReport {
            verdict: Some(Verdict::Proved),
            subject: Subject::Spec,
            ..Default::default()
        }
    }
}

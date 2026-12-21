/// CSP / Reactive Design checker — full implementation (v0.4.1)
///
/// Checks:
///  1. R1  — prefix closure (every prefix of an accepted trace is accepted
///           and not refused; non-empty accept sets include the empty trace)
///  2. R2  — extension freedom (if P accepts a continuation of T, the
///           one-step extension that leads there is not refused)
///  3. R3min — empty trace is not refused
///  4. Consistency — accept ∩ refuse = ∅; all events in alphabet
///  5. Deadlock freedom (optional)  — every short accepted trace has a
///           non-refused single-event extension
///  6. Failures model — per-state refusal sets are closed under subset
///           and consistent with alphabet
///  7. Divergence consistency — no divergence trace is in accept set;
///           divergence-free claim checked against divergences field
///  8. CspProcessSpec algebra — algebraic process terms are expanded to
///           trace/refusal/divergence sets within trace_bound, then the
///           same 1-7 pipeline runs on the expansion.
///  9. Trace-inclusion refinement — Q ⊑_T P iff traces(Q) ⊆ traces(P)
///           (checked for CspRefineInput; both sides may be ReactiveDesign
///           or CspProcessSpec)

use std::collections::{HashMap, HashSet, BTreeSet};
use crate::ir::{ReactiveDesign, CspEvent, CspProc, CspDef, CspProcessSpec};

// ── Public result type ──────────────────────────────────────────────────────

#[derive(Debug)]
pub struct CspFullResult {
    pub name: String,
    pub r1_ok: bool,
    pub r2_ok: bool,
    pub r3_ok: bool,
    pub consistency_ok: bool,
    pub deadlock_ok: bool,
    pub failures_ok: bool,
    pub divergence_ok: bool,
    pub violations: Vec<String>,
}

impl CspFullResult {
    pub fn passed(&self) -> bool {
        self.r1_ok && self.r2_ok && self.r3_ok
            && self.consistency_ok && self.deadlock_ok
            && self.failures_ok && self.divergence_ok
    }

    pub fn report(&self) -> Vec<String> {
        let icon = if self.passed() { "✓" } else { "✗" };
        let mut out = vec![format!(
            "{} Reactive/CSP process `{}` (trace-failure model)",
            icon, self.name
        )];
        let chk = |ok: bool, lbl: &str| format!("  {} {}", if ok { "✓" } else { "✗" }, lbl);
        out.push(chk(self.r1_ok, "R1 healthiness (prefix closure)"));
        out.push(chk(self.r2_ok, "R2 healthiness (extension freedom)"));
        out.push(chk(self.r3_ok, "R3min healthiness (empty trace not refused)"));
        out.push(chk(self.consistency_ok, "Trace consistency (accept ∩ refuse = ∅, alphabet complete)"));
        out.push(chk(self.deadlock_ok, "Deadlock freedom"));
        out.push(chk(self.failures_ok, "Failures model (per-state refusal closure)"));
        out.push(chk(self.divergence_ok, "Divergence consistency"));
        for v in &self.violations {
            out.push(format!("    ⚠ {}", v));
        }
        out
    }
}

// ── Trace-inclusion refinement result ──────────────────────────────────────

#[derive(Debug)]
pub struct CspRefineResult {
    pub spec_name: String,
    pub impl_name: String,
    pub passed: bool,
    pub violations: Vec<String>,
}

impl CspRefineResult {
    pub fn report(&self) -> Vec<String> {
        let icon = if self.passed { "✓" } else { "✗" };
        let mut out = vec![format!(
            "{} `{}` ⊑_T `{}` (trace inclusion)",
            icon, self.impl_name, self.spec_name
        )];
        if self.passed {
            out.push("  ✓ Every impl trace is a spec trace (trace-inclusion refinement holds)".into());
        } else {
            out.push("  ✗ Impl accepts a trace the spec does not:".into());
            for v in &self.violations {
                out.push(format!("    ⚠ {}", v));
            }
        }
        out
    }
}

// ── Core check ─────────────────────────────────────────────────────────────

pub fn check_reactive_full(rd: &ReactiveDesign) -> anyhow::Result<CspFullResult> {
    let mut result = CspFullResult {
        name: rd.name.clone(),
        r1_ok: true, r2_ok: true, r3_ok: true,
        consistency_ok: true, deadlock_ok: true,
        failures_ok: true, divergence_ok: true,
        violations: Vec::new(),
    };

    let alphabet_set: HashSet<&str> =
        rd.alphabet.iter().map(|e| e.name.as_str()).collect();
    let refuse_set: HashSet<&Vec<String>> = rd.refuse.iter().collect();
    let accept_set: HashSet<&Vec<String>> = rd.accept.iter().collect();

    // ── 3. R3min ─────────────────────────────────────────────────────────────
    if refuse_set.contains(&vec![] as &Vec<String>) {
        result.r3_ok = false;
        result.violations.push("R3min: empty trace [] is in refuse set".into());
    }

    // ── 4. Event names ───────────────────────────────────────────────────────
    for (tag, traces) in [("accept", &rd.accept), ("refuse", &rd.refuse)] {
        for tr in traces {
            for ev in tr {
                if !alphabet_set.contains(ev.as_str()) {
                    result.consistency_ok = false;
                    result.violations.push(format!(
                        "Consistency: unknown event '{}' in {} trace {:?}", ev, tag, tr));
                }
            }
        }
    }

    // ── 4. accept ∩ refuse = ∅ ───────────────────────────────────────────────
    for t in &rd.accept {
        if refuse_set.contains(t) {
            result.consistency_ok = false;
            result.violations.push(format!(
                "Consistency: trace {:?} is in both accept and refuse", t));
        }
    }

    // ── 1. R1 ────────────────────────────────────────────────────────────────
    if !rd.accept.is_empty() && !accept_set.contains(&Vec::<String>::new()) {
        result.r1_ok = false;
        result.violations.push("R1: empty trace [] must be in accept when accept is non-empty".into());
    }
    'r1: for trace in &rd.accept {
        for prefix_len in 0..trace.len() {
            let prefix: Vec<String> = trace[..prefix_len].to_vec();
            if !accept_set.contains(&prefix) {
                result.r1_ok = false;
                result.violations.push(format!(
                    "R1: prefix {:?} of accepted trace {:?} is not accepted", prefix, trace));
                break 'r1;
            }
            if refuse_set.contains(&prefix) {
                result.r1_ok = false;
                result.violations.push(format!(
                    "R1: prefix {:?} of accepted trace {:?} is in refuse set", prefix, trace));
                break 'r1;
            }
        }
    }

    // ── 2. R2 ────────────────────────────────────────────────────────────────
    // If the process accepts a longer trace T ++ s where |s| >= 1, then for
    // every k with |T| < k <= |T++s|, the intermediate prefix T[0..k] must not
    // be refused.  This checks the one-step case (k = |T| + 1) which is both
    // the most common and sufficient for a finite trace set.
    'r2: for shorter in &rd.accept {
        for longer in &rd.accept {
            if longer.len() > shorter.len()
                && longer.starts_with(shorter.as_slice())
            {
                // Check every intermediate step between shorter and longer.
                for mid_len in (shorter.len() + 1)..longer.len() {
                    let mid: Vec<String> = longer[..mid_len].to_vec();
                    if refuse_set.contains(&mid) {
                        result.r2_ok = false;
                        result.violations.push(format!(
                            "R2: trace {:?} is refused but is an intermediate step between accepted {:?} and {:?}",
                            mid, shorter, longer));
                        break 'r2;
                    }
                }
            }
        }
    }

    // ── 5. Deadlock freedom ───────────────────────────────────────────────────
    if rd.deadlock_free {
        let bound = rd.trace_bound.min(16);
        for trace in &rd.accept {
            if trace.len() >= bound { continue; }
            let all_refused = !rd.alphabet.is_empty()
                && rd.alphabet.iter().all(|ev| {
                    let mut ext = trace.clone();
                    ext.push(ev.name.clone());
                    refuse_set.contains(&ext)
                });
            if all_refused {
                result.deadlock_ok = false;
                result.violations.push(format!(
                    "Deadlock: trace {:?} has no non-refused single-event extension", trace));
            }
        }
    }

    // ── 6. Failures model ─────────────────────────────────────────────────────
    // Per-state refusal sets must:
    //  a) Only name events in the alphabet.
    //  b) The trace that triggers the refusal must be in accept.
    //  c) Subset closure: if (T, X) is a refusal, then (T, Y) for any Y ⊆ X
    //     is also valid — we cannot check exhaustiveness, so we just verify
    //     that declared refusals are individually sound.
    for sr in &rd.refusals {
        // trace must be accepted
        if !accept_set.contains(&sr.trace) {
            result.failures_ok = false;
            result.violations.push(format!(
                "Failures: refusal after {:?} declared but that trace is not accepted", sr.trace));
        }
        // events must be in alphabet
        for ev in &sr.refuses {
            if !alphabet_set.contains(ev.as_str()) {
                result.failures_ok = false;
                result.violations.push(format!(
                    "Failures: event '{}' in refusal set after {:?} is not in alphabet", ev, sr.trace));
            }
        }
    }

    // ── 7. Divergence consistency ─────────────────────────────────────────────
    for div_trace in &rd.divergences {
        // A divergence trace must not appear in accept (divergent behaviour is
        // incompatible with normal acceptance in UTP reactive designs).
        if accept_set.contains(div_trace) {
            result.divergence_ok = false;
            result.violations.push(format!(
                "Divergence: trace {:?} is both divergent and accepted — inconsistent", div_trace));
        }
        // Events in divergence traces must be in alphabet.
        for ev in div_trace {
            if !alphabet_set.contains(ev.as_str()) {
                result.divergence_ok = false;
                result.violations.push(format!(
                    "Divergence: event '{}' in divergence trace {:?} is not in alphabet", ev, div_trace));
            }
        }
    }
    if rd.divergence_free && !rd.divergences.is_empty() {
        result.divergence_ok = false;
        result.violations.push(format!(
            "Divergence: process claims divergence_free but {} divergence trace(s) declared",
            rd.divergences.len()));
    }

    Ok(result)
}

// ── Process-algebra expansion ───────────────────────────────────────────────

/// Expand a `CspProcessSpec` into a `ReactiveDesign` by computing the
/// bounded trace set and refusal sets up to `trace_bound`.
///
/// The expansion is transition-based: for each visited process state we
/// compute its outgoing transitions once (see `proc_transitions`), so no
/// structural recursion over the term happens per step and recursive
/// definitions terminate at the trace bound.
pub fn expand_proc_spec(ps: &CspProcessSpec) -> anyhow::Result<ReactiveDesign> {
    let defs: HashMap<&str, &CspProc> =
        ps.defs.iter().map(|d| (d.name.as_str(), &d.proc)).collect();

    let start = match defs.get(ps.main.as_str()) {
        Some(p) => (*p).clone(),
        None => return Err(anyhow::anyhow!("main process '{}' not defined", ps.main)),
    };

    let alphabet_set: HashSet<&str> =
        ps.alphabet.iter().map(|e| e.name.as_str()).collect();
    let bound = ps.trace_bound.min(20);

    // Work item: (process state, trace so far, remaining tau budget).
    let mut work: Vec<(CspProc, Vec<String>, u8)> = vec![(start, vec![], 8)];
    let mut accept: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut refuse_set: HashSet<Vec<String>> = HashSet::new();
    let mut divergences: Vec<Vec<String>> = Vec::new();
    // Key = (structural key of process term, trace) — includes the full proc key
    // so that the same underlying event offered through different wrappers
    // (e.g. once hidden, once visible) is not incorrectly blocked.
    let mut seen: HashSet<(String, Vec<String>)> = HashSet::new();

    while let Some((proc, trace, tau_budget)) = work.pop() {
        // Use the full deep key so that wrapping in Hide doesn't collapse
        // different states to the same key.
        let key = (proc_deep_key(&proc, 4), trace.clone());
        if seen.contains(&key) {
            divergences.push(trace.clone());
            continue;
        }
        seen.insert(key);
        accept.insert(trace.clone());

        // STOP refuses every visible continuation of the current trace.
        if is_stop(&proc, &defs) {
            for ev in &alphabet_set {
                let mut r = trace.clone();
                r.push(ev.to_string());
                refuse_set.insert(r);
            }
        }

        if trace.len() >= bound {
            continue; // cut off at the trace bound
        }

        for tr in proc_transitions(&proc, &defs, &alphabet_set) {
            match tr.ev {
                Some(ev) => {
                    let mut ext = trace.clone();
                    ext.push(ev);
                    if ext.len() <= bound {
                        work.push((tr.next, ext, tau_budget));
                    }
                }
                None => {
                    // Hidden (τ) step: trace unchanged, consume tau budget.
                    if tau_budget > 0 {
                        work.push((tr.next, trace.clone(), tau_budget - 1));
                    } else {
                        // τ budget exhausted — unbounded hiding divergence.
                        divergences.push(trace.clone());
                    }
                }
            }
        }
    }

    Ok(ReactiveDesign {
        name: ps.name.clone(),
        alphabet: ps.alphabet.clone(),
        trace_bound: ps.trace_bound,
        accept: accept.into_iter().collect(),
        refuse: refuse_set.into_iter().collect(),
        deadlock_free: ps.deadlock_free,
        refusals: vec![],
        divergences,
        divergence_free: ps.divergence_free,
    })
}

fn proc_key(p: &CspProc) -> String {
    proc_deep_key(p, 1)
}

fn proc_deep_key(p: &CspProc, depth: u8) -> String {
    if depth == 0 { return "…".into(); }
    match p {
        CspProc::Stop             => "STOP".into(),
        CspProc::Skip             => "SKIP".into(),
        CspProc::Event { event, next } => {
            let n = next.as_ref().map(|b| proc_deep_key(b, depth - 1))
                        .unwrap_or_else(|| "SKIP".into());
            format!("{}->{}", event, n)
        }
        CspProc::ExtChoice(ps)    => {
            let inner: Vec<String> = ps.iter()
                .map(|b| proc_deep_key(b, depth - 1)).collect();
            format!("□({})", inner.join("|"))
        }
        CspProc::Seq(a, b)        =>
            format!("({};{})", proc_deep_key(a, depth - 1), proc_deep_key(b, depth - 1)),
        CspProc::Hide { inner, events } =>
            format!("({}\\{{{}}})", proc_deep_key(inner, depth - 1), events.join(",")),
        CspProc::Name(n)          => n.clone(),
    }
}

/// One outgoing transition of a process state: `ev = None` is a hidden τ step.
struct Trans {
    ev: Option<String>,
    next: CspProc,
}

fn wrap_hide(p: CspProc, hidden: &[String]) -> CspProc {
    if hidden.is_empty() { p }
    else { CspProc::Hide { inner: Box::new(p), events: hidden.to_vec() } }
}

fn is_stop(p: &CspProc, defs: &HashMap<&str, &CspProc>) -> bool {
    match p {
        CspProc::Stop => true,
        CspProc::Name(n) => defs.get(n.as_str()).map_or(false, |b| is_stop(b, defs)),
        CspProc::Hide { inner, .. } => is_stop(inner, defs),
        _ => false,
    }
}

/// Compute the outgoing transitions of `p` under hiding context `hidden`.
fn proc_transitions(
    p: &CspProc,
    defs: &HashMap<&str, &CspProc>,
    alphabet: &HashSet<&str>,
) -> Vec<Trans> {
    proc_transitions_h(p, &Vec::new(), defs, alphabet)
}

fn proc_transitions_h(
    p: &CspProc,
    hidden: &[String],
    defs: &HashMap<&str, &CspProc>,
    alphabet: &HashSet<&str>,
) -> Vec<Trans> {
    let hidden_set: HashSet<&str> = hidden.iter().map(|s| s.as_str()).collect();
    match p {
        CspProc::Stop | CspProc::Skip => vec![],

        CspProc::Event { event, next } => {
            let n = next.as_ref().map(|b| (**b).clone()).unwrap_or(CspProc::Skip);
            if hidden_set.contains(event.as_str()) {
                vec![Trans { ev: None, next: wrap_hide(n, hidden) }]
            } else if alphabet.contains(event.as_str()) {
                vec![Trans { ev: Some(event.clone()), next: wrap_hide(n, hidden) }]
            } else {
                vec![] // event outside the declared alphabet
            }
        }

        CspProc::ExtChoice(branches) => branches.iter()
            .flat_map(|b| proc_transitions_h(b, hidden, defs, alphabet))
            .collect(),

        CspProc::Seq(first, second) => {
            let mut out: Vec<Trans> = Vec::new();
            // Transitions of the first component inherit the continuation.
            for t in proc_transitions_h(first, hidden, defs, alphabet) {
                out.push(Trans {
                    ev: t.ev,
                    next: CspProc::Seq(Box::new(t.next), second.clone()),
                });
            }
            // If the first component can terminate, the second becomes enabled.
            if terminates(first, defs, 0) {
                out.extend(proc_transitions_h(second, hidden, defs, alphabet));
            }
            out
        }

        CspProc::Hide { inner, events } => {
            let mut merged: Vec<String> = hidden.to_vec();
            for e in events {
                if !merged.contains(e) { merged.push(e.clone()); }
            }
            proc_transitions_h(inner, &merged, defs, alphabet)
        }

        CspProc::Name(name) => match defs.get(name.as_str()) {
            Some(body) => proc_transitions_h(body, hidden, defs, alphabet),
            None => vec![], // unknown name behaves like STOP (no transitions)
        },
    }
}

/// Whether the term can terminate without performing any further visible event.
fn terminates(p: &CspProc, defs: &HashMap<&str, &CspProc>, depth: u8) -> bool {
    if depth > 8 { return false; } // recursion guard
    match p {
        CspProc::Skip => true,
        CspProc::Stop | CspProc::Event { .. } => false,
        CspProc::ExtChoice(ps) => ps.iter().any(|b| terminates(b, defs, depth + 1)),
        CspProc::Seq(a, b) =>
            terminates(a, defs, depth + 1) && terminates(b, defs, depth + 1),
        CspProc::Hide { inner, .. } => terminates(inner, defs, depth + 1),
        CspProc::Name(n) => defs.get(n.as_str())
            .map_or(false, |b| terminates(b, defs, depth + 1)),
    }
}

// ── Trace-inclusion refinement ──────────────────────────────────────────────

/// Check Q ⊑_T P (Q refines P under trace inclusion): every trace of Q
/// must also be a trace of P.
pub fn check_csp_refine(
    spec: &ReactiveDesign,
    imp: &ReactiveDesign,
) -> anyhow::Result<CspRefineResult> {
    let spec_traces: HashSet<&Vec<String>> = spec.accept.iter().collect();
    let mut violations: Vec<String> = Vec::new();

    for t in &imp.accept {
        if !spec_traces.contains(t) {
            violations.push(format!("Impl trace {:?} is not a trace of the spec", t));
            if violations.len() >= 5 { break; } // cap at 5 witnesses
        }
    }

    Ok(CspRefineResult {
        spec_name: spec.name.clone(),
        impl_name: imp.name.clone(),
        passed: violations.is_empty(),
        violations,
    })
}

// ── Convenience wrapper for CspProcessSpec ─────────────────────────────────

pub fn check_proc_spec(ps: &CspProcessSpec) -> anyhow::Result<CspFullResult> {
    let rd = expand_proc_spec(ps)?;
    check_reactive_full(&rd)
}

pub fn check_proc_spec_refine(
    spec: &CspProcessSpec,
    imp: &CspProcessSpec,
) -> anyhow::Result<CspRefineResult> {
    let spec_rd = expand_proc_spec(spec)?;
    let imp_rd  = expand_proc_spec(imp)?;
    check_csp_refine(&spec_rd, &imp_rd)
}

// ── Unit tests ──────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{CspEvent, CspStateRefusal, ReactiveDesign};

    fn ev(name: &str) -> CspEvent {
        CspEvent { name: name.into(), payload_ty: None }
    }

    fn rd_basic() -> ReactiveDesign {
        ReactiveDesign {
            name: "P".into(),
            alphabet: vec![ev("a"), ev("b")],
            trace_bound: 4,
            accept: vec![
                vec![],
                vec!["a".into()],
                vec!["a".into(), "b".into()],
            ],
            refuse: vec![],
            deadlock_free: false,
            refusals: vec![],
            divergences: vec![],
            divergence_free: true,
        }
    }

    #[test]
    fn test_r1_prefix_closure_pass() {
        let rd = rd_basic();
        let r = check_reactive_full(&rd).unwrap();
        assert!(r.r1_ok, "violations: {:?}", r.violations);
        assert!(r.passed());
    }

    #[test]
    fn test_r1_missing_prefix_fail() {
        let mut rd = rd_basic();
        // Remove [] from accept — R1 must fail.
        rd.accept.retain(|t| !t.is_empty());
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.r1_ok);
        assert!(r.violations.iter().any(|v| v.contains("R1")));
    }

    #[test]
    fn test_r1_prefix_in_refuse_fail() {
        let mut rd = rd_basic();
        rd.refuse.push(vec!["a".into()]);
        let r = check_reactive_full(&rd).unwrap();
        // The trace ["a","b"] has prefix ["a"] in refuse → R1 violated.
        assert!(!r.r1_ok);
    }

    #[test]
    fn test_r2_pass() {
        let rd = rd_basic();
        let r = check_reactive_full(&rd).unwrap();
        assert!(r.r2_ok, "violations: {:?}", r.violations);
    }

    #[test]
    fn test_r2_intermediate_refused_fail() {
        let mut rd = rd_basic();
        // Accept ["a","b","c"] but refuse ["a","b"] — R2 violated.
        rd.alphabet.push(ev("c"));
        rd.accept.push(vec!["a".into(), "b".into(), "c".into()]);
        // ["a","b"] is NOT in refuse yet, add it now.
        rd.refuse.push(vec!["a".into(), "b".into()]);
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.r2_ok, "should detect R2 violation");
        assert!(r.violations.iter().any(|v| v.contains("R2")));
    }

    #[test]
    fn test_r3min_empty_refused_fail() {
        let mut rd = rd_basic();
        rd.refuse.push(vec![]);
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.r3_ok);
        assert!(r.violations.iter().any(|v| v.contains("R3min")));
    }

    #[test]
    fn test_consistency_overlap_fail() {
        let mut rd = rd_basic();
        rd.refuse.push(vec!["a".into()]);
        // Now ["a"] is in both accept and refuse.
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.consistency_ok);
    }

    #[test]
    fn test_consistency_unknown_event_fail() {
        let mut rd = rd_basic();
        rd.accept.push(vec!["z".into()]);
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.consistency_ok);
        assert!(r.violations.iter().any(|v| v.contains("unknown event")));
    }

    #[test]
    fn test_deadlock_free_pass() {
        let mut rd = rd_basic();
        rd.deadlock_free = true;
        // Every trace has an extension: a→b is offered after []; b is offered after [a].
        // After [a,b] there is no extension declared — no refusals either, so not "all_refused".
        let r = check_reactive_full(&rd).unwrap();
        assert!(r.deadlock_ok, "violations: {:?}", r.violations);
    }

    #[test]
    fn test_deadlock_free_fail() {
        let rd = ReactiveDesign {
            name: "D".into(),
            alphabet: vec![ev("a")],
            trace_bound: 4,
            accept: vec![vec![], vec!["a".into()]],
            refuse: vec![vec!["a".into(), "a".into()]],  // only extension refused
            deadlock_free: true,
            refusals: vec![],
            divergences: vec![],
            divergence_free: true,
        };
        // After ["a"] every continuation ["a","a"] is refused → deadlock detected.
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.deadlock_ok);
        assert!(r.violations.iter().any(|v| v.contains("Deadlock")));
    }

    #[test]
    fn test_failures_bad_event_fail() {
        let mut rd = rd_basic();
        rd.refusals.push(CspStateRefusal {
            trace: vec![],
            refuses: vec!["z".into()], // unknown event
        });
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.failures_ok);
    }

    #[test]
    fn test_failures_non_accepted_trace_fail() {
        let mut rd = rd_basic();
        rd.refusals.push(CspStateRefusal {
            trace: vec!["b".into()], // not in accept
            refuses: vec!["a".into()],
        });
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.failures_ok);
    }

    #[test]
    fn test_divergence_inconsistent_fail() {
        let mut rd = rd_basic();
        rd.divergences.push(vec!["a".into()]); // also in accept
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.divergence_ok);
        assert!(r.violations.iter().any(|v| v.contains("Divergence")));
    }

    #[test]
    fn test_divergence_free_claim_fail() {
        let mut rd = rd_basic();
        rd.divergence_free = true;
        // Add a divergence trace that is NOT in accept.
        rd.accept.retain(|t| t != &vec!["a".to_string(), "b".to_string()]);
        rd.divergences.push(vec!["x".into()]); // unknown event but divergence check runs first
        // divergence_free = true but divergences is non-empty → fail
        let r = check_reactive_full(&rd).unwrap();
        assert!(!r.divergence_ok);
    }

    // ── Process algebra expansion tests ──────────────────────────────────────

    fn mk_spec(name: &str, defs: Vec<CspDef>, main: &str) -> CspProcessSpec {
        CspProcessSpec {
            name: name.into(),
            alphabet: vec![ev("a"), ev("b"), ev("c")],
            trace_bound: 5,
            defs,
            main: main.into(),
            deadlock_free: false,
            divergence_free: true,
        }
    }

    #[test]
    fn test_proc_expand_event_prefix() {
        // P = a → SKIP
        let ps = mk_spec("P", vec![CspDef {
            name: "P".into(),
            proc: CspProc::Event {
                event: "a".into(),
                next: None,
            },
        }], "P");
        let rd = expand_proc_spec(&ps).unwrap();
        let accept_set: HashSet<&Vec<String>> = rd.accept.iter().collect();
        assert!(accept_set.contains(&vec![]));
        assert!(accept_set.contains(&vec!["a".into()]));
        // c is not reachable
        assert!(!accept_set.contains(&vec!["c".into()]));
    }

    #[test]
    fn test_proc_expand_ext_choice() {
        // P = (a → SKIP) □ (b → SKIP)
        let ps = mk_spec("P", vec![CspDef {
            name: "P".into(),
            proc: CspProc::ExtChoice(vec![
                CspProc::Event { event: "a".into(), next: None },
                CspProc::Event { event: "b".into(), next: None },
            ]),
        }], "P");
        let rd = expand_proc_spec(&ps).unwrap();
        let accept_set: HashSet<&Vec<String>> = rd.accept.iter().collect();
        assert!(accept_set.contains(&vec!["a".into()]));
        assert!(accept_set.contains(&vec!["b".into()]));
    }

    #[test]
    fn test_proc_expand_seq() {
        // P = a → SKIP ; b → SKIP
        let ps = mk_spec("P", vec![CspDef {
            name: "P".into(),
            proc: CspProc::Seq(
                Box::new(CspProc::Event { event: "a".into(), next: None }),
                Box::new(CspProc::Event { event: "b".into(), next: None }),
            ),
        }], "P");
        let rd = expand_proc_spec(&ps).unwrap();
        let accept_set: HashSet<&Vec<String>> = rd.accept.iter().collect();
        // After SKIP(a), b should be reachable.
        assert!(accept_set.contains(&vec!["a".into(), "b".into()]));
    }

    #[test]
    fn test_proc_expand_hide() {
        // P = (a → b → SKIP) \\ {a}  — a is hidden, only b visible
        let inner = CspProc::Event {
            event: "a".into(),
            next: Some(Box::new(CspProc::Event { event: "b".into(), next: None })),
        };
        let ps = mk_spec("P", vec![CspDef {
            name: "P".into(),
            proc: CspProc::Hide {
                inner: Box::new(inner),
                events: vec!["a".into()],
            },
        }], "P");
        let rd = expand_proc_spec(&ps).unwrap();
        let accept_set: HashSet<&Vec<String>> = rd.accept.iter().collect();
        // Hidden 'a' — trace should be [b], not [a,b]
        assert!(accept_set.contains(&vec!["b".into()]));
        assert!(!accept_set.contains(&vec!["a".into(), "b".into()]));
    }

    #[test]
    fn test_proc_expand_name_recursion() {
        // P = a → P (bounded — expands a, aa, aaa, aaaa, aaaaa up to bound 5)
        let ps = mk_spec("P", vec![CspDef {
            name: "P".into(),
            proc: CspProc::Event {
                event: "a".into(),
                next: Some(Box::new(CspProc::Name("P".into()))),
            },
        }], "P");
        let rd = expand_proc_spec(&ps).unwrap();
        let accept_set: HashSet<&Vec<String>> = rd.accept.iter().collect();
        // Should have traces up to length 5
        for n in 0..=5usize {
            let t: Vec<String> = (0..n).map(|_| "a".to_string()).collect();
            assert!(accept_set.contains(&t), "missing trace of length {}", n);
        }
        // Should not exceed bound
        let t6: Vec<String> = (0..6).map(|_| "a".to_string()).collect();
        assert!(!accept_set.contains(&t6));
    }

    #[test]
    fn test_csp_refine_pass() {
        // spec: accepts [] and [a]; impl: accepts only [] — strict subset.
        let spec = ReactiveDesign {
            name: "Spec".into(),
            alphabet: vec![ev("a")],
            trace_bound: 4,
            accept: vec![vec![], vec!["a".into()]],
            refuse: vec![], deadlock_free: false,
            refusals: vec![], divergences: vec![], divergence_free: true,
        };
        let imp = ReactiveDesign {
            name: "Impl".into(),
            alphabet: vec![ev("a")],
            trace_bound: 4,
            accept: vec![vec![]],
            refuse: vec![], deadlock_free: false,
            refusals: vec![], divergences: vec![], divergence_free: true,
        };
        let r = check_csp_refine(&spec, &imp).unwrap();
        assert!(r.passed, "violations: {:?}", r.violations);
    }

    #[test]
    fn test_csp_refine_fail() {
        let spec = ReactiveDesign {
            name: "Spec".into(),
            alphabet: vec![ev("a"), ev("b")],
            trace_bound: 4,
            accept: vec![vec![], vec!["a".into()]],
            refuse: vec![], deadlock_free: false,
            refusals: vec![], divergences: vec![], divergence_free: true,
        };
        let imp = ReactiveDesign {
            name: "Impl".into(),
            alphabet: vec![ev("a"), ev("b")],
            trace_bound: 4,
            // Impl also accepts [b] which is NOT in spec.
            accept: vec![vec![], vec!["a".into()], vec!["b".into()]],
            refuse: vec![], deadlock_free: false,
            refusals: vec![], divergences: vec![], divergence_free: true,
        };
        let r = check_csp_refine(&spec, &imp).unwrap();
        assert!(!r.passed);
        assert!(r.violations.iter().any(|v| v.contains("b")));
    }
}

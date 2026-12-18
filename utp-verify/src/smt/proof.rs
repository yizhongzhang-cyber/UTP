/// Phase 2: Z3 proof capture and Farkas extraction.
///
/// `--proof-out` re-runs each verification obligation with
/// `(set-option :produce-proofs true)` and `(get-proof)`, captures the raw
/// proof term, and appends a structural summary: counts of each proof rule
/// and any `th-lemma arith farkas` coefficient runs found in the term.
///
/// Facts established by probe (Z3 5.5.0, 2026-12-18):
/// - this build rejects `(set-option :proof-format-mode ...)`;
/// - the transfer obligation's proof contains NO farkas lemma: the
///   contradiction closes by pure logical rules (asserted / and-elim /
///   rewrite / monotonicity / trans / mp / unit-resolution);
/// - hence Farkas extraction is best-effort: it fires only when Z3 actually
///   used a linear-arithmetic lemma; proof capture always fires.

use crate::ir::{Design, Pred};
use anyhow::Result;

use super::{closure_with, declare_typed, design_closure_vars, enc_pred, subst_primed, SmtChecker, Ty};

const RULES: &[&str] = &[
    "asserted", "and-elim", "rewrite", "monotonicity", "trans", "mp",
    "unit-resolution", "th-lemma", "farkas", "quant-inst", "symmetry",
];

pub struct ProofSummary {
    pub rule_counts: Vec<(String, usize)>,
    pub farkas_runs: Vec<Vec<String>>,
    pub raw_chars: usize,
}

/// Tokenise the proof term and count rule occurrences.
/// Splits on whitespace and parentheses so `(th-lemma` / `farkas)` both yield
/// clean tokens.
pub fn summarize(raw: &str) -> ProofSummary {
    let toks: Vec<&str> = raw
        .split(|c: char| c.is_whitespace() || c == '(' || c == ')' || c == '\'')
        .filter(|t| !t.is_empty())
        .collect();

    let mut rule_counts = Vec::new();
    for rule in RULES {
        let n = toks.iter().filter(|t| **t == *rule).count();
        if n > 0 {
            rule_counts.push((rule.to_string(), n));
        }
    }

    // Farkas coefficient runs: tokens following a `farkas` token while they
    // still look like rationals (digits, '/', '-', '.').
    let looks_numeric = |t: &str| {
        !t.is_empty()
            && t.chars().all(|c| c.is_ascii_digit() || c == '/' || c == '-' || c == '.')
            && t.chars().any(|c| c.is_ascii_digit())
    };
    let mut farkas_runs = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if toks[i] == "farkas" {
            let mut run = Vec::new();
            let mut j = i + 1;
            while j < toks.len() && looks_numeric(toks[j]) {
                run.push(toks[j].to_string());
                j += 1;
            }
            if !run.is_empty() {
                farkas_runs.push(run);
            }
            i = j;
        } else {
            i += 1;
        }
    }

    ProofSummary { rule_counts, farkas_runs, raw_chars: raw.chars().count() }
}

/// Extract the proof body: everything from the first `(proof` to the end,
/// with the outer `((proof` / `))` wrapper stripped for readability.
fn proof_body(out: &str) -> String {
    match out.find("(proof") {
        Some(start) => {
            let body = &out[start..];
            body.trim_end().trim_end_matches(')').trim_start_matches("((proof").trim().to_string()
        }
        None => String::new(),
    }
}

fn status_of(out: &str) -> &'static str {
    out.lines().map(|l| l.trim()).find(|l| {
        *l == "unsat" || *l == "sat" || *l == "unknown"
    }).map(|l| match l { "unsat" => "unsat", "sat" => "sat", _ => "unknown" }).unwrap_or("no-status")
}

/// Render one obligation's proof section.
fn render_section(title: &str, obligation: &str, out: &str) -> String {
    let mut s = String::new();
    s.push_str(&format!("=== {} — {} ===\n", title, obligation));
    s.push_str(&format!("status: {}\n", status_of(out)));
    let body = proof_body(out);
    if body.is_empty() {
        s.push_str("proof: (none produced — status was not unsat)\n");
    } else {
        let summary = summarize(&body);
        s.push_str(&format!("summary: {} chars, rules: ", summary.raw_chars));
        if summary.rule_counts.is_empty() {
            s.push_str("(none recognised)");
        } else {
            let parts: Vec<String> = summary.rule_counts.iter()
                .map(|(r, n)| format!("{}×{}", r, n)).collect();
            s.push_str(&parts.join(", "));
        }
        s.push('\n');
        if summary.farkas_runs.is_empty() {
            s.push_str("farkas: none in this proof (pure logical rules closed the goal)\n");
        } else {
            for run in &summary.farkas_runs {
                s.push_str(&format!("farkas coefficients: [{}]\n", run.join(" ")));
            }
        }
        s.push_str("proof term:\n");
        s.push_str(&body);
        s.push('\n');
    }
    s.push('\n');
    s
}

fn file_header(ts: &str, title: &str) -> String {
    format!(
        "-- utp-verify proof capture (Phase 2)\n\
         -- Subject : {title}\n\
         -- Captured: {ts}\n\
         -- Solver  : Z3 produce-proofs mode, raw SMT-LIB proof term\n\
         --\n\
         -- Each section below is one obligation. The `summary` line counts\n\
         -- proof-rule occurrences; farkas coefficient runs appear when Z3\n\
         -- used a linear-arithmetic lemma (see module docs in smt/proof.rs).\n\n"
    )
}

fn run_script(z3: &str, script: &str) -> Result<String> {
    let checker = SmtChecker { z3: z3.to_string() };
    checker.run(script)
}

/// Capture proofs for every obligation behind `check_design`.
pub fn capture_check(z3: &str, d: &Design, ts: &str) -> Result<String> {
    let mut out = file_header(ts, &format!("check {}", d.name));

    let vars = design_closure_vars(d);
    let mut s = String::from("(set-option :produce-proofs true)\n");
    declare_typed(&mut s, &vars);
    s.push_str(&format!("(assert {})\n", enc_pred(&d.pre)?));
    s.push_str(&format!("(assert {})\n", enc_pred(&d.post)?));
    if d.invariants.is_empty() {
        s.push_str("(check-sat)\n");
    } else {
        let viol: Vec<String> = d.invariants.iter()
            .map(|i| Ok(format!("(not {})", enc_pred(i)?)))
            .collect::<Result<Vec<_>>>()?;
        s.push_str(&format!("(assert (or {}))\n", viol.join(" ")));
        s.push_str("(check-sat)\n(get-proof)\n");
    }
    let raw = run_script(z3, &s)?;
    out.push_str(&render_section(&d.name, "invariant preservation (pre ∧ post ∧ ¬inv unsat)", &raw));
    Ok(out)
}

/// Capture proofs for every obligation behind `check_refinement`:
/// pre-weakening, framed post-strengthening, safety, and invariants.
pub fn capture_refinement(z3: &str, spec: &Design, imp: &Design, ts: &str) -> Result<String> {
    use std::collections::HashMap;

    let mut out = file_header(ts, &format!("refine {} ⊑ {}", imp.name, spec.name));

    if spec.returns.len() != imp.returns.len() {
        return Err(anyhow::anyhow!(
            "spec has {} return(s) but impl has {} — cannot align post-state variables",
            spec.returns.len(), imp.returns.len()
        ));
    }
    let mut ret_map: HashMap<String, String> = HashMap::new();
    for (s, i) in spec.returns.iter().zip(imp.returns.iter()) {
        if s.name != i.name {
            ret_map.insert(i.name.clone(), s.name.clone());
        }
    }
    let imp_post = subst_primed(&imp.post, &ret_map);

    let mut seeds: Vec<(String, Ty)> = design_closure_vars(spec);
    for (n, ty) in design_closure_vars(imp) {
        if !seeds.iter().any(|(k, _)| k == &n) { seeds.push((n, ty)); }
    }
    let typed_vars = closure_with(
        &[&spec.pre, &spec.post, &imp.pre, &imp_post],
        seeds,
    );

    // One unsat script per obligation; each ends with (get-proof).
    let mut run_obligation = |title: &str, obligation: &str,
                              conj: Vec<&Pred>, neg: &Pred| -> Result<()> {
        let mut s = String::from("(set-option :produce-proofs true)\n");
        declare_typed(&mut s, &typed_vars);
        let parts: Vec<String> = conj.iter()
            .map(|p| enc_pred(p)).collect::<Result<Vec<_>>>()?;
        if parts.len() == 1 {
            s.push_str(&format!("(assert {})\n", parts[0]));
        } else if !parts.is_empty() {
            s.push_str(&format!("(assert (and {}))\n", parts.join(" ")));
        }
        s.push_str(&format!("(assert (not {}))\n", enc_pred(neg)?));
        s.push_str("(check-sat)\n(get-proof)\n");
        let raw = run_script(z3, &s)?;
        out.push_str(&render_section(title, obligation, &raw));
        Ok(())
    };

    run_obligation(
        &format!("{} pre-weakening", imp.name),
        "spec.pre ∧ ¬imp.pre unsat",
        vec![&spec.pre], &imp.pre,
    )?;
    let framed_post = Pred::And(vec![spec.pre.clone(), imp_post.clone()]);
    run_obligation(
        &format!("{} post-strengthening", imp.name),
        "spec.pre ∧ imp.post ∧ ¬spec.post unsat",
        vec![&framed_post], &spec.post,
    )?;
    let own_framed = Pred::And(vec![imp.pre.clone(), imp_post.clone()]);
    run_obligation(
        &format!("{} safety", imp.name),
        "imp.pre ∧ imp.post ∧ ¬spec.post unsat",
        vec![&own_framed.clone()], &spec.post,
    )?;
    if !spec.invariants.is_empty() {
        let inv_conj = Pred::And(spec.invariants.clone());
        run_obligation(
            &format!("{} invariants", imp.name),
            "imp.pre ∧ imp.post ∧ ¬(spec invariants) unsat",
            vec![&own_framed], &inv_conj,
        )?;
    }
    Ok(out)
}

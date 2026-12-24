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
use std::collections::{BTreeSet, HashMap};

use super::{closure_with, declare_typed, design_closure_vars, enc_pred, subst_primed, SmtChecker, Ty};
use crate::ir::StructDef;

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
/// Result of a proof-capture run: the human-readable capture file content,
/// plus the raw Z3 output per obligation (title, raw) for downstream
/// certificate extraction.
pub struct CaptureOutput {
    pub rendered: String,
    pub raw_parts: Vec<(String, String)>,
}

/// Follow let-binding references through `env` until a non-atom (or
/// unbound atom) is reached. Bounded to keep malformed input from looping.
fn deref_sexp<'a>(s: &'a Sexp, env: &'a HashMap<String, Sexp>) -> &'a Sexp {
    let mut cur = s;
    for _ in 0..64 {
        match cur {
            Sexp::Atom(name) => match env.get(name) {
                Some(bound) => cur = bound,
                None => break,
            },
            _ => break,
        }
    }
    cur
}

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
pub fn capture_check(z3: &str, d: &Design, ts: &str) -> Result<CaptureOutput> {
    let mut out = file_header(ts, &format!("check {}", d.name));
    let mut raws: Vec<(String, String)> = Vec::new();

    let vars = design_closure_vars(d);
    let mut s = String::from("(set-option :produce-proofs true)\n");
    declare_typed(&mut s, &vars, &[] as &[StructDef])?;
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
    raws.push((format!("{} check", d.name), raw.clone()));
    out.push_str(&render_section(&d.name, "invariant preservation (pre ∧ post ∧ ¬inv unsat)", &raw));
    Ok(CaptureOutput { rendered: out, raw_parts: raws })
}

/// Capture proofs for every obligation behind `check_refinement`:
/// pre-weakening, framed post-strengthening, safety, and invariants.
pub fn capture_refinement(z3: &str, spec: &Design, imp: &Design, ts: &str) -> Result<CaptureOutput> {
    use std::collections::HashMap;

    let mut out = file_header(ts, &format!("refine {} ⊑ {}", imp.name, spec.name));
    let mut raws: Vec<(String, String)> = Vec::new();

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
        declare_typed(&mut s, &typed_vars, &[] as &[StructDef])?;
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
        raws.push((title.to_string(), raw.clone()));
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
    Ok(CaptureOutput { rendered: out, raw_parts: raws })
}

// ---------------------------------------------------------------------------
// Phase 3a: Farkas instance extraction → auto-generated Lean theorems
//
// Parses the captured Z3 proof term (S-expression), resolves its let-bound
// linear forms, and for every `((_ th-lemma arith farkas …) hyp … false)`
// instance emits a standalone Lean 4 theorem:
//     theorem <prefix>_farkas_<n> (vars : Int) (hyps) : False := by omega
// where the hypotheses are the lemma's own premise literals, expanded to
// canonical variable names. This replaces the hand-written instance in
// lean/UtpCert.lean with per-capture generated ones.
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

/// Parse every balanced top-level form in `text`; stray atoms are skipped.
fn parse_sexps(text: &str) -> Vec<Sexp> {
    let mut stack: Vec<Vec<Sexp>> = vec![vec![]];
    let mut atom = String::new();
    let mut forms = Vec::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '(' | '[' => {
                if !atom.is_empty() { stack.last_mut().unwrap().push(Sexp::Atom(std::mem::take(&mut atom))); }
                stack.push(vec![]);
            }
            ')' | ']' => {
                if !atom.is_empty() { stack.last_mut().unwrap().push(Sexp::Atom(std::mem::take(&mut atom))); }
                if let Some(done) = stack.pop() {
                    let node = Sexp::List(done);
                    match stack.last_mut() {
                        Some(parent) => parent.push(node),
                        None => forms.push(node),
                    }
                }
            }
            c if c.is_whitespace() => {
                if !atom.is_empty() { stack.last_mut().unwrap().push(Sexp::Atom(std::mem::take(&mut atom))); }
            }
            c => atom.push(c),
        }
    }
    if !atom.is_empty() { stack.last_mut().unwrap().push(Sexp::Atom(atom)); }
    // Flatten: any completed top-level lists collected on the base frame.
    let base = stack.pop().unwrap_or_default();
    for f in base { forms.push(f); }
    forms
}

impl Sexp {
    fn as_atom(&self) -> Option<&str> {
        match self { Sexp::Atom(s) => Some(s), _ => None }
    }
    fn as_list(&self) -> Option<&[Sexp]> {
        match self { Sexp::List(v) => Some(v), _ => None }
    }
    fn head_atom(&self) -> Option<&str> {
        self.as_list().and_then(|cs| cs.first()).and_then(|c| c.as_atom())
    }
}

/// Collect every let-binding name → raw bound expression, document order.
fn collect_lets(sexp: &Sexp, env: &mut HashMap<String, Sexp>) {
    let Some(children) = sexp.as_list() else { return };
    if sexp.head_atom() == Some("let") {
        if let Some(bindings) = children.get(1).and_then(|b| b.as_list()) {
            for pair in bindings {
                if let Some(pv) = pair.as_list() {
                    if pv.len() == 2 {
                        if let (Some(name), expr) = (pv[0].as_atom(), &pv[1]) {
                            env.insert(name.to_string(), expr.clone());
                        }
                    }
                }
            }
        }
    }
    for c in children { collect_lets(c, env); }
}

/// Linear form: coefficients over canonical variables + constant.
type Lin = (BTreeSet<(String, i128)>, i128);

fn add_lin(a: &mut Lin, b: &Lin, mult: i128) {
    for (name, c) in &b.0 {
        merge_coeff(&mut a.0, name, c * mult);
    }
    a.1 += b.1 * mult;
}

fn merge_coeff(set: &mut BTreeSet<(String, i128)>, name: &str, delta: i128) {
    // BTreeSet of pairs cannot merge in place portably; rebuild entry.
    let existing = set.iter().find(|(n, _)| n == name).map(|(_, c)| *c).unwrap_or(0);
    let total = existing + delta;
    set.retain(|(n, _)| n != name);
    if total != 0 {
        set.insert((name.to_string(), total));
    }
}

/// Resolve an expression to a linear form over canonical variables.
/// `?xN` bindings are expanded through `env`; numeric atoms are constants;
/// bare symbols are variables. Non-linear products yield None.
fn lin_of(sexp: &Sexp, env: &HashMap<String, Sexp>, depth: u32) -> Option<Lin> {
    if depth > 64 { return None; }
    let empty = (BTreeSet::new(), 0i128);
    match sexp {
        Sexp::Atom(s) => {
            if let Ok(k) = s.parse::<i128>() {
                return Some((BTreeSet::new(), k));
            }
            if let Some(bound) = env.get(s) {
                return lin_of(bound, env, depth + 1);
            }
            // canonical variable (e.g. to_balance, amount, new_from_post)
            let mut set = BTreeSet::new();
            set.insert((s.clone(), 1));
            Some((set, 0))
        }
        Sexp::List(children) => {
            let head = children.first().and_then(|c| c.as_atom())?;
            match head {
                "+" | "-" => {
                    let mut acc = empty;
                    for (i, c) in children.iter().skip(1).enumerate() {
                        let mult: i128 = if head == "+" { 1 }
                            else if children.len() == 2 { -1 } // unary minus
                            else if i == 0 { 1 } else { -1 };
                        add_lin(&mut acc, &lin_of(c, env, depth + 1)?, mult);
                    }
                    Some(acc)
                }
                "*" => {
                    let mut total_const: i128 = 1;
                    let mut var_part: Option<Lin> = None;
                    for c in children.iter().skip(1) {
                        let l = lin_of(c, env, depth + 1)?;
                        if l.0.is_empty() {
                            total_const *= l.1;
                        } else if var_part.is_none() {
                            var_part = Some(l);
                        } else {
                            return None; // non-linear
                        }
                    }
                    match var_part {
                        None => Some((BTreeSet::new(), total_const)),
                        Some(mut l) => {
                            let scaled: Vec<(String, i128)> = l.0.iter()
                                .map(|(n, c)| (n.clone(), c * total_const)).collect();
                            let cst = l.1 * total_const;
                            l.0 = scaled.into_iter().collect();
                            Some((l.0, cst))
                        }
                    }
                }
                _ => None,
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum RowOp { Ge, Le, Eq, Gt, Lt, Ne }

impl RowOp {
    fn lean(&self) -> &'static str {
        match self { RowOp::Ge => "≥", RowOp::Le => "≤", RowOp::Eq => "=",
                     RowOp::Gt => ">", RowOp::Lt => "<", RowOp::Ne => "≠" }
    }
    fn negate(&self) -> (RowOp, i128) {
        // Returns (flipped op, rhs adjustment) for integer soundness.
        match self {
            RowOp::Ge => (RowOp::Le, -1), // ¬(a ≥ b) ⇔ a ≤ b-1
            RowOp::Le => (RowOp::Ge, 1), // ¬(a ≤ b) ⇔ a ≥ b+1
            RowOp::Eq => (RowOp::Ne, 0),
            RowOp::Ne => (RowOp::Eq, 0),
            RowOp::Gt => (RowOp::Le, 0), // ¬(a > b) ⇔ a ≤ b
            RowOp::Lt => (RowOp::Ge, 0), // ¬(a < b) ⇔ a ≥ b
        }
    }
}

pub struct FarkasRow {
    pub coeffs: Vec<(String, i128)>,
    pub op: RowOp,
    pub rhs: i128,
}

/// Parse one literal (comparison, or negation thereof) into a row.
fn row_of_literal(lit: &Sexp, env: &HashMap<String, Sexp>) -> Option<FarkasRow> {
    let lit = deref_sexp(lit, env);
    let (inner, negated) = match lit.head_atom() {
        Some("not") => (deref_sexp(lit.as_list()?.get(1)?, env), true),
        _ => (lit, false),
    };
    let cs = inner.as_list()?;
    let op_atom = cs.first()?.as_atom()?;
    let op = match op_atom {
        ">=" => RowOp::Ge, "<=" => RowOp::Le, "=" => RowOp::Eq,
        ">" => RowOp::Gt, "<" => RowOp::Lt, _ => return None,
    };
    let lhs = lin_of(&cs[1], env, 0)?;
    let rhs_atom = cs[2].as_atom()?;
    let rhs: i128 = rhs_atom.parse().ok()?;
    let (op, adj) = if negated { op.negate() } else { (op, 0) };
    let coeffs: Vec<(String, i128)> = lhs.0.iter()
        .map(|(n, c)| (n.clone(), *c)).collect();
    Some(FarkasRow { coeffs, op, rhs: rhs + adj })
}

/// The formula a proof term proves: descend through mp/unit-resolution/
/// and-elim/asserted chains to the final literal, resolving `$xN` atoms.
fn proved_formula(term: &Sexp, env: &HashMap<String, Sexp>) -> Option<Sexp> {
    match term {
        Sexp::Atom(s) => env.get(s).cloned().or(Some(term.clone())),
        Sexp::List(cs) => {
            let head = cs.first().and_then(|c| c.as_atom())?;
            match head {
                "mp" | "unit-resolution" | "and-elim" | "asserted" | "proof"
                    | "trans" | "monotonicity" | "rewrite" | "symmetry" => {
                    let last = cs.last()?;
                    proved_formula(last, env)
                }
                _ => Some(term.clone()),
            }
        }
    }
}

/// Find every farkas th-lemma instance in the parsed proof forms.
fn find_farkas_lemmas(forms: &[Sexp]) -> Vec<&Sexp> {
    fn walk<'a>(s: &'a Sexp, acc: &mut Vec<&'a Sexp>) {
        if let Some(cs) = s.as_list() {
            if let Some(first) = cs.first() {
                if let Some(fcs) = first.as_list() {
                    let has = fcs.iter().any(|c| c.as_atom() == Some("th-lemma"))
                        && fcs.iter().any(|c| c.as_atom() == Some("farkas"));
                    if has { acc.push(s); }
                }
            }
            for c in cs { walk(c, acc); }
        }
    }
    let mut acc = Vec::new();
    for f in forms { walk(f, &mut acc); }
    acc
}

fn parse_coeffs(header: &[Sexp]) -> Option<Vec<i64>> {
    // header atoms: "_", "th-lemma", "arith", "farkas", coeffs…
    let start = header.iter().position(|c| c.as_atom() == Some("farkas"))? + 1;
    let mut coeffs = Vec::new();
    for c in &header[start..] {
        let a = c.as_atom()?;
        let int_part = a.split('/').next()?;
        coeffs.push(int_part.parse::<i64>().ok()?);
    }
    if coeffs.is_empty() { None } else { Some(coeffs) }
}

/// Render a row's left side as a Lean arithmetic expression.
fn render_lhs(coeffs: &[(String, i128)]) -> String {
    let mut parts = Vec::new();
    for (name, c) in coeffs {
        match *c {
            1 => parts.push(name.clone()),
            -1 => parts.push(format!("-{}", name)),
            k if k > 0 => parts.push(format!("({} * {})", k, name)),
            k => parts.push(format!("({} * {})", k, name)),
        }
    }
    if parts.is_empty() { "0".into() } else { parts.join(" + ") }
}

fn render_int(k: i128) -> String {
    if k < 0 { format!("({} : Int)", k) } else { k.to_string() }
}

/// Emit one Lean theorem per farkas instance found in a raw Z3 output.
/// Returns "" when the proof contains no farkas lemma.
pub fn farkas_theorems(raw_z3_out: &str, prefix: &str) -> String {
    let forms = parse_sexps(raw_z3_out);
    let mut env: HashMap<String, Sexp> = HashMap::new();
    for f in &forms { collect_lets(f, &mut env); }
    let lemmas = find_farkas_lemmas(&forms);
    let mut out = String::new();
    for (idx, lemma) in lemmas.iter().enumerate() {
        let cs = match lemma.as_list() { Some(c) => c, None => continue };
        let header = match cs.first().and_then(|h| h.as_list()) { Some(h) => h, None => continue };
        let coeffs = match parse_coeffs(header) { Some(c) => c, None => continue };
        // Hypotheses: children after the header, excluding the trailing `false`.
        let mut rows: Vec<FarkasRow> = Vec::new();
        let mut ok = true;
        for hyp in &cs[1..] {
            if hyp.as_atom() == Some("false") { continue; }
            let lit = match proved_formula(hyp, &env) {
                Some(l) => l, None => { ok = false; break; }
            };
            match row_of_literal(&lit, &env) {
                Some(r) => rows.push(r),
                None => { ok = false; break; }
            }
        }
        if !ok || rows.is_empty() { continue; }
        // Variable universe across rows.
        let mut vars: BTreeSet<String> = BTreeSet::new();
        for r in &rows { for (n, _) in &r.coeffs { vars.insert(n.clone()); } }
        let var_list: Vec<String> = vars.iter().cloned().collect();
        let hyps: Vec<String> = rows.iter().map(|r| {
            format!("({} {} {})", render_lhs(&r.coeffs), r.op.lean(), render_int(r.rhs))
        }).collect();
        out.push_str(&format!(
            "/-- Auto-generated farkas certificate instance (coeffs [{}]).\n    \
             Hypotheses are the Z3 lemma's own premise literals; omega closes. -/\n",
            coeffs.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(" ")
        ));
        out.push_str(&format!(
            "theorem {}_farkas_{} ({} : Int)\n    {}\n    : False := by\n  omega\n\n",
            prefix, idx,
            var_list.join(" "),
            hyps.iter().enumerate()
                .map(|(i, h)| format!("(h{} : {})", i, h))
                .collect::<Vec<_>>().join("\n    "),
        ));
    }
    out
}

/// Compose the full Lean file for a set of obligation outputs.
pub fn farkas_lean_file(parts: &[(String, String)], ts: &str) -> String {
    let mut out = String::from(
        "-- Auto-generated by utp-verify --farkas-out (Phase 3a)\n\
         -- One theorem per Z3 `th-lemma arith farkas` instance found in the\n\
         -- captured proofs. Check: lean <file> → exit 0.\n\n\
         set_option linter.unusedVariables false\n\n"
    );
    let _ = ts;
    let mut count = 0usize;
    for (title, raw) in parts {
        let prefix: String = title.chars()
            .map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' }).collect();
        let body = farkas_theorems(raw, &prefix);
        if body.is_empty() { continue; }
        out.push_str(&format!("-- obligation: {}\n", title));
        out.push_str(&body);
        count += 1;
    }
    if count == 0 {
        out.push_str("-- no farkas instances in these proofs (pure logical refutations)\n");
    }
    out
}

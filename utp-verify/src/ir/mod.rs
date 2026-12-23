/// UTP Predicate IR
/// Programs and specifications are uniformly represented as predicates
/// over observation variables (pre-state x, post-state x')

#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Ty {
    Int,
    Bool,
    Float,
    Str,
    List(Box<Ty>),
    Option(Box<Ty>),
    /// Fixed-width wrapping integer (two's complement), width in bits.
    /// Encoded as a bitvector of the given width; arithmetic wraps.
    WInt { width: u8 },
    /// Tuple of multiple types; flattened to one SMT constant per component.
    Tuple { fields: Vec<Ty> },
    /// Result type: Ok(ok-type) or Err(err-type); flattened to __ok (Bool) + __val (ok-sort).
    ResultT { ok: Box<Ty>, err: Box<Ty> },
    /// Map from key type to value type; encoded as a Z3 Array sort.
    /// Serialises as {"MapT":{"key":..., "val":...}}.
    MapT { key: Box<Ty>, val: Box<Ty> },
    /// Set of elements; encoded as a Z3 Array sort (Array elem Bool).
    /// Serialises as {"SetT":{"elem":...}}.
    SetT { elem: Box<Ty> },
    /// Named enumeration type; encoded as Int with named integer constants.
    /// Serialises as {"EnumT":{"name":"Status"}}.
    EnumT { name: String },
    /// Named record type; flattened to one SMT constant per field.
    /// Serialises as {"StructT":{"name":"Account"}}.
    StructT { name: String },
    /// Single character; encoded as a Z3 String of length 1.
    Char,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
}

/// Named enumeration: variants are encoded as integer constants (index = value).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct EnumDef {
    pub name: String,
    pub variants: Vec<String>,
}

/// Named record type: each field is a typed, named component.
/// Variables of this type are flattened to one SMT constant per field.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<Var>,
}

/// A single refinement predicate in the UTP sense:
/// relates pre-state variables to post-state (primed) variables.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum Pred {
    /// Atomic comparison: expr op expr
    Cmp { lhs: Expr, op: CmpOp, rhs: Expr },
    /// Logical connectives
    And(Vec<Pred>),
    Or(Vec<Pred>),
    Not(Box<Pred>),
    Implies(Box<Pred>, Box<Pred>),
    /// Always true / false
    True,
    False,
    /// str.contains haystack needle
    StrContains { haystack: Box<Expr>, needle: Box<Expr> },
    /// str.prefixof prefix s  (prefix is a prefix of s)
    StrPrefix { prefix: Box<Expr>, s: Box<Expr> },
    /// str.suffixof suffix s  (suffix is a suffix of s)
    StrSuffix { suffix: Box<Expr>, s: Box<Expr> },
    /// seq.contains seq (seq.unit elem) — elem appears in List
    SeqContains { seq: Box<Expr>, elem: Box<Expr> },
    /// ∀ var ∈ [0..bound): body  (bounded universal quantifier, expanded at encode time)
    ForAll { var: String, bound: Box<Expr>, body: Box<Pred> },
    /// ∃ var ∈ [0..bound): body  (bounded existential quantifier, expanded at encode time)
    Exists { var: String, bound: Box<Expr>, body: Box<Pred> },
    /// Option presence: variable holds a Some value
    IsSome { opt: Box<Expr> },
    /// Option absence: variable holds None
    IsNone { opt: Box<Expr> },
    /// Result success: variable holds an Ok value
    IsOk { res: Box<Expr> },
    /// Result failure: variable holds an Err value
    IsErr { res: Box<Expr> },
    /// Map membership check: Z3 arrays are total, so "has key" is encoded as
    /// (distinct (select map key) sentinel).  The sentinel is a user-supplied
    /// value that conventionally means "absent" (e.g. 0 for Int-valued maps).
    ///
    /// When `bound` is Some(n), the check is expanded at encode time into a
    /// finite disjunction over keys [0..n):
    ///   (or (and (= key 0) (distinct (select map 0) sentinel)) ... )
    /// This eliminates both any Z3 quantifier and the unbounded Array theory
    /// path, giving fully ground SMT for small key domains.
    ///
    /// Serialises as {"MapHasKey":{"map":...,"key":...,"sentinel":...,"bound":<Expr>?}}.
    MapHasKey { map: Box<Expr>, key: Box<Expr>, sentinel: Box<Expr>, #[serde(default)] bound: Option<Box<Expr>> },
    /// Set membership: (select set elem) == true in the (Array elem Bool) encoding.
    SetContains { set: Box<Expr>, elem: Box<Expr> },
    /// Set subset: requires universal quantification over the domain and is
    /// not expressible without quantifiers in SMT-LIB2 for unbounded domains.
    /// When `bound` is Some(n), expanded at encode time into a finite
    /// conjunction over elements [0..n): sub[i] → sup[i] for each i.
    /// Serialises as {"SetSubset":{"sub":...,"sup":...,"bound":<Expr>?}}.
    SetSubset { sub: Box<Expr>, sup: Box<Expr>, #[serde(default)] bound: Option<Box<Expr>> },
    /// Map empty check: every key maps to the sentinel value.
    /// Unbounded: (forall ((__k Int)) (= (select map __k) sentinel)).
    /// Bounded (bound = n): expanded to (= (select map i) sentinel) for each i ∈ [0..n).
    /// Serialises as {"MapEmpty":{"map":...,"sentinel":...,"bound":<Expr>?}}.
    MapEmpty { map: Box<Expr>, sentinel: Box<Expr>, #[serde(default)] bound: Option<Box<Expr>> },
    /// Universal predicate over all present map entries.
    /// Unbounded: ∀k: map[k] ≠ sentinel → body.
    /// Bounded (bound = n): expanded conjunction over keys [0..n) — no SMT
    /// quantifier is emitted, sidestepping Z3 quantifier instability entirely.
    /// Serialises as {"MapForAll":{"map":...,"key_var":"k","sentinel":...,"body":...,"bound":<Expr>?}}.
    MapForAll { map: Box<Expr>, key_var: String, sentinel: Box<Expr>, body: Box<Pred>, #[serde(default)] bound: Option<Box<Expr>> },
    /// Set empty check: no element is in the set.
    /// Bounded form expands to (not (select set i)) for each i ∈ [0..bound).
    /// Serialises as {"SetEmpty":{"set":...,"bound":<Expr>?}}.
    SetEmpty { set: Box<Expr>, #[serde(default)] bound: Option<Box<Expr>> },
    /// Existential predicate over map entries.
    /// Bounded form expands to a finite disjunction over keys [0..bound).
    /// Serialises as {"MapExists":{"map":...,"key_var":"k","sentinel":...,"body":...,"bound":<Expr>?}}.
    MapExists { map: Box<Expr>, key_var: String, sentinel: Box<Expr>, body: Box<Pred>, #[serde(default)] bound: Option<Box<Expr>> },
    /// Existential predicate over set members.
    /// Bounded form expands to a finite disjunction over elements [0..bound).
    /// Serialises as {"SetExists":{"set":...,"elem_var":"k","body":...,"bound":<Expr>?}}.
    SetExists { set: Box<Expr>, elem_var: String, body: Box<Pred>, #[serde(default)] bound: Option<Box<Expr>> },
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum CmpOp {
    Eq, Ne, Lt, Le, Gt, Ge,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum Expr {
    Var(String),       // pre-state variable
    PrimedVar(String), // post-state variable (x')
    IntLit(i64),
    /// Arbitrary-precision integer literal, carried as a decimal string.
    /// SMT-LIB2 integer literals are unbounded, so the value passes straight
    /// through to Z3; this exists so specs like uint256 bounds (2^256-1)
    /// survive Rust's i64 parsing limit.
    /// Serialises as {"BigLit":"115792089237316195423570985008687907853269984665640564039457584007913129639935"}.
    BigLit(String),
    FloatLit(f64),
    BoolLit(bool),
    /// String literal: "hello"
    StrLit(String),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Mod(Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    /// Absolute value: |e| — works for both Int and Float expressions.
    /// Encoded as (ite (>= e 0) e (- e)); sort-agnostic.
    Abs(Box<Expr>),
    /// Floor: largest integer ≤ e; correct for negative reals.
    /// Encoded via a Z3 let-binding that adjusts for negative truncation.
    Floor(Box<Expr>),
    /// Ceiling: smallest integer ≥ e; correct for negative reals.
    /// Encoded as -floor(-e).
    Ceil(Box<Expr>),
    /// Euclidean integer division: (div a b) in Z3; remainder is always in [0, b).
    /// Serialises as {"IntDiv":[lhs, rhs]}.
    IntDiv(Box<Expr>, Box<Expr>),
    /// str.len s  — length of a String variable
    StrLen(Box<Expr>),
    /// seq.len xs — length of a List variable
    SeqLen(Box<Expr>),
    /// seq.nth xs i — element at index i (List)
    SeqNth(Box<Expr>, Box<Expr>),
    /// seq.++ xs ys — concatenate two Lists
    SeqConcat(Box<Expr>, Box<Expr>),
    /// str.++ a b — concatenate two Strings
    StrConcat(Box<Expr>, Box<Expr>),
    /// str.indexof s substr 0 — first occurrence index, -1 if absent
    StrIndexOf(Box<Expr>, Box<Expr>),
    /// str.substr s start len
    StrSubstr(Box<Expr>, Box<Expr>, Box<Expr>),
    /// str.replace s from to — replace first occurrence
    StrReplace(Box<Expr>, Box<Expr>, Box<Expr>),
    /// Bitwise AND on two's-complement integers (64-bit BV semantics via Z3 int2bv)
    BitAnd(Box<Expr>, Box<Expr>),
    /// Bitwise OR
    BitOr(Box<Expr>, Box<Expr>),
    /// Bitwise XOR
    BitXor(Box<Expr>, Box<Expr>),
    /// Logical left shift (unsigned semantics)
    Shl(Box<Expr>, Box<Expr>),
    /// Logical right shift (unsigned semantics)
    Shr(Box<Expr>, Box<Expr>),
    /// Tuple literal: construct a tuple value from component expressions
    TupleLit { elems: Vec<Expr> },
    /// Access component `index` of a tuple-typed expression
    TupleGet { tup: Box<Expr>, index: usize },
    /// Wrap the Ok payload of a Result-typed variable
    OkVal(Box<Expr>),
    /// Wrap the Err payload of a Result-typed variable
    ErrVal(Box<Expr>),
    /// Concurrent systems: term for component `machine`'s current state slot
    MachineRef(String),
    /// Concurrent systems: constant index of `state` within `machine`'s states
    StateRef { machine: String, state: String },
    /// Map read: (select map key) in SMT-LIB2 / Z3.
    MapGet { map: Box<Expr>, key: Box<Expr> },
    /// Map functional update: (store map key val) in SMT-LIB2 / Z3.
    MapSet { map: Box<Expr>, key: Box<Expr>, val: Box<Expr> },
    /// Set functional update — adds one element: (store set elem true).
    SetAdd { set: Box<Expr>, elem: Box<Expr> },
    /// Enum variant constant: resolves to the named integer constant
    /// `<ty>_<variant>` declared alongside the enum definition.
    /// Serialises as {"EnumVal":{"ty":"Status","variant":"Shipped"}}.
    EnumVal { ty: String, variant: String },
    /// Map functional delete: returns a new map where `key` maps to `sentinel`
    /// (the caller-supplied "absent" marker). Encoded as (store map key sentinel).
    /// Serialises as {"MapDelete":{"map":{...},"key":{...},"sentinel":{...}}}.
    MapDelete { map: Box<Expr>, key: Box<Expr>, sentinel: Box<Expr> },
    /// Set functional remove: returns a new set without `elem`.
    /// Encoded as (store set elem false).
    /// Serialises as {"SetRemove":{"set":{...},"elem":{...}}}.
    SetRemove { set: Box<Expr>, elem: Box<Expr> },
    /// Struct field access; the receiver must be a Var or PrimedVar of a
    /// StructT type. Encoded as the flattened component symbol `<var>__<field>`.
    /// Serialises as {"FieldGet":{"rec":{...},"field":"balance"}}.
    FieldGet { rec: Box<Expr>, field: String },
    /// Single character literal; encoded as a Z3 String of length 1.
    /// Serialises as {"CharLit": "a"}.
    CharLit(char),
    /// str.at s i — the character (length-1 String) at index i of string s.
    /// Serialises as {"StrAt":{"s":{...},"i":{...}}}.
    StrAt { s: Box<Expr>, i: Box<Expr> },
}

/// Termination classification for a UTP Design (v0.6.0).
///
/// In UTP, a design's observation space includes the healthiness
/// observables `ok` (the program started) and `ok'` (it terminated
/// normally).  `Termination` records what the spec CLAIMS about
/// termination so the SMT layer can encode H1/H2 obligations:
///
///   Total    — every execution satisfying pre terminates normally
///              (H2: pre ∧ ok ⇒ ok' ∧ post; divisor-abort check enabled)
///   Partial  — termination is not guaranteed; post is only checked
///              under ok' (H1 still applies)
///   Reactive — the design may end in an intermediate (waiting) state;
///              ok' is not asserted (reserved for the unified layer)
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Termination {
    Total,
    Partial,
    Reactive,
}

impl Default for Termination {
    fn default() -> Self { Termination::Total }
}

/// A UTP Design: (pre, post) pair representing a refinement unit.
/// Semantics: assumes pre holds on entry, guarantees post on exit.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Design {
    pub name: String,
    pub params: Vec<Var>,
    pub returns: Vec<Var>,
    /// Precondition: what must hold before the function runs
    pub pre: Pred,
    /// Postcondition: what must hold after, may reference primed vars
    pub post: Pred,
    /// Data invariants: must hold before AND after every call
    pub invariants: Vec<Pred>,
    /// Named enumerations used by this design's types.
    #[serde(default)]
    pub enums: Vec<EnumDef>,
    /// Named record types used by this design's types.
    #[serde(default)]
    pub structs: Vec<StructDef>,
    /// Frame conditions: names of variables this design is PERMITTED to modify.
    /// When non-empty, check_design asserts that every PrimedVar in post that is
    /// a declared param or return and is NOT in this list must equal its pre-state
    /// counterpart.  Empty means "no frame assumed" — current behaviour unchanged.
    #[serde(default)]
    pub frame: Vec<String>,
    /// Nondeterministic return variables: names of RETURN variables whose primed
    /// values may freely range over the set of outputs the postcondition permits.
    /// Empty (the default) keeps today's deterministic behaviour exactly.
    /// When non-empty, check_design runs an additional demonic safety check that
    /// looks for alternative nondet outputs satisfying pre ∧ post but violating
    /// an invariant.
    #[serde(default)]
    pub nondet: Vec<String>,
    /// v0.6.0: opt in to the ok/ok' observable encoding (H1/H2 healthiness).
    /// False (the default) keeps the pre-0.6 encoding byte-identical.
    #[serde(default)]
    pub ok_observable: bool,
    /// v0.6.0: termination claim used to synthesise H2 and divisor-abort
    /// obligations. Defaults to Total for backward compatibility.
    #[serde(default)]
    pub termination: Termination,
}

impl Design {
    /// Refinement check obligation:
    /// impl refines spec iff for all states:
    ///   spec.pre => impl.pre   (impl accepts at least as much)
    ///   impl.post => spec.post (impl guarantees at least as much)
    pub fn refines(&self, spec: &Design) -> RefinementObligation {
        RefinementObligation {
            impl_name: self.name.clone(),
            spec_name: spec.name.clone(),
            pre_obligation: Pred::Implies(
                Box::new(spec.pre.clone()),
                Box::new(self.pre.clone()),
            ),
            post_obligation: Pred::Implies(
                Box::new(self.post.clone()),
                Box::new(spec.post.clone()),
            ),
        }
    }
}

#[derive(Debug, Clone)]
pub struct RefinementObligation {
    pub impl_name: String,
    pub spec_name: String,
    pub pre_obligation: Pred,
    pub post_obligation: Pred,
}

// ---------------------------------------------------------------------------
// State machine IR
// ---------------------------------------------------------------------------

/// A single labelled transition: guard (pre-state pred) + action (post-state pred).
/// In UTP reactive theory, this is a design (guard ⊢ action).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Transition {
    /// Human-readable label, e.g. "submit_order"
    pub label: String,
    /// Source state name (matches a value in StateMachine::states)
    pub from: String,
    /// Target state name
    pub to: String,
    /// Guard: additional condition on data variables for this transition to fire
    #[serde(default = "Pred::tru")]
    pub guard: Pred,
    /// Data update: post-state assignments for auxiliary variables
    #[serde(default)]
    pub update: Vec<Pred>,
}

/// A state machine specification in the UTP reactive/stateful theory.
///
/// State is modelled as a distinguished Int variable `__state` whose
/// value corresponds to the index of the current state in `states`.
/// The SMT encoding therefore needs no algebraic datatype — states are
/// integers, and Z3's linear arithmetic discharges all obligations.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct StateMachine {
    pub name: String,
    /// Ordered list of state names; index == SMT integer value
    pub states: Vec<String>,
    /// Name of the initial state (must be in `states`)
    pub initial: String,
    /// Transition relation
    pub transitions: Vec<Transition>,
    /// Safety properties: states that must NEVER be reached
    #[serde(default)]
    pub forbidden: Vec<String>,
    /// Liveness properties: states that must EVENTUALLY be reachable
    /// (checked via reachability BFS, not temporal logic)
    #[serde(default)]
    pub reachable: Vec<String>,
    /// Data variables carried alongside the state
    #[serde(default)]
    pub vars: Vec<Var>,
    /// Invariants that must hold in every reachable state
    #[serde(default)]
    pub invariants: Vec<Pred>,
    /// Named enumerations used by this machine's variable types
    /// (variants become integer constants in every generated script).
    #[serde(default)]
    pub enums: Vec<EnumDef>,
    /// Named record types used by this machine's variable types.
    /// Variables of StructT type are flattened to one SMT constant per field,
    /// following the same convention as Design structs.
    #[serde(default)]
    pub structs: Vec<StructDef>,
    /// LTL temporal-logic properties checked via bounded model checking.
    #[serde(default)]
    pub ltl: Vec<LtlSpec>,
}

impl StateMachine {
    pub fn state_index(&self, name: &str) -> Option<usize> {
        self.states.iter().position(|s| s == name)
    }
}

impl Pred {
    /// Used as serde default for Pred fields
    pub fn tru() -> Self { Pred::True }
}

// ---------------------------------------------------------------------------
// Concurrent systems IR
// ---------------------------------------------------------------------------

/// One named component of a concurrent system.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct MachineComponent {
    pub name: String,
    pub machine: StateMachine,
}

/// A concurrent system: several state machines running in interleaving,
/// sharing a flat pool of integer data variables.
///
/// Step semantics: at each step exactly one component fires one of its
/// transitions (guard permitting); all other components stutter; shared
/// variables not assigned by the fired transition keep their values.
/// Joint invariants are predicates over all components' current states
/// and the shared variables, and must hold at every reachable step.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ConcurrentSystem {
    pub name: String,
    pub components: Vec<MachineComponent>,
    #[serde(default)]
    pub vars: Vec<Var>,
    #[serde(default)]
    pub joint_invariants: Vec<Pred>,
}

// ---------------------------------------------------------------------------
// Protocol compatibility IR
// ---------------------------------------------------------------------------

/// Two-service protocol compatibility:
/// producer's postcondition must imply consumer's precondition on the
/// shared interface variables. This is UTP sequential composition
/// (P ; Q is feasible iff P's after-state satisfies Q's before-state).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Protocol {
    pub name: String,
    pub producer: Design,
    pub consumer: Design,
    /// Shared interface variable names: each must appear both as a
    /// producer return and a consumer param.
    pub interface_vars: Vec<String>,
}

// ---------------------------------------------------------------------------
// LTL temporal properties (state machines)
// ---------------------------------------------------------------------------

/// One labelled LTL property attached to a StateMachine.
///
/// Formulas are bounded-model-checked up to the machine checker's MAX_DEPTH:
///   Always(φ)      — φ holds in every state along every path within the bound
///   Eventually(φ)  — φ holds at some step along at least one path (bounded)
///   Until(φ, ψ)    — φ holds at every step before ψ first becomes true
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct LtlSpec {
    pub label: String,
    pub formula: LtlFormula,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum LtlFormula {
    Always(Box<Pred>),
    Eventually(Box<Pred>),
    /// φ U ψ — `hold` must remain true at every step before `until` first fires.
    Until { hold: Box<Pred>, until: Box<Pred> },
}

// ---------------------------------------------------------------------------
// Probabilistic Design IR
// ---------------------------------------------------------------------------

/// A UTP Design extended with a probability threshold.
///
/// Verification strategy (bounded-expansion approximation):
///   1. `post_certain` is checked against ALL outcomes via standard check_design.
///   2. `post_probable` is checked via symbolic outcome enumeration: we generate
///      `outcomes` independent sets of post-state variables and ask Z3 whether
///      it is POSSIBLE that at least ceil(threshold * outcomes) of them satisfy
///      `pre → post_probable`.  UNSAT means even the best-case count is below
///      the threshold, which is a probabilistic violation.
///
/// Note: this is a satisfiability-based lower-bound approximation, not full
/// probabilistic model checking. It is sound for showing violations but cannot
/// prove exact probability values.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ProbabilisticDesign {
    pub name: String,
    pub params: Vec<Var>,
    pub returns: Vec<Var>,
    /// Precondition (shared across all outcomes)
    pub pre: Pred,
    /// Must hold for ALL outcomes (classical deterministic obligation)
    pub post_certain: Pred,
    /// Must hold with probability >= threshold
    pub post_probable: Pred,
    /// Probability threshold, e.g. 0.9 means 90% of outcomes must satisfy post_probable
    pub threshold: f64,
    /// Number of symbolic outcomes to expand (default 10)
    #[serde(default = "default_outcomes")]
    pub outcomes: u32,
    #[serde(default)]
    pub enums: Vec<EnumDef>,
    #[serde(default)]
    pub structs: Vec<StructDef>,
}

fn default_outcomes() -> u32 { 10 }

// ---------------------------------------------------------------------------
// Z3-unknown retry: default finite-domain bound injection
// ---------------------------------------------------------------------------

/// Fill in a default finite-domain bound (as an IntLit) on every quantifier
/// predicate (Map/Set forAll/exists/empty/subset/hasKey) that lacks an
/// explicit one. Used by the Z3-unknown retry path: bounded expansion removes
/// SMT quantifiers entirely at encode time, sidestepping quantifier
/// instability. Existing explicit bounds are preserved unchanged.
pub fn apply_default_bound(bound: i64, pred: &Pred) -> Pred {
    let b = || Box::new(Expr::IntLit(bound));
    match pred {
        Pred::And(ps) => Pred::And(ps.iter().map(|p| apply_default_bound(bound, p)).collect()),
        Pred::Or(ps)  => Pred::Or(ps.iter().map(|p| apply_default_bound(bound, p)).collect()),
        Pred::Not(inner) => Pred::Not(Box::new(apply_default_bound(bound, inner))),
        Pred::Implies(a, c) => Pred::Implies(
            Box::new(apply_default_bound(bound, a)),
            Box::new(apply_default_bound(bound, c)),
        ),
        Pred::MapHasKey { map, key, sentinel, bound: bd } => Pred::MapHasKey {
            map: map.clone(), key: key.clone(), sentinel: sentinel.clone(),
            bound: Some(bd.clone().unwrap_or_else(b)),
        },
        Pred::SetSubset { sub, sup, bound: bd } => Pred::SetSubset {
            sub: sub.clone(), sup: sup.clone(),
            bound: Some(bd.clone().unwrap_or_else(b)),
        },
        Pred::MapEmpty { map, sentinel, bound: bd } => Pred::MapEmpty {
            map: map.clone(), sentinel: sentinel.clone(),
            bound: Some(bd.clone().unwrap_or_else(b)),
        },
        Pred::MapForAll { map, key_var, sentinel, body, bound: bd } => Pred::MapForAll {
            map: map.clone(), key_var: key_var.clone(), sentinel: sentinel.clone(),
            body: Box::new(apply_default_bound(bound, body)),
            bound: Some(bd.clone().unwrap_or_else(b)),
        },
        Pred::SetEmpty { set, bound: bd } => Pred::SetEmpty {
            set: set.clone(),
            bound: Some(bd.clone().unwrap_or_else(b)),
        },
        Pred::MapExists { map, key_var, sentinel, body, bound: bd } => Pred::MapExists {
            map: map.clone(), key_var: key_var.clone(), sentinel: sentinel.clone(),
            body: Box::new(apply_default_bound(bound, body)),
            bound: Some(bd.clone().unwrap_or_else(b)),
        },
        Pred::SetExists { set, elem_var, body, bound: bd } => Pred::SetExists {
            set: set.clone(), elem_var: elem_var.clone(),
            body: Box::new(apply_default_bound(bound, body)),
            bound: Some(bd.clone().unwrap_or_else(b)),
        },
        other => other.clone(),
    }
}

// ---------------------------------------------------------------------------
// Reactive Design / CSP IR  (v0.4.0)
// ---------------------------------------------------------------------------

/// A single CSP event (channel name, optional payload type).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CspEvent {
    pub name: String,
    #[serde(default)]
    pub payload_ty: Option<Ty>,
}

/// A CSP process expressed as a reactive UTP Design over the trace model.
///
/// Observation variables: ok/ok', wait/wait', tr/tr' (a trace is a finite
/// sequence of events). Healthiness obligations checked:
///   - R1  (prefix closure): every prefix of an accepted trace is accepted
///     and not refused; a non-empty accept set includes the empty trace.
///   - R2  (extension freedom): if a continuation of an accepted trace is
///     accepted, the intermediate one-step extension is not refused.
///   - R3min (empty trace): the empty trace is never refused.
/// Additional checks: accept/refuse trace consistency (every event exists in
/// the alphabet, no trace is both accepted and refused) and deadlock freedom
/// (every accepted trace shorter than `trace_bound` has at least one
/// non-refused single-event extension).
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ReactiveDesign {
    pub name: String,
    /// Alphabet of events this process can engage in.
    pub alphabet: Vec<CspEvent>,
    /// Maximal trace length considered (bounds R2/deadlock search).
    #[serde(default = "default_trace_bound")]
    pub trace_bound: usize,
    /// Finite traces this process ACCEPTS (each trace is a list of event names).
    pub accept: Vec<Vec<String>>,
    /// Finite traces this process REFUSES (must NOT be accepted).
    #[serde(default)]
    pub refuse: Vec<Vec<String>>,
    /// Whether this process is claimed deadlock-free.
    #[serde(default)]
    pub deadlock_free: bool,
    /// Per-state refusal sets (failures model): events refused after `trace`.
    #[serde(default)]
    pub refusals: Vec<CspStateRefusal>,
    /// Traces claimed/observed to diverge (infinite internal evolution).
    #[serde(default)]
    pub divergences: Vec<Vec<String>>,
    /// Whether this process is claimed divergence-free.
    #[serde(default)]
    pub divergence_free: bool,
}

/// A refusal-set entry in the failures model: after performing `trace`,
/// the process can refuse every event in `refuses`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CspStateRefusal {
    pub trace: Vec<String>,
    pub refuses: Vec<String>,
}

// ---------------------------------------------------------------------------
// CSP process-algebra IR (v0.4.1)
// ---------------------------------------------------------------------------

/// A CSP process term. Serialises externally tagged:
/// `"Stop"`, `"Skip"`, `{"Event":{"event":"a","next":{...}}}`,
/// `{"ExtChoice":[p,q]}`, `{"Seq":[p,q]}`,
/// `{"Hide":{"inner":p,"events":["a"]}}`, `{"Name":"P"}`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum CspProc {
    /// STOP — deadlocks immediately.
    Stop,
    /// SKIP — terminates immediately.
    Skip,
    /// a → P (next = None means SKIP).
    Event {
        event: String,
        next: Option<Box<CspProc>>,
    },
    /// P □ Q — external choice.
    ExtChoice(Vec<CspProc>),
    /// P ; Q — sequential composition.
    Seq(Box<CspProc>, Box<CspProc>),
    /// P \\ A — hiding.
    Hide {
        inner: Box<CspProc>,
        events: Vec<String>,
    },
    /// Reference to a named (possibly recursive) process definition.
    Name(String),
}

/// One named process definition inside a `CspProcessSpec`.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CspDef {
    pub name: String,
    pub proc: CspProc,
}

/// A CSP process given in algebra form. Expanded deterministically into a
/// `ReactiveDesign` (trace set + refusals + divergences) within
/// `trace_bound`, then verified with the same healthiness pipeline.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct CspProcessSpec {
    pub name: String,
    pub alphabet: Vec<CspEvent>,
    #[serde(default = "default_trace_bound")]
    pub trace_bound: usize,
    pub defs: Vec<CspDef>,
    pub main: String,
    #[serde(default)]
    pub deadlock_free: bool,
    #[serde(default)]
    pub divergence_free: bool,
}

fn default_trace_bound() -> usize { 8 }

/// Whole-design variant: applies apply_default_bound to pre, post and every
/// invariant, keeping all other fields (frame, nondet, enums, structs) intact.
pub fn design_with_default_bound(d: &Design, bound: i64) -> Design {
    Design {
        name: d.name.clone(),
        params: d.params.clone(),
        returns: d.returns.clone(),
        pre: apply_default_bound(bound, &d.pre),
        post: apply_default_bound(bound, &d.post),
        invariants: d.invariants.iter().map(|p| apply_default_bound(bound, p)).collect(),
        enums: d.enums.clone(),
        structs: d.structs.clone(),
        frame: d.frame.clone(),
        nondet: d.nondet.clone(),
        ok_observable: d.ok_observable,
        termination: d.termination,
    }
}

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
    /// Map membership approximation: Z3 arrays are total, so "has key" is
    /// encoded as (distinct (select map key) sentinel).  The sentinel is a
    /// user-supplied value that conventionally means "absent"
    /// (e.g. 0 for Int-valued maps where valid values are non-zero).
    MapHasKey { map: Box<Expr>, key: Box<Expr>, sentinel: Box<Expr> },
    /// Set membership: (select set elem) == true in the (Array elem Bool) encoding.
    SetContains { set: Box<Expr>, elem: Box<Expr> },
    /// Set subset: requires universal quantification over the domain and is
    /// not expressible without quantifiers in SMT-LIB2 for unbounded domains.
    /// Encode-time calls return an error. TODO: implement via bounded key range.
    SetSubset { sub: Box<Expr>, sup: Box<Expr> },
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
    /// Absolute value: |e| — applies to numeric (Float/Real) expressions.
    /// Encoded as (ite (>= e 0.0) e (- 0.0 e)); use only on Float-sorted exprs.
    Abs(Box<Expr>),
    /// Floor: largest integer ≤ e (truncates toward zero for non-negative reals).
    /// Encoded as (to_real (to_int e)); exact for non-negative reals.
    Floor(Box<Expr>),
    /// Ceiling: smallest integer ≥ e.
    /// Encoded as (- 0.0 (to_real (to_int (- 0.0 e)))).
    Ceil(Box<Expr>),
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
    /// Struct field access; the receiver must be a Var or PrimedVar of a
    /// StructT type. Encoded as the flattened component symbol `<var>__<field>`.
    /// Serialises as {"FieldGet":{"rec":{...},"field":"balance"}}.
    FieldGet { rec: Box<Expr>, field: String },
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

-- HealthinessCert.lean — UTP Verify v0.6.0
-- H1/H2 healthiness conditions for UTP Designs (standalone, no Mathlib).
--
-- In UTP a Design is a predicate over observation variables ok, ok', and
-- the program's input/output variables.  Two healthiness conditions govern
-- every well-formed Design:
--
--   H1 : ¬ok → ¬ok'
--      The program cannot terminate normally (ok' = true) if it was never
--      started (ok = false).  Encoded here as a theorem that
--      h1_not_ok ∧ h2_ok_prime → False.
--
--   H2 (Total) : ok ∧ pre → ok'
--      A Total design that was started and whose precondition holds must
--      terminate normally.  Encoded as: given ok ∧ pre ∧ ¬ok' → False.
--
-- The H2 abort-path check in smt/mod.rs surfaces cases where the
-- precondition permits a zero divisor, violating H2 for Total designs.
-- This file provides the Lean-level certificates for the two canonical
-- violation shapes:
--
--   1. H1 violation: a witness where ¬ok holds but ok' holds — impossible.
--   2. H2 violation: a witness where ok ∧ pre holds but ok' is false — the
--      design claimed Total but can abort.
--
-- These are purely propositional; omega closes all goals.

set_option linter.unusedVariables false

namespace HealthinessCert

-- ---------------------------------------------------------------------------
-- Observable types
-- ---------------------------------------------------------------------------

/-- The UTP ok observable: the program has been started. -/
abbrev Ok := Bool

/-- The UTP ok' observable: the program has terminated normally. -/
abbrev OkPrime := Bool

-- ---------------------------------------------------------------------------
-- H1 healthiness
-- ---------------------------------------------------------------------------

/-- H1 schema: ¬ok → ¬ok'
    If the program was never started, it cannot have terminated normally.
    The witness (ok = false, ok' = true) contradicts H1 instantiated at
    h_not_started, which forces ok' = false. -/
theorem h1_schema
    (ok ok' : Bool)
    (h1 : ok = false → ok' = false)
    (h_not_started : ok = false)
    (h_terminated   : ok' = true) :
    False := by
  have h_ok'_false := h1 h_not_started
  simp_all

/-- H1 violation, arithmetic shape: same schema with an Int witness
    carried alongside (mirrors the SMT HealthinessViolation output). -/
theorem h1_violation_witness
    (ok ok' : Bool)
    (v : Int)
    (h1 : ok = false → ok' = false)
    (h_not_started : ok = false)
    (h_terminated   : ok' = true)
    (h_v_zero : v = 0) :
    False := by
  have h_ok'_false := h1 h_not_started
  simp_all

-- ---------------------------------------------------------------------------
-- H2 healthiness (Total designs)
-- ---------------------------------------------------------------------------

/-- H2 schema for Total designs (integer arithmetic).
    ok ∧ pre → ok'.
    Instantiated here with a linear precondition: given ok=true and pre holds,
    ok' must be true.  A witness with ok=true, pre satisfied, and ok'=false
    is a Total-design abort (H2 violation). -/
theorem h2_total_schema
    (ok ok' : Bool)
    (pre_holds : Prop)
    (h_ok     : ok  = true)
    (h_pre    : pre_holds)
    (h_not_ok_prime : ok' = false)
    (h2 : ok = true → pre_holds → ok' = true) :
    False := by
  have := h2 h_ok h_pre
  simp_all

/-- H2 abort: division by zero (the canonical abort path).
    If pre ∧ (divisor = 0) is satisfiable, the program may abort
    before establishing ok'.  Encoded as: a witness with
    ok=true, divisor=0, and ok'=false. -/
theorem h2_divzero_abort
    (ok ok' : Bool)
    (divisor : Int)
    (h_ok        : ok      = true)
    (h_divzero   : divisor = 0)
    (h_not_ok'   : ok'     = false) :
    -- This schema does NOT prove False in isolation: ok, ok', and divisor
    -- are independent; the contradiction only arises when the precondition
    -- *also* forces divisor ≠ 0.  See h2_nonzero_divisor_cert below for
    -- the closed form.  This theorem documents the witness shape.
    ok = true ∧ divisor = 0 ∧ ok' = false :=
  ⟨h_ok, h_divzero, h_not_ok'⟩

-- ---------------------------------------------------------------------------
-- H1 ∧ H2 combined: a healthy Total design
-- ---------------------------------------------------------------------------

/-- A Total design that satisfies H1 and H2 must have:
      ok = false → ok' = false           (H1)
      ok = true  → pre → ok' = true      (H2)
    These two together characterise the full UTP Design healthiness
    for a Total termination claim. -/
theorem healthy_total_design
    (ok ok' : Bool)
    (pre_val : Bool)
    (h1 : ok = false → ok' = false)
    (h2 : ok = true  → pre_val = true → ok' = true) :
    (ok = false → ok' = false) ∧ (ok = true → pre_val = true → ok' = true) :=
  ⟨h1, h2⟩

-- ---------------------------------------------------------------------------
-- Closed-form arithmetic certificates for the H2 abort-path check
-- ---------------------------------------------------------------------------
-- The SMT check emits: pre ∧ (divisor = 0) is SAT → abort possible.
-- The Lean certificate replays the fact that, under the precondition,
-- a zero divisor contradicts an additional domain invariant if one exists.

/-- Canonical H2 certificate: divisor must be nonzero under the precondition.
    If the precondition includes (d ≠ 0) explicitly, then no abort is possible. -/
theorem h2_nonzero_divisor_cert
    (d : Int)
    (h_pre_nonzero : d ≠ 0)
    (h_abort_path  : d = 0) :
    False := by
  exact h_pre_nonzero h_abort_path

/-- H2 safe: if d > 0, division by d is safe. -/
theorem h2_positive_divisor_safe
    (d : Int)
    (h_positive : d > 0)
    (h_abort    : d = 0) :
    False := by
  omega

/-- H2 safe: if d < 0, division by d is safe. -/
theorem h2_negative_divisor_safe
    (d : Int)
    (h_negative : d < 0)
    (h_abort    : d = 0) :
    False := by
  omega

end HealthinessCert

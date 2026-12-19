-- Probe: Mathlib availability for Problem 03 (probabilistic programs / pGCL)
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option linter.unusedVariables false

-- Basic sanity: probability measure over a finite type
open MeasureTheory

/-- A probability distribution over Bool as a Measure. -/
def coin : Measure Bool := do
  Measure.add (PointedMeasure true) (PointedMeasure false)

example : coin univ = 2 := by simp [coin]

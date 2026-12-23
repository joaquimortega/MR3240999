/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import AnalysisToolkit.PaleyWiener.Lattice

/-!
# The perturbed integers are a minimal sampling sequence

The case of the Kadets–Ingham theorem that the example needs, by perturbation of the orthonormal
basis of exponentials: `e^{π/8} - 1 < 1`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

/-- The sequence of the example with the point `0` added. -/
def pwPointZero (n : ℤ) : ℝ := if n = 0 then 0 else pwPoint n

/-- The values on the sequence `S ∪ {0}` can be prescribed in `ℓ²`, with uniqueness and with
equivalence of norms: the sequence is complete interpolating for `PW_π`. -/
theorem exists_unique_interpolation_pwPointZero {v : ℤ → ℂ} (hv : Summable fun n ↦ ‖v n‖ ^ 2) :
    ∃! f : ℂ → ℂ, f ∈ AnalysisToolkit.paleyWienerLp π 2 ∧ ∀ n, f (pwPointZero n) = v n := by
  sorry

/-- The sequence `S ∪ {0}` is sampling for `PW_π` (Kadets–Ingham). -/
theorem isSamplingPW_pwPointZero : IsSamplingPW pwPointZero := by
  sorry

/-- The sequence `S ∪ {0}` is a minimal sampling sequence: it is not sampling if any one of its
points is removed. -/
theorem not_isSamplingPW_removed (m : ℤ) :
    ¬ IsSamplingPW (fun n : {n : ℤ // n ≠ m} ↦ pwPointZero n) := by
  sorry

end ReverseCarleson

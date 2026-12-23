/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Dimension

/-!
# Finite Blaschke products and the measure `δ₀`

If `Θ` is a finite Blaschke product of degree at least two, the reproducing kernel thesis fails for
the measure `δ₀`. In degree one it holds for every measure.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- For a finite Blaschke product of degree at least two and `μ = δ₀`: `μ` is a Carleson measure for
`K_Θ`, the reverse inequality holds for the reproducing kernels, and it fails in `K_Θ`.
Here `‖f‖_{L²(δ₀)} = |f(0)|`. -/
theorem finiteBlaschke_dirac {n : ℕ} (hn : 2 ≤ n) (hΘ : IsFiniteBlaschke Θ n) :
    (∀ f : modelSpace Θ, ‖(f : HardySpace).diskFunction 0‖ ≤ ‖f‖) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k →
        C * ‖k‖ ≤ ‖(k : HardySpace).diskFunction 0‖) ∧
      ∃ f : modelSpace Θ, f ≠ 0 ∧ (f : HardySpace).diskFunction 0 = 0 := by
  sorry

/-- In degree one the reproducing kernel thesis holds: an inequality `C ‖k‖ ≤ N k`, for a seminorm
`N` and all the reproducing kernels, holds for all the functions of `K_Θ`. -/
theorem reverse_of_degree_one (hΘ : IsFiniteBlaschke Θ 1) (N : Seminorm ℂ (modelSpace Θ)) {C : ℝ}
    (h : ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k → C * ‖k‖ ≤ N k)
    (f : modelSpace Θ) : C * ‖f‖ ≤ N f := by
  sorry

end ReverseCarleson

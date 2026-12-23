/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Inner

/-!
# The dimension of the model space

`K_Θ` has finite dimension `n` if and only if `Θ` is a Blaschke product of degree `n`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- A finite Blaschke product is an inner function. -/
theorem IsFiniteBlaschke.isInner {n : ℕ} (h : IsFiniteBlaschke Θ n) : IsInner Θ := by
  sorry

/-- A zero `a` of an inner function in the disc can be divided out: `Θ = b_a Θ₁`, where
`b_a(z) = (z - a) / (1 - conj a z)` and `Θ₁` is inner. -/
theorem IsInner.exists_eq_blaschke_mul (hΘ : IsInner Θ) {a : ℂ} (ha : ‖a‖ < 1) (h0 : Θ a = 0) :
    ∃ Θ₁ : ℂ → ℂ, IsInner Θ₁ ∧
      ∀ z ∈ ball (0 : ℂ) 1, Θ z = (z - a) / (1 - conj a * z) * Θ₁ z := by
  sorry

/-- A Blaschke factor adds one to the dimension of the model space. -/
theorem finrank_modelSpace_blaschke_mul {Θ₁ : ℂ → ℂ} (hΘ₁ : IsInner Θ₁) {a : ℂ} (ha : ‖a‖ < 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = (z - a) / (1 - conj a * z) * Θ₁ z) :
    (FiniteDimensional ℂ (modelSpace Θ) ↔ FiniteDimensional ℂ (modelSpace Θ₁)) ∧
      (FiniteDimensional ℂ (modelSpace Θ₁) →
        Module.finrank ℂ (modelSpace Θ) = Module.finrank ℂ (modelSpace Θ₁) + 1) := by
  sorry

/-- The model space of a Blaschke product of degree `n` has dimension `n`. -/
theorem IsFiniteBlaschke.finrank_modelSpace {n : ℕ} (h : IsFiniteBlaschke Θ n) :
    FiniteDimensional ℂ (modelSpace Θ) ∧ Module.finrank ℂ (modelSpace Θ) = n := by
  sorry

/-- If the model space has finite dimension, the inner function is a finite Blaschke product. -/
theorem isFiniteBlaschke_of_finiteDimensional (hΘ : IsInner Θ)
    [FiniteDimensional ℂ (modelSpace Θ)] :
    IsFiniteBlaschke Θ (Module.finrank ℂ (modelSpace Θ)) := by
  sorry

end ReverseCarleson

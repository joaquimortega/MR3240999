/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Radial
public import ReverseCarleson.Model.Dimension

/-!
# Theorem 3.1 for an inner function that vanishes at the origin

Here `Θ = z θ` and the measure is the Clark measure of `θ`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ θ : ℂ → ℂ} {σ : Measure Circle}

/-- An inner function that vanishes at the origin is `z θ` with `θ` inner. -/
theorem IsInner.exists_eq_mul (hΘ : IsInner Θ) (h0 : Θ 0 = 0) :
    ∃ θ : ℂ → ℂ, IsInner θ ∧ ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z := by
  sorry

/-- If `Θ = z θ` with `θ` inner, then `Θ` is inner. -/
theorem IsInner.of_eq_mul (hθ : IsInner θ) (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) :
    IsInner Θ := by
  sorry

/-- If `Θ = z θ`, the backward shift maps `K_Θ` into `K_θ`: `K_Θ = ℂ ⊕ z K_θ`. -/
theorem backwardShift_mem_of_eq_mul (hθ : IsInner θ) (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z)
    {f : HardySpace} (hf : f ∈ modelSpace Θ) : backwardShift f ∈ modelSpace θ := by
  sorry

/-- If `Θ = z θ`, the dimension of `K_Θ` is at most the dimension of `K_θ` plus one. -/
theorem finrank_modelSpace_le (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) [FiniteDimensional ℂ (modelSpace θ)] :
    FiniteDimensional ℂ (modelSpace Θ) ∧
      Module.finrank ℂ (modelSpace Θ) ≤ Module.finrank ℂ (modelSpace θ) + 1 := by
  sorry

/-- The embedding of `K_Θ = ℂ ⊕ z K_θ` in `L²(σ)`: it gives the boundary values of the functions
`f = G₁ + G₂ θ` with `G₁` and `G₂` in the disc algebra. -/
theorem IsClarkMeasure.exists_embedding_mul (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) (hσ : IsClarkMeasure θ σ) :
    ∃ J : modelSpace Θ →L[ℂ] Lp ℂ 2 σ, ∀ (f : modelSpace Θ) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      J f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ := by
  sorry

/-- If `K_Θ` has dimension at least three, the Clark measure of `θ` is not concentrated at one
point. -/
theorem IsClarkMeasure.measure_compl_singleton_ne_zero (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) (hσ : IsClarkMeasure θ σ)
    (hB : ∀ n ≤ 2, ¬ IsFiniteBlaschke Θ n) (ζ : Circle) :
    σ {ζ}ᶜ ≠ 0 := by
  sorry

/-- The reverse inequality (3.1) for the reproducing kernels, when `Θ` vanishes at the origin. -/
theorem IsClarkMeasure.exists_le_integral_modelKernel (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) (hσ : IsClarkMeasure θ σ)
    (hB : ∀ n ≤ 2, ¬ IsFiniteBlaschke Θ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1,
      C * ((1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ≤
        ∫ ζ : Circle, ‖(1 - conj (Θ w) * ζ) / (1 - conj w * ζ)‖ ^ 2 ∂σ := by
  sorry

end ReverseCarleson

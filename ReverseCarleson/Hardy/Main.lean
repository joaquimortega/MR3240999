/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Hardy.Window
public import ReverseCarleson.Hardy.Balayage

/-!
# Theorem 2.1: reverse Carleson measures for the Hardy spaces
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {p : ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]

/-- **Theorem 2.1, (4) ⟹ (1).** The constant is `2π C`, because `‖f‖_p` is defined with
`dθ / 2π`. -/
theorem le_lintegral_of_le_rnDeriv (hp : 1 < p) {C : ℝ}
    (h : ∀ᵐ z ∂arcLength, ENNReal.ofReal C ≤ (μ.restrict (sphere 0 1)).rnDeriv arcLength z)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1)) :
    ENNReal.ofReal (2 * π * C) * hardyNorm p f ^ p ≤ ∫⁻ z, ‖f z‖ₑ ^ p ∂μ := by
  sorry

/-- **Theorem 2.1.** For `1 < p < ∞` and a finite measure `μ` on the closed unit disc the following
are equivalent: (1) the reverse Carleson inequality for the functions of `H^p` that are continuous
on the closed disc; (2) the same inequality for the reproducing kernels; (3) the lower bound for the
Carleson windows; (4) the density of the restriction of `μ` to the circle with respect to the
length is bounded below by a positive constant. -/
theorem theorem2_1 (hp : 1 < p) (hμ : μ (closedBall 0 1)ᶜ = 0) :
    List.TFAE [
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : ℂ → ℂ, IsHardy p f → ContinuousOn f (closedBall 0 1) →
        ENNReal.ofReal C₁ * hardyNorm p f ^ p ≤ ∫⁻ z, ‖f z‖ₑ ^ p ∂μ,
      ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ w ∈ ball (0 : ℂ) 1,
        ENNReal.ofReal C₂ ≤ ∫⁻ z, ‖normalizedKernel p w z‖ₑ ^ p ∂μ,
      ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ I ℓ, IsArc I ℓ → ENNReal.ofReal (C₃ * ℓ) ≤ μ (window I ℓ),
      ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ᵐ z ∂arcLength,
        ENNReal.ofReal C₄ ≤ (μ.restrict (sphere 0 1)).rnDeriv arcLength z] := by
  sorry

/-- The part of the measure in the open disc can be dropped: `μ` is a reverse Carleson measure if
and only if its restriction to the circle is one. -/
theorem reverseCarleson_iff_restrict_sphere (hp : 1 < p) (hμ : μ (closedBall 0 1)ᶜ = 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, IsHardy p f → ContinuousOn f (closedBall 0 1) →
        ENNReal.ofReal C * hardyNorm p f ^ p ≤ ∫⁻ z, ‖f z‖ₑ ^ p ∂μ) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, IsHardy p f → ContinuousOn f (closedBall 0 1) →
        ENNReal.ofReal C * hardyNorm p f ^ p ≤ ∫⁻ z in sphere 0 1, ‖f z‖ₑ ^ p ∂μ := by
  sorry

end ReverseCarleson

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

## Implementation notes

* NOTEBOOK: in (4) ⟹ (1) the paper writes `C₄ ∫ |f| ^ p dm = C₄ ‖f‖_p ^ p` although `m` is the
  length measure; the right-hand side is `2π C₄ ‖f‖_p ^ p`. The conclusion `C₁ = C₄` of the paper
  is still valid, since `2π ≥ 1`.
* `le_lintegral_of_le_rnDeriv` does not use that `μ` is finite, so that instance is omitted.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {p : ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- **Theorem 2.1, (4) ⟹ (1).** The constant is `2π C`, because `‖f‖_p` is defined with
`dθ / 2π`. -/
theorem le_lintegral_of_le_rnDeriv (hp : 1 < p) {C : ℝ}
    (h : ∀ᵐ z ∂arcLength, ENNReal.ofReal C ≤ (μ.restrict (sphere 0 1)).rnDeriv arcLength z)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1)) :
    ENNReal.ofReal (2 * π * C) * hardyNorm p f ^ p ≤ ∫⁻ z, ‖f z‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hpow : hardyNorm p f ^ p = hardyNormPow p f := by
    rw [hardyNorm, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have hle : ENNReal.ofReal C • arcLength ≤ μ := by
    rw [← withDensity_const]
    exact (withDensity_mono h).trans
      ((Measure.withDensity_rnDeriv_le _ _).trans Measure.restrict_le_self)
  calc ENNReal.ofReal (2 * π * C) * hardyNorm p f ^ p
      = ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p ∂arcLength := by
        rw [lintegral_arcLength hp0 hf hc, hpow, ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ∫⁻ z, ‖f z‖ₑ ^ p ∂(ENNReal.ofReal C • arcLength) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ z, ‖f z‖ₑ ^ p ∂μ := lintegral_mono' hle le_rfl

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
  have hp0 : 0 < p := by linarith
  tfae_have 1 → 2 := by
    rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun w hw ↦ ?_⟩
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - conj w * z ≠ 0 := by
      intro z hz h0
      rw [sub_eq_zero] at h0
      have := congrArg norm h0
      rw [norm_one, norm_mul, Complex.norm_conj] at this
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff] at hz
      have : ‖w‖ * ‖z‖ ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      linarith
    have hd : DifferentiableOn ℂ (szegoKernel w) (ball 0 1) := by
      refine DifferentiableOn.inv ?_ fun z hz ↦ hne z (ball_subset_closedBall hz)
      fun_prop
    have hc : ContinuousOn (szegoKernel w) (closedBall 0 1) := by
      refine ContinuousOn.inv₀ ?_ hne
      fun_prop
    have hk := h _ (isHardy_of_continuousOn hp0 hd hc) hc
    obtain ⟨hN0, hNt⟩ := hardyNorm_szegoKernel_pos_lt_top hp hw
    set N := hardyNorm p (szegoKernel w) with hN
    have hNp0 : N ^ p ≠ 0 := (ENNReal.rpow_pos hN0 hNt.ne).ne'
    have hNpt : N ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hNt.ne
    have hNr : N.toReal ≠ 0 := (ENNReal.toReal_pos hN0.ne' hNt.ne).ne'
    have hK (z : ℂ) : ‖normalizedKernel p w z‖ₑ ^ p = ‖szegoKernel w z‖ₑ ^ p * (N ^ p)⁻¹ := by
      have he : ‖(N.toReal : ℂ)‖ₑ = N := by
        rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hNt.ne]
      rw [normalizedKernel, ← hN, div_eq_mul_inv, eNorm_mul,
        eNorm_inv (Complex.ofReal_ne_zero.2 hNr), he, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.inv_rpow]
    rw [lintegral_congr hK, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hNp0),
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hNp0) (Or.inl hNpt)]
    exact hk
  tfae_have 2 → 3 := by
    rintro ⟨C, hC, h⟩
    exact exists_le_window hp hμ hC h
  tfae_have 3 → 4 := by
    rintro ⟨C, hC, h⟩
    exact ⟨C, hC, le_rnDeriv_of_le_window h⟩
  tfae_have 4 → 1 := by
    rintro ⟨C, hC, h⟩
    exact ⟨2 * π * C, by positivity, fun f hf hc ↦
      le_lintegral_of_le_rnDeriv hp h hf.differentiableOn hc⟩
  tfae_finish

/-- The part of the measure in the open disc can be dropped: `μ` is a reverse Carleson measure if
and only if its restriction to the circle is one. -/
theorem reverseCarleson_iff_restrict_sphere (hp : 1 < p) (hμ : μ (closedBall 0 1)ᶜ = 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, IsHardy p f → ContinuousOn f (closedBall 0 1) →
        ENNReal.ofReal C * hardyNorm p f ^ p ≤ ∫⁻ z, ‖f z‖ₑ ^ p ∂μ) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, IsHardy p f → ContinuousOn f (closedBall 0 1) →
        ENNReal.ofReal C * hardyNorm p f ^ p ≤ ∫⁻ z in sphere 0 1, ‖f z‖ₑ ^ p ∂μ := by
  have hμ' : μ.restrict (sphere 0 1) (closedBall 0 1)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans hμ.le) zero_le
  have h₁ := (theorem2_1 hp hμ).out 1 4
  have h₂ := (theorem2_1 hp hμ').out 1 4
  rw [Measure.restrict_restrict isClosed_sphere.measurableSet, inter_self] at h₂
  exact h₁.trans h₂.symm

end ReverseCarleson

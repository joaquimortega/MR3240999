/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Clark
public import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Radial limits at almost every point of the Clark measure

Let `σ` be the Clark measure of the inner function `θ`. Then `θ(r ζ) → 1` as `r → 1⁻` for
`σ`-almost every `ζ` (`IsClarkMeasure.ae_tendsto_radial`). Hartmann, Massaneda, Nicolau and
Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces*, MR3240999, use this in the proof of
Theorem 3.1.

The proof works with the Poisson integral `P = (1 - |θ|²) / |1 - θ|²` of `σ`. Along a sequence of
radii `P → 0` at Lebesgue-almost every point, so `σ` is singular with respect to the Lebesgue
measure `m` of the circle. By the Besicovitch differentiation theorem `m(B) / σ(B) → 0` for the
small balls `B` around `σ`-almost every point, so `P → ∞` there, and `|1 - θ| ≤ 2 / P`.

## Implementation notes

* `Circle` has no Besicovitch covering property, so the measures are pushed to `ℂ`; only the lower
  bound `m(B(ζ, δ)) ≥ δ / π` for the Lebesgue measure `m` of the circle is used.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {θ : ℂ → ℂ} {σ : Measure Circle}

/-- The Poisson integral of the Clark measure of `θ`, as a function of `θ`. -/
private def poissonRe (θ : ℂ → ℂ) (z : ℂ) : ℝ := (1 - ‖θ z‖ ^ 2) / ‖1 - θ z‖ ^ 2

/-- The normalized Lebesgue measure of the circle, as a measure on `ℂ`. -/
private def circleLebesgue : Measure ℂ :=
  AddCircle.haarAddCircle.map fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)

private lemma measurable_toCircle_coe :
    Measurable fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ) :=
  (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable

private instance : IsFiniteMeasure circleLebesgue :=
  inferInstanceAs (IsFiniteMeasure (AddCircle.haarAddCircle.map _))

/-- The measure of a small ball around a point of the circle, from below. -/
private lemma div_pi_le_circleLebesgue_closedBall (t : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ ≤ π) :
    δ / π ≤ circleLebesgue.real (closedBall (AddCircle.toCircle t : ℂ) δ) := by
  rw [circleLebesgue, map_measureReal_apply measurable_toCircle_coe measurableSet_closedBall]
  have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have h2 : volume.real (closedBall t (δ / (2 * π))) = δ / π := by
    rw [measureReal_def, AddCircle.volume_closedBall, min_eq_right,
      ENNReal.toReal_ofReal (by positivity)]
    · field_simp
    · rw [mul_div_assoc', div_le_one (by positivity)]
      linarith
  rw [← h2, h1]
  refine measureReal_mono fun s hs ↦ ?_
  rw [mem_preimage, mem_closedBall, dist_eq_norm]
  rw [mem_closedBall, dist_eq_norm] at hs
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t)
  set v : ℝ := u - round u with hv
  have hvst : (v : UnitAddCircle) = s - t := by
    rw [← hu, hv, AddCircle.coe_sub]
    have : ((round u : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round u, by simp⟩
    rw [this, sub_zero]
  have hnorm : ‖s - t‖ = |v| := by
    rw [← hu, UnitAddCircle.norm_eq]
  have hs' : s = t + (v : UnitAddCircle) := by rw [hvst]; abel
  have e : (AddCircle.toCircle s : ℂ) - AddCircle.toCircle t
      = AddCircle.toCircle t * (Complex.exp (Complex.I * (2 * π * v : ℝ)) - 1) := by
    have e1 : (AddCircle.toCircle (v : UnitAddCircle) : ℂ)
        = Complex.exp (Complex.I * (2 * π * v : ℝ)) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, mul_comm Complex.I]
    rw [hs', AddCircle.toCircle_add, Circle.coe_mul, e1]
    ring
  rw [e, norm_mul, Circle.norm_coe, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, ← hnorm]
  rw [le_div_iff₀ Real.two_pi_pos] at hs
  linarith

/-- A point of radius `r < 1` on the ray of a point of the circle is in the disc. -/
private lemma ofReal_mul_coe_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ζ : Circle) :
    (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
  simp [abs_of_nonneg hr0, hr1]

/-- The lower bound of the Poisson integral at `r ζ` by the measure of the ball `B(ζ, 1 - r)`. -/
private lemma measureReal_closedBall_div_le (hσ : IsClarkMeasure θ σ) (ζ : Circle) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (σ.map fun τ : Circle ↦ (τ : ℂ)).real (closedBall (ζ : ℂ) (1 - r)) / (4 * (1 - r)) ≤
      poissonRe θ (r * ζ) := by
  have := hσ.isFiniteMeasure
  have hP : poissonRe θ (r * ζ)
      = ∫ τ : Circle, (1 - ‖(r : ℂ) * ζ‖ ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2 ∂σ := by
    rw [← hσ.re_eq (ofReal_mul_coe_mem_ball hr0 hr1 ζ), re_add_div_sub, norm_one, one_pow,
      poissonRe]
  have hn : ‖(r : ℂ) * ζ‖ = r := by simp [abs_of_nonneg hr0]
  have hne : ∀ τ : Circle, (τ : ℂ) - r * ζ ≠ 0 := fun τ h ↦ by
    have := congrArg norm (sub_eq_zero.1 h)
    rw [Circle.norm_coe, hn] at this
    linarith
  have hvc : Continuous fun τ : Circle ↦ (τ : ℂ) := continuous_subtypeVal
  rw [map_measureReal_apply hvc.measurable measurableSet_closedBall, hP, hn]
  set B : Set Circle := (fun τ : Circle ↦ (τ : ℂ)) ⁻¹' closedBall (ζ : ℂ) (1 - r) with hB
  have hBm : MeasurableSet B := measurableSet_closedBall.preimage hvc.measurable
  have hc : Continuous fun τ : Circle ↦ (1 - r ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2 :=
    continuous_const.div ((continuous_subtypeVal.sub continuous_const).norm.pow 2)
      fun τ ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hne τ))
  have hi : Integrable (fun τ : Circle ↦ (1 - r ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2) σ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∀ τ : Circle, 0 ≤ (1 - r ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2 := fun τ ↦
    div_nonneg (by nlinarith) (sq_nonneg _)
  refine le_trans ?_ (setIntegral_le_integral (s := B) hi (.of_forall h0))
  have h1 : ∫ _ in B, 1 / (4 * (1 - r)) ∂σ ≤
      ∫ τ in B, (1 - r ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2 ∂σ := by
    refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hBm
      fun τ hτ ↦ ?_
    rw [hB, mem_preimage, mem_closedBall, dist_eq_norm] at hτ
    have h2 : ‖(τ : ℂ) - r * ζ‖ ≤ 2 * (1 - r) := by
      have e : (τ : ℂ) - r * ζ = ((τ : ℂ) - ζ) + ((1 - r : ℝ) : ℂ) * ζ := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h3 : 0 < ‖(τ : ℂ) - r * ζ‖ := norm_pos_iff.2 (hne τ)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [div_le_div_iff₀ (by linarith) (by positivity), one_mul]
    nlinarith [mul_nonneg hr0 (sq_nonneg (1 - r))]
  rwa [setIntegral_const, smul_eq_mul, mul_one_div] at h1

/-- The function `1 - θ` is the difference of the Szegő kernel at `0`, which is the constant `1`,
and its product with `θ`; so it is in `H²`. -/
theorem diskFunction_one_sub_innerMul (hθ : IsInner θ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩ -
        innerMul hθ (HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩)).diskFunction z =
      1 - θ z := by
  set one : HardySpace := HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩ with hone
  have e1 : one.diskFunction z = 1 := by
    rw [hone, HardySpace.diskFunction_reproducingKernel _ (mem_ball_zero_iff.1 hz)]
    simp
  have e2 := map_sub (HardySpace.diskEvaluation ⟨z, hz⟩) one (innerMul hθ one)
  simp only [HardySpace.diskEvaluation_apply] at e2
  rw [e2, diskFunction_innerMul hθ one hz]
  simp [e1]

/-- A function of `H²` has radial limits almost everywhere along a sequence of radii. -/
private lemma exists_seq_tendsto_ae_diskFunction (x : HardySpace) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝[<] 1) ∧ (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧
      ∀ᵐ t ∂AddCircle.haarAddCircle,
        Tendsto (fun n ↦ x.diskFunction (ρ n * AddCircle.toCircle t)) atTop
          (𝓝 ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) := by
  obtain ⟨u, -, hu, hulim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hul : Tendsto u atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hulim, .of_forall fun n ↦ (hu n).2⟩
  have hmeas : TendstoInMeasure AddCircle.haarAddCircle
      (fun (n : ℕ) (t : UnitAddCircle) ↦ x.diskFunction (u n * AddCircle.toCircle t)) atTop
      (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (x.tendsto_eLpNorm_diskFunction_sub.comp hul)
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  exact ⟨u ∘ ns, hul.comp hns.tendsto_atTop, fun n ↦ hu (ns n), hae⟩

/-- Along a sequence of radii, the Poisson integral of the Clark measure tends to `0` at almost
every point for the Lebesgue measure. -/
private lemma exists_seq_tendsto_ae_poissonRe_zero (hθ : IsInner θ)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, θ z ≠ 1) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝[<] 1) ∧ (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧
      ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 1)),
        Tendsto (fun n ↦ poissonRe θ (ρ n * AddCircle.toCircle t)) atTop (𝓝 0) := by
  set one : HardySpace := HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩
  set x : HardySpace := one - innerMul hθ one
  have hx : EqOn x.diskFunction (fun z ↦ 1 - θ z) (ball 0 1) := fun z hz ↦
    diskFunction_one_sub_innerMul hθ hz
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 := hx (mem_ball_self one_pos)
    rw [h, HardySpace.diskFunction_zero] at h0
    exact h1 0 (mem_ball_self one_pos) (sub_eq_zero.1 h0.symm).symm
  obtain ⟨ρ, hρ, hρI, hae⟩ := exists_seq_tendsto_ae_diskFunction x
  refine ⟨ρ, hρ, hρI, ?_⟩
  filter_upwards [hae, HardySpace.ae_ne_zero hx0, hθ.tendsto_norm] with t htx ht0 htθ
  have hnum := ((htθ.comp hρ).pow 2).const_sub 1
  have hden : Tendsto (fun n ↦ ‖1 - θ (ρ n * AddCircle.toCircle t)‖ ^ 2) atTop
      (𝓝 (‖(x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2)) := by
    refine (htx.norm.pow 2).congr fun n ↦ ?_
    rw [hx (ofReal_mul_coe_mem_ball (hρI n).1.le (hρI n).2 _)]
  have := hnum.div hden (pow_ne_zero 2 (norm_ne_zero_iff.2 ht0))
  rw [one_pow, sub_self, zero_div] at this
  exact this

private lemma tendsto_one_sub_nhdsLT :
    Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (tendsto_id.const_sub (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    exact sub_pos.2 hr

/-- The Clark measure is singular with respect to the Lebesgue measure of the circle. -/
private lemma mutuallySingular_circleLebesgue (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, θ z ≠ 1) :
    (σ.map fun τ : Circle ↦ (τ : ℂ)) ⟂ₘ circleLebesgue := by
  have := hσ.isFiniteMeasure
  set ν : Measure ℂ := σ.map (fun τ : Circle ↦ (τ : ℂ))
  obtain ⟨ρ, hρ, hρI, hae⟩ := exists_seq_tendsto_ae_poissonRe_zero hθ h1
  refine (Measure.rnDeriv_eq_zero ν circleLebesgue).1 ?_
  have hB := Besicovitch.ae_tendsto_rnDeriv ν circleLebesgue
  have hset : MeasurableSet {y : ℂ | ν.rnDeriv circleLebesgue y = 0} :=
    Measure.measurable_rnDeriv ν circleLebesgue (measurableSet_singleton 0)
  change ∀ᵐ y ∂circleLebesgue, ν.rnDeriv circleLebesgue y = 0
  unfold circleLebesgue at hB hset ⊢
  rw [ae_map_iff measurable_toCircle_coe.aemeasurable hset]
  filter_upwards [ae_of_ae_map measurable_toCircle_coe.aemeasurable hB, hae] with t htB hP0
  rw [← circleLebesgue] at htB ⊢
  set z : ℂ := (AddCircle.toCircle t : ℂ) with hz
  have hq : Tendsto (fun n ↦ ν (closedBall z (1 - ρ n)) / circleLebesgue (closedBall z (1 - ρ n)))
      atTop (𝓝 0) := by
    have hup : Tendsto (fun n ↦ ENNReal.ofReal (4 * π * poissonRe θ (ρ n * z)))
        atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hP0.const_mul (4 * π))
      rwa [mul_zero, ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
    have hn := hρI n
    have hd0 : 0 < 1 - ρ n := by linarith [hn.2]
    have hdπ : 1 - ρ n ≤ π := by linarith [hn.1, Real.pi_gt_three]
    have h2 : ν.real (closedBall z (1 - ρ n)) / (4 * (1 - ρ n)) ≤ poissonRe θ (ρ n * z) :=
      measureReal_closedBall_div_le hσ (AddCircle.toCircle t) hn.1.le hn.2
    have h3 := div_pi_le_circleLebesgue_closedBall t hd0 hdπ
    rw [← hz] at h3
    have hP' : 0 ≤ poissonRe θ (ρ n * z) :=
      le_trans (div_nonneg measureReal_nonneg (by linarith)) h2
    rw [div_le_iff₀ (by linarith)] at h2
    rw [div_le_iff₀ Real.pi_pos] at h3
    have h5 : ν.real (closedBall z (1 - ρ n)) ≤
        4 * π * poissonRe θ (ρ n * z) * circleLebesgue.real (closedBall z (1 - ρ n)) := by
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hP')
      linarith
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_measureReal (measure_ne_top ν _),
      ← ofReal_measureReal (measure_ne_top circleLebesgue _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h5
  exact tendsto_nhds_unique (htB.comp (tendsto_one_sub_nhdsLT.comp hρ)) hq

/-- The Poisson integral of the Clark measure tends to `∞` at almost every point for this
measure. -/
private lemma ae_tendsto_poissonRe_atTop (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, θ z ≠ 1) :
    ∀ᵐ ζ : Circle ∂σ, Tendsto (fun r : ℝ ↦ poissonRe θ (r * ζ)) (𝓝[<] 1) atTop := by
  have := hσ.isFiniteMeasure
  have hvc : Continuous fun τ : Circle ↦ (τ : ℂ) := continuous_subtypeVal
  have hvm : Measurable fun τ : Circle ↦ (τ : ℂ) := hvc.measurable
  set ν : Measure ℂ := σ.map (fun τ : Circle ↦ (τ : ℂ))
  have hsing : ν ⟂ₘ circleLebesgue := mutuallySingular_circleLebesgue hθ hσ h1
  have hB := Besicovitch.ae_tendsto_rnDeriv circleLebesgue ν
  have h0 : circleLebesgue.rnDeriv ν =ᵐ[ν] 0 :=
    (Measure.rnDeriv_eq_zero circleLebesgue ν).2 hsing.symm
  filter_upwards [ae_of_ae_map hvm.aemeasurable (hB.and h0)] with ζ ⟨hlim, hz⟩
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective ζ
  rw [AddCircle.homeomorphCircle_apply] at ht
  rw [hz, Pi.zero_apply] at hlim
  refine tendsto_atTop.2 fun C ↦ ?_
  set D : ℝ := 4 * π * (|C| + 1) with hD
  have hD0 : 0 < D := by positivity
  have hev := (hlim.comp tendsto_one_sub_nhdsLT).eventually_lt_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal D⁻¹ from ENNReal.ofReal_pos.2 (inv_pos.2 hD0))
  filter_upwards [hev, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr1 hr2
  have hd0 : 0 < 1 - r := by linarith [hr2.2]
  have hdπ : 1 - r ≤ π := by linarith [hr2.1, Real.pi_gt_three]
  have h3 := div_pi_le_circleLebesgue_closedBall t hd0 hdπ
  rw [ht] at h3
  have h5 : circleLebesgue.real (closedBall (ζ : ℂ) (1 - r))
      ≤ D⁻¹ * ν.real (closedBall (ζ : ℂ) (1 - r)) := by
    have h6 : circleLebesgue (closedBall (ζ : ℂ) (1 - r))
        ≤ ENNReal.ofReal D⁻¹ * ν (closedBall (ζ : ℂ) (1 - r)) :=
      (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
        (Or.inr (ENNReal.ofReal_pos.2 (inv_pos.2 hD0)).ne')).1 hr1.le
    have h7 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) h6
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hD0.le)] at h7
  rw [inv_mul_eq_div, le_div_iff₀ hD0] at h5
  rw [div_le_iff₀ Real.pi_pos] at h3
  have h8 : ν.real (closedBall (ζ : ℂ) (1 - r)) / (4 * (1 - r)) ≤ poissonRe θ (r * ζ) :=
    measureReal_closedBall_div_le hσ ζ hr2.1.le hr2.2
  refine le_trans ?_ h8
  rw [le_div_iff₀ (by linarith)]
  have h9 : C * (4 * (1 - r)) ≤ (|C| + 1) * (4 * (1 - r)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by linarith)
  have h10 : (|C| + 1) * (4 * (1 - r)) ≤
      (|C| + 1) * (4 * (circleLebesgue.real (closedBall (ζ : ℂ) (1 - r)) * π)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have : (|C| + 1) * (4 * (circleLebesgue.real (closedBall (ζ : ℂ) (1 - r)) * π))
      = circleLebesgue.real (closedBall (ζ : ℂ) (1 - r)) * D := by
    rw [hD]
    ring
  linarith

/-- **Radial limits for the Clark measure**: `θ(r ζ) → 1` for `σ`-almost every `ζ`. -/
theorem IsClarkMeasure.ae_tendsto_radial (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ) :
    ∀ᵐ ζ : Circle ∂σ, Tendsto (fun r : ℝ ↦ θ (r * ζ)) (𝓝[<] 1) (𝓝 1) := by
  rcases hθ.eqOn_one_or_ne_one with h1 | h1
  · rw [hσ.eq_zero_of_eqOn_one h1, ae_zero]
    exact eventually_bot
  filter_upwards [ae_tendsto_poissonRe_atTop hθ hσ h1] with ζ hP
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hP.const_div_atTop 2)
  filter_upwards [hP.eventually_gt_atTop 0, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr1 hr2
  have hz := ofReal_mul_coe_mem_ball hr2.1.le hr2.2 ζ
  have h3 : 0 < ‖1 - θ (r * ζ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (h1 _ hz).symm)
  have h4 : poissonRe θ (r * ζ) * ‖1 - θ (r * ζ)‖ ≤ 2 := by
    have h5 := hθ.norm_le_one _ hz
    have h6 := norm_sub_norm_le (1 : ℂ) (θ (r * ζ))
    rw [norm_one] at h6
    rw [poissonRe, div_mul_eq_mul_div, div_le_iff₀ (pow_pos h3 2)]
    have h7 : 1 - ‖θ (r * ζ)‖ ^ 2 ≤ 2 * ‖1 - θ (r * ζ)‖ := by
      nlinarith [norm_nonneg (θ (r * ζ))]
    nlinarith [mul_le_mul_of_nonneg_right h7 h3.le]
  rw [norm_sub_rev, le_div_iff₀ hr1, mul_comm]
  exact h4

end ReverseCarleson

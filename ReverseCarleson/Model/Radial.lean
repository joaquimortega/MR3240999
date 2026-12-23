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

The Clark measure is singular, and `θ` has radial limit `1` at almost every point of it.

## Implementation notes

* `Circle` has no Besicovitch covering property, so the measures are pushed to `ℂ`; only the lower
  bound `m(B(ζ, δ)) ≥ δ / π` for the Lebesgue measure `m` of the circle is used.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {θ : ℂ → ℂ} {σ : Measure Circle}

/-- The measure of a small ball around a point of the circle, from below. -/
private lemma le_map_haarAddCircle_closedBall (t : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ ≤ π) :
    ENNReal.ofReal (δ / π) ≤ (AddCircle.haarAddCircle.map
      fun s : UnitAddCircle ↦ (AddCircle.toCircle s : ℂ))
        (closedBall (AddCircle.toCircle t : ℂ) δ) := by
  have hm : Measurable fun s : UnitAddCircle ↦ (AddCircle.toCircle s : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  rw [Measure.map_apply hm measurableSet_closedBall]
  have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have h2 : volume (closedBall t (δ / (2 * π))) = ENNReal.ofReal (δ / π) := by
    rw [AddCircle.volume_closedBall, min_eq_right]
    · congr 1
      field_simp
    · rw [mul_div_assoc', div_le_one (by positivity)]
      linarith
  rw [← h2, h1]
  refine measure_mono fun s hs ↦ ?_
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

/-- The lower bound of the Poisson integral at `r ζ` by the measure of the ball `B(ζ, 1 - r)`. -/
private lemma measureReal_closedBall_div_le (σ : Measure Circle) [IsFiniteMeasure σ]
    (ζ : Circle) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    σ.real ((fun τ : Circle ↦ (τ : ℂ)) ⁻¹' closedBall (ζ : ℂ) (1 - r)) / (4 * (1 - r)) ≤
      ∫ τ : Circle, (1 - ‖(r : ℂ) * ζ‖ ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2 ∂σ := by
  have hn : ‖(r : ℂ) * ζ‖ = r := by simp [abs_of_nonneg hr0]
  have hne : ∀ τ : Circle, (τ : ℂ) - r * ζ ≠ 0 := fun τ h ↦ by
    have := congrArg norm (sub_eq_zero.1 h)
    rw [Circle.norm_coe, hn] at this
    linarith
  have hvc : Continuous fun τ : Circle ↦ (τ : ℂ) := continuous_subtypeVal
  set B : Set Circle := (fun τ : Circle ↦ (τ : ℂ)) ⁻¹' closedBall (ζ : ℂ) (1 - r) with hB
  have hBm : MeasurableSet B := measurableSet_closedBall.preimage hvc.measurable
  have hc : Continuous fun τ : Circle ↦ (1 - r ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2 :=
    continuous_const.div ((continuous_subtypeVal.sub continuous_const).norm.pow 2)
      fun τ ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hne τ))
  have hi : Integrable (fun τ : Circle ↦ (1 - r ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2) σ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∀ τ : Circle, 0 ≤ (1 - r ^ 2) / ‖(τ : ℂ) - r * ζ‖ ^ 2 := fun τ ↦
    div_nonneg (by nlinarith) (sq_nonneg _)
  rw [hn]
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

/-- **Radial limits for the Clark measure**: `θ(r ζ) → 1` for `σ`-almost every `ζ`. -/
theorem IsClarkMeasure.ae_tendsto_radial (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ) :
    ∀ᵐ ζ : Circle ∂σ, Tendsto (fun r : ℝ ↦ θ (r * ζ)) (𝓝[<] 1) (𝓝 1) := by
  have := hσ.isFiniteMeasure
  rcases hθ.eqOn_one_or_ne_one with h1 | h1
  · rw [hσ.eq_zero_of_eqOn_one h1, ae_zero]
    exact eventually_bot
  set e : UnitAddCircle → ℂ := fun t ↦ (AddCircle.toCircle t : ℂ) with he
  have hem : Measurable e :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  have hvc : Continuous fun τ : Circle ↦ (τ : ℂ) := continuous_subtypeVal
  have hvm : Measurable fun τ : Circle ↦ (τ : ℂ) := hvc.measurable
  set μ : Measure ℂ := AddCircle.haarAddCircle.map e with hμ
  set ν : Measure ℂ := σ.map (fun τ : Circle ↦ (τ : ℂ))
  set P : ℂ → ℝ := fun z ↦ (1 - ‖θ z‖ ^ 2) / ‖1 - θ z‖ ^ 2 with hP
  have hPσ : ∀ z ∈ ball (0 : ℂ) 1,
      P z = ∫ τ : Circle, (1 - ‖z‖ ^ 2) / ‖(τ : ℂ) - z‖ ^ 2 ∂σ := fun z hz ↦ by
    rw [← hσ.re_eq hz, re_add_div_sub, norm_one, one_pow]
  have hmem : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ζ : Circle, (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 :=
    fun r hr0 hr1 ζ ↦ by simp [abs_of_nonneg hr0, hr1]
  have hBν : ∀ (x : ℂ) (δ : ℝ),
      ν (closedBall x δ) = σ ((fun τ : Circle ↦ (τ : ℂ)) ⁻¹' closedBall x δ) :=
    fun x δ ↦ Measure.map_apply hvm measurableSet_closedBall
  have hstar : ∀ (ζ : Circle) (r : ℝ), 0 ≤ r → r < 1 →
      ν.real (closedBall (ζ : ℂ) (1 - r)) / (4 * (1 - r)) ≤ P (r * ζ) := by
    intro ζ r hr0 hr1
    rw [hPσ _ (hmem r hr0 hr1 ζ), measureReal_def, hBν]
    exact measureReal_closedBall_div_le σ ζ hr0 hr1
  have hδ : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (tendsto_id.const_sub (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
      exact sub_pos.2 hr
  have hμpos : ∀ (t : UnitAddCircle) (δ : ℝ), 0 < δ → δ ≤ π →
      δ / π ≤ μ.real (closedBall (e t) δ) := fun t δ h0 hπ ↦ by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) (le_map_haarAddCircle_closedBall t h0 hπ)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  -- `σ` is singular with respect to the Lebesgue measure of the circle
  obtain ⟨x, hx, -⟩ := exists_mul_bounded (G := fun z ↦ 1 - θ z)
    (hθ.differentiableOn.const_sub 1) (M := 2) (fun z hz ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [hθ.norm_le_one z hz])
    (HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩)
  have hx' : EqOn x.diskFunction (fun z ↦ 1 - θ z) (ball 0 1) := fun z hz ↦ by
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [hx hz]
    simp [HardySpace.diskFunction_reproducingKernel _ hz']
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 := hx' (mem_ball_self one_pos)
    rw [h, HardySpace.diskFunction_zero] at h0
    exact h1 0 (mem_ball_self one_pos) (sub_eq_zero.1 h0.symm).symm
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  obtain ⟨ρ, hρ, hρI, hae⟩ : ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝[<] 1) ∧
      (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧ ∀ᵐ t ∂AddCircle.haarAddCircle,
        Tendsto (fun n ↦ x.diskFunction (ρ n * AddCircle.toCircle t)) atTop
          (𝓝 ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) := by
    obtain ⟨u, -, hu, hulim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
    have hul : Tendsto u atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hulim, .of_forall fun n ↦ (hu n).2⟩
    have hmeas : TendstoInMeasure AddCircle.haarAddCircle
        (fun (n : ℕ) (t : UnitAddCircle) ↦ x.diskFunction (u n * AddCircle.toCircle t)) atTop
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
        (x.tendsto_eLpNorm_diskFunction_sub.comp hul)
    obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
    exact ⟨u ∘ ns, hul.comp hns.tendsto_atTop, fun n ↦ hu (ns n), hae⟩
  have hsing : ν ⟂ₘ μ := by
    refine (Measure.rnDeriv_eq_zero ν μ).1 ?_
    have hB := Besicovitch.ae_tendsto_rnDeriv ν μ
    have hset : MeasurableSet {y : ℂ | ν.rnDeriv μ y = 0} :=
      Measure.measurable_rnDeriv ν μ (measurableSet_singleton 0)
    change ∀ᵐ y ∂μ, ν.rnDeriv μ y = 0
    rw [hμ, ae_map_iff hem.aemeasurable hset]
    filter_upwards [ae_of_ae_map hem.aemeasurable hB, hae,
      HardySpace.ae_ne_zero hx0, hθ.tendsto_norm] with t htB htx ht0 htθ
    have hP0 : Tendsto (fun n ↦ P (ρ n * AddCircle.toCircle t)) atTop (𝓝 0) := by
      have hnum := ((htθ.comp hρ).pow 2).const_sub 1
      have hden : Tendsto (fun n ↦ ‖1 - θ (ρ n * AddCircle.toCircle t)‖ ^ 2) atTop
          (𝓝 (‖(x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2)) := by
        refine (htx.norm.pow 2).congr' ?_
        refine .of_forall fun n ↦ ?_
        dsimp only
        rw [hx' (hmem _ (hρI n).1.le (hρI n).2 _)]
      have := hnum.div hden (pow_ne_zero 2 (norm_ne_zero_iff.2 ht0))
      rw [one_pow, sub_self, zero_div] at this
      exact this
    have hq : Tendsto (fun n ↦ ν (closedBall (e t) (1 - ρ n)) / μ (closedBall (e t) (1 - ρ n)))
        atTop (𝓝 0) := by
      have hup : Tendsto (fun n ↦ ENNReal.ofReal (4 * π * P (ρ n * AddCircle.toCircle t)))
          atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (hP0.const_mul (4 * π))
        rwa [mul_zero, ENNReal.ofReal_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (.of_forall fun _ ↦ zero_le) ?_
      refine .of_forall fun n ↦ ?_
      have hn := hρI n
      have hd0 : 0 < 1 - ρ n := by linarith [hn.2]
      have hdπ : 1 - ρ n ≤ π := by linarith [hn.1, Real.pi_gt_three]
      have h2 := hstar (AddCircle.toCircle t) (ρ n) hn.1.le hn.2
      have h3 := hμpos t _ hd0 hdπ
      have h4 : 0 < μ.real (closedBall (e t) (1 - ρ n)) := lt_of_lt_of_le (by positivity) h3
      have hP' : 0 ≤ P (ρ n * AddCircle.toCircle t) :=
        le_trans (div_nonneg measureReal_nonneg (by linarith)) h2
      rw [div_le_iff₀ (by linarith)] at h2
      rw [div_le_iff₀ Real.pi_pos] at h3
      have h5 : ν.real (closedBall (e t) (1 - ρ n)) ≤
          4 * π * P (ρ n * AddCircle.toCircle t) * μ.real (closedBall (e t) (1 - ρ n)) := by
        refine h2.trans ?_
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hP')
        linarith
      refine ENNReal.div_le_of_le_mul ?_
      rw [← ofReal_measureReal (measure_ne_top ν _), ← ofReal_measureReal (measure_ne_top μ _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h5
    have hδρ := hδ.comp hρ
    exact tendsto_nhds_unique (htB.comp hδρ) hq
  -- `P(r ζ) → ∞` for `σ`-almost every `ζ`
  have hB := Besicovitch.ae_tendsto_rnDeriv μ ν
  have h0 : μ.rnDeriv ν =ᵐ[ν] 0 := (Measure.rnDeriv_eq_zero μ ν).2 hsing.symm
  have hAE := ae_of_ae_map hvm.aemeasurable (hB.and h0)
  have hsupp : ∀ᵐ ζ : Circle ∂σ, ∃ t, AddCircle.toCircle t = ζ :=
    .of_forall fun ζ ↦ by
      obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective ζ
      exact ⟨t, by rwa [AddCircle.homeomorphCircle_apply] at ht⟩
  filter_upwards [hAE, hsupp] with ζ ⟨hlim, hz⟩ ⟨t, ht⟩
  rw [hz, Pi.zero_apply] at hlim
  have hPtop : Tendsto (fun r : ℝ ↦ P (r * ζ)) (𝓝[<] 1) atTop := by
    refine tendsto_atTop.2 fun C ↦ ?_
    set D : ℝ := 4 * π * (|C| + 1) with hD
    have hD0 : 0 < D := by positivity
    have hev := (hlim.comp hδ).eventually_lt_const
      (show (0 : ℝ≥0∞) < ENNReal.ofReal D⁻¹ from ENNReal.ofReal_pos.2 (inv_pos.2 hD0))
    filter_upwards [hev, hr] with r hr1 hr2
    have hd0 : 0 < 1 - r := by linarith [hr2.2]
    have hdπ : 1 - r ≤ π := by linarith [hr2.1, Real.pi_gt_three]
    have h3 := hμpos t _ hd0 hdπ
    rw [he] at h3
    simp only [ht] at h3
    have h4 : 0 < μ.real (closedBall (ζ : ℂ) (1 - r)) := lt_of_lt_of_le (by positivity) h3
    have h5 : μ.real (closedBall (ζ : ℂ) (1 - r))
        ≤ D⁻¹ * ν.real (closedBall (ζ : ℂ) (1 - r)) := by
      have h6 : μ (closedBall (ζ : ℂ) (1 - r))
          ≤ ENNReal.ofReal D⁻¹ * ν (closedBall (ζ : ℂ) (1 - r)) :=
        (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
          (Or.inr (ENNReal.ofReal_pos.2 (inv_pos.2 hD0)).ne')).1 hr1.le
      have h7 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) h6
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hD0.le)] at h7
    rw [inv_mul_eq_div, le_div_iff₀ hD0] at h5
    rw [div_le_iff₀ Real.pi_pos] at h3
    have h8 := hstar ζ r hr2.1.le hr2.2
    refine le_trans ?_ h8
    rw [le_div_iff₀ (by linarith)]
    have h9 : C * (4 * (1 - r)) ≤ (|C| + 1) * (4 * (1 - r)) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by linarith)
    have h10 : (|C| + 1) * (4 * (1 - r)) ≤
        (|C| + 1) * (4 * (μ.real (closedBall (ζ : ℂ) (1 - r)) * π)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : (|C| + 1) * (4 * (μ.real (closedBall (ζ : ℂ) (1 - r)) * π))
        = μ.real (closedBall (ζ : ℂ) (1 - r)) * D := by
      rw [hD]
      ring
    linarith
  -- conclusion
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun r : ℝ ↦ 2 / P (r * ζ)) (𝓝[<] 1) (𝓝 0) :=
    hPtop.const_div_atTop 2
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h2
  filter_upwards [hPtop.eventually_gt_atTop 0, hr] with r hr1 hr2
  have hz' := hmem r hr2.1.le hr2.2 ζ
  have h3 : 0 < ‖1 - θ (r * ζ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (h1 _ hz').symm)
  have h4 : P (r * ζ) * ‖1 - θ (r * ζ)‖ ≤ 2 := by
    have h5 := hθ.norm_le_one _ hz'
    have h6 := norm_sub_norm_le (1 : ℂ) (θ (r * ζ))
    rw [norm_one] at h6
    simp only [hP]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos h3 2)]
    have h7 : 1 - ‖θ (r * ζ)‖ ^ 2 ≤ 2 * ‖1 - θ (r * ζ)‖ := by
      nlinarith [norm_nonneg (θ (r * ζ))]
    nlinarith [mul_le_mul_of_nonneg_right h7 h3.le]
  rw [norm_sub_rev, le_div_iff₀ hr1, mul_comm]
  exact h4

end ReverseCarleson

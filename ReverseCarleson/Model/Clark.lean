/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Inner
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
public import TauCeti.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Integral.Circle.Haar
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Clark measures

The Clark measure `σ` of an inner function `θ`, and the isometric embedding of `K_θ` in `L²(σ)`.

## Implementation notes

* The case `θ ≡ 1` in the disc (the measure is then `0` and `K_θ = 0`) is treated first.
* SIMPLIFICATION: in `integral_norm_sq` the triangle inequality in `L²` is replaced by
  `|b + c|² ≤ (1 + δ) |b|² + (1 + δ⁻¹) |c|²`, which avoids square roots.
* `exists_embedding_smul` is the embedding followed by the multiplication by a unimodular function;
  it gives both `exists_embedding` and the embedding of `K_Θ` in `Model/Origin`. The pairs
  `(f, G₁ + G₂)` form a submodule, so that no choice of `G₁`, `G₂` is needed.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {θ : ℂ → ℂ} {σ : Measure Circle}

/-- `σ` is the Clark measure of `θ`: `Re ((1 + θ) / (1 - θ))` is the Poisson integral of `σ`. -/
@[expose] def IsClarkMeasure (θ : ℂ → ℂ) (σ : Measure Circle) : Prop :=
  IsFiniteMeasure σ ∧ ∀ z ∈ ball (0 : ℂ) 1,
    ((1 + θ z) / (1 - θ z)).re = ∫ ζ : Circle, (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2 ∂σ

/-- `G` is in the disc algebra. -/
@[expose] def InDiscAlgebra (G : ℂ → ℂ) : Prop :=
  ContinuousOn G (closedBall 0 1) ∧ DifferentiableOn ℂ G (ball 0 1)

/-! ### Helpers -/

/-- `Re ((u + v) / (u - v)) = (|u|² - |v|²) / |u - v|²`. -/
theorem re_add_div_sub (u v : ℂ) :
    ((u + v) / (u - v)).re = (‖u‖ ^ 2 - ‖v‖ ^ 2) / ‖u - v‖ ^ 2 := by
  rw [Complex.div_re, ← add_div]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im]
  congr 1
  ring

/-- The real part of the Herglotz transform of a finite measure is its Poisson integral. -/
theorem re_herglotzTransform_eq_integral (σ : Measure Circle) [IsFiniteMeasure σ] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (σ.herglotzTransform z).re = ∫ ζ : Circle, (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2 ∂σ := by
  have hz' : z ∉ sphere (0 : ℂ) 1 := Set.disjoint_left.1 sphere_disjoint_ball.symm hz
  have hi : Integrable (fun ζ : Circle ↦ ((ζ : ℂ) + z) / ((ζ : ℂ) - z)) σ :=
    (continuous_herglotzRieszKernel_circle hz').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Measure.herglotzTransform_def, ← RCLike.re_eq_complex_re, ← integral_re hi]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp [re_add_div_sub]

/-- A Clark measure is finite. -/
theorem IsClarkMeasure.isFiniteMeasure (hσ : IsClarkMeasure θ σ) : IsFiniteMeasure σ := hσ.left

/-- The defining identity of a Clark measure. -/
theorem IsClarkMeasure.re_eq (hσ : IsClarkMeasure θ σ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((1 + θ z) / (1 - θ z)).re = ∫ ζ : Circle, (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2 ∂σ :=
  hσ.right z hz

/-- An inner function is the constant `1` in the disc, or never takes the value `1` there. -/
theorem IsInner.eqOn_one_or_ne_one (hθ : IsInner θ) :
    EqOn θ 1 (ball 0 1) ∨ ∀ z ∈ ball (0 : ℂ) 1, θ z ≠ 1 := by
  by_cases h : ∀ z ∈ ball (0 : ℂ) 1, θ z ≠ 1
  · exact Or.inr h
  push Not at h
  obtain ⟨z, hz, h1⟩ := h
  have hmax : IsMaxOn (norm ∘ θ) (ball 0 1) z := fun w hw ↦ by
    simpa [h1] using hθ.norm_le_one w hw
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hθ.differentiableOn hz hmax
  exact Or.inl fun w hw ↦ by simpa [h1] using this hw

/-- If `θ` is the constant `1` in the disc, its model space is `0`. -/
theorem eq_zero_of_mem_modelSpace_of_eqOn_one (h1 : EqOn θ 1 (ball 0 1)) {f : HardySpace}
    (hf : f ∈ modelSpace θ) : f = 0 := by
  have hm : f ∈ innerMultiples θ :=
    Submodule.subset_span ⟨f, fun z hz ↦ by simp [h1 hz]⟩
  exact inner_self_eq_zero.1 (hf f hm)

/-- If `θ` is the constant `1` in the disc, its only Clark measure is `0`. -/
theorem IsClarkMeasure.eq_zero_of_eqOn_one (hσ : IsClarkMeasure θ σ) (h1 : EqOn θ 1 (ball 0 1)) :
    σ = 0 := by
  have := hσ.1
  have h0 := hσ.2 0 (by simp)
  rw [h1 (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)] at h0
  simp only [Pi.one_apply, sub_self, div_zero, Complex.zero_re, norm_zero, sub_zero,
    Circle.norm_coe, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    div_one, integral_const, smul_eq_mul, mul_one] at h0
  exact Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h0.symm)

/-- The radial functions of a function continuous in the disc are continuous on the circle. -/
theorem continuous_comp_radial {F : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ F (r * AddCircle.toCircle t) := by
  refine hF.comp_continuous (continuous_const.mul
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) fun t ↦ ?_
  simp [abs_of_nonneg hr.1, hr.2]

/-- The dilations of a function of the disc algebra converge uniformly on the circle. -/
theorem InDiscAlgebra.tendstoUniformly_radial {G : ℂ → ℂ} (hG : InDiscAlgebra G) :
    TendstoUniformly (fun (r : ℝ) (ζ : Circle) ↦ G (r * ζ)) (fun ζ : Circle ↦ G ζ)
      (𝓝[<] 1) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hG.1
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ) < 1 by simp [hδ])] with r hr ζ
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr.1.le
  have hr1 : 1 - δ < r := (le_max_right _ _).trans_lt hr.1
  refine H _ (by simp) _ (by simp [abs_of_nonneg hr0, hr.2.le]) ?_
  have e : (ζ : ℂ) - r * ζ = ((1 - r : ℝ) : ℂ) * ζ := by push_cast; ring
  rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by linarith [hr.2])]
  linarith

/-- The restriction to the circle of a function of the disc algebra is continuous. -/
theorem InDiscAlgebra.continuous_circle {G : ℂ → ℂ} (hG : InDiscAlgebra G) :
    Continuous fun ζ : Circle ↦ G ζ :=
  hG.1.comp_continuous continuous_subtypeVal fun ζ ↦ by simp

/-- The densities `Re F(r ·)` converge weakly to the measure with Poisson integral `Re F`. -/
theorem tendsto_integral_radial_mul_re {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (F z).re) (σ : Measure Circle) [IsFiniteMeasure σ]
    (hσ : ∀ z ∈ ball (0 : ℂ) 1, (σ.herglotzTransform z).re = (F z).re)
    {g : ℝ → ℂ → ℝ} {g₁ : ℂ → ℝ}
    (hg : ∀ᶠ r in 𝓝[<] (1 : ℝ), Continuous fun ζ : Circle ↦ g r ζ)
    (hg₁ : Continuous fun ζ : Circle ↦ g₁ ζ)
    (hu : TendstoUniformly (fun (r : ℝ) (ζ : Circle) ↦ g r ζ) (fun ζ : Circle ↦ g₁ ζ)
      (𝓝[<] 1)) :
    Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle, g r (AddCircle.toCircle t) *
        (F (r * AddCircle.toCircle t)).re ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 (∫ ζ : Circle, g₁ ζ ∂σ)) := by
  set ν : ℝ → Measure Circle := fun r ↦ circleDensityMeasure fun ζ ↦ (F (r * ζ)).re with hν
  have hmaps : ∀ r ∈ Ico (0 : ℝ) 1, MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (closedBall 0 1)
      (ball 0 1) := fun r hr z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    nlinarith [hr.1, hr.2, norm_nonneg z]
  have hdiff : ∀ r ∈ Ico (0 : ℝ) 1, DifferentiableOn ℂ (fun z ↦ F (r * z)) (closedBall 0 1) :=
    fun r hr ↦ hF.comp (by fun_prop) (hmaps r hr)
  have hci : ∀ r ∈ Ico (0 : ℝ) 1, CircleIntegrable (fun ζ ↦ (F (r * ζ)).re) 0 1 :=
    fun r hr ↦ (Complex.continuous_re.comp_continuousOn
      ((hdiff r hr).continuousOn.mono sphere_subset_closedBall)).circleIntegrable zero_le_one
  have hpos : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (F (r * z)).re :=
    fun r hr z hz ↦ hre _ (hmaps r hr (sphere_subset_closedBall hz))
  have hfin : ∀ r ∈ Ico (0 : ℝ) 1, IsFiniteMeasure (ν r) :=
    fun r hr ↦ isFiniteMeasure_circleDensityMeasure (hci r hr)
  have hint : ∀ r ∈ Ico (0 : ℝ) 1, ∀ k : ℂ → ℝ,
      ∫ ζ : Circle, k ζ ∂ν r = ∫ t : UnitAddCircle, k (AddCircle.toCircle t) *
        (F (r * AddCircle.toCircle t)).re ∂AddCircle.haarAddCircle := by
    intro r hr k
    have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun ζ ↦ (F (r * ζ)).re • k ζ) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero, smul_eq_mul] at h1
    rw [hν, integral_circleDensityMeasure (hci r hr).1.aestronglyMeasurable (hpos r hr) k]
    simp only [smul_eq_mul]
    rw [← h1]
    exact integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)
  have hherg : ∀ r ∈ Ico (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ((ν r).herglotzTransform w).re = (F (r * w)).re := by
    intro r hr w hw
    have hcl : DiffContOnCl ℂ (fun z ↦ F (r * z)) (ball 0 1) :=
      DifferentiableOn.diffContOnCl (by rw [closure_ball _ one_ne_zero]; exact hdiff r hr)
    have h := hcl.circleAverage_herglotzRieszKernel_smul_re_add hw
    rw [mul_zero] at h
    have e : (ν r).herglotzTransform w
        = Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • ((F (r * ζ)).re : ℂ)) 0 1 := by
      rw [Measure.herglotzTransform_def, hν, integral_circleDensityMeasure
        (hci r hr).1.aestronglyMeasurable (hpos r hr) fun ζ ↦ (ζ + w) / (ζ - w)]
      congr 1
      ext ζ
      simp [herglotzRieszKernel_def, Complex.real_smul, mul_comm]
    rw [e, ← h]
    simp
  classical
  let μs : ℝ → FiniteMeasure Circle := fun r ↦
    if h : IsFiniteMeasure (ν r) then ⟨ν r, h⟩ else 0
  have hμs : ∀ r ∈ Ico (0 : ℝ) 1, (μs r : Measure Circle) = ν r := fun r hr ↦ by
    have h : μs r = ⟨ν r, hfin r hr⟩ := dite_eq_left (hfin r hr)
    rw [h]
    rfl
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hweak : Tendsto μs (𝓝[<] 1) (𝓝 (⟨σ, inferInstance⟩ : FiniteMeasure Circle)) := by
    refine tendsto_finiteMeasure_of_re_herglotzTransform_tendsto fun w hw ↦ ?_
    rw [FiniteMeasure.toMeasure_mk, hσ w hw]
    have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
      have := ((Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).mul_const w
      simpa using this
    have h2 := (Complex.continuous_re.tendsto _).comp
      ((hF.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp h1)
    refine h2.congr' ?_
    filter_upwards [hr] with r hr
    rw [hμs r hr, hherg r hr w hw, Function.comp_apply, Function.comp_apply]
  have hw := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hweak
  have h1 := hw (.mkOfCompact ⟨_, hg₁⟩)
  have hm := hw (.mkOfCompact ⟨fun _ ↦ 1, continuous_const⟩)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
    FiniteMeasure.toMeasure_mk, integral_const, smul_eq_mul, mul_one] at h1 hm
  have h2 : Tendsto (fun r ↦ ∫ ζ : Circle, (g r ζ - g₁ ζ) ∂(μs r : Measure Circle))
      (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C := σ.real univ + 1 with hC
    have hC0 : 0 < C := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 hu (ε / (2 * C)) (by positivity),
      hm.eventually_lt_const (show σ.real univ < C by rw [hC]; linarith)] with r h3 h4
    have h5 := norm_integral_le_of_norm_le_const (μ := (μs r : Measure Circle))
      (f := fun ζ : Circle ↦ g r ζ - g₁ ζ) (C := ε / (2 * C))
      (.of_forall fun ζ ↦ by rw [← dist_eq_norm, dist_comm]; exact (h3 ζ).le)
    rw [dist_zero_right]
    refine h5.trans_lt ?_
    refine (mul_le_mul_of_nonneg_left h4.le (by positivity)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [hr, hg] with r hr hg
  have := hfin r hr
  rw [hμs r hr, ← hint r hr (g r), integral_sub, sub_add_cancel]
  · exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hg₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Every inner function has a Clark measure (the measure `0` if `θ` is the constant `1`). -/
theorem exists_isClarkMeasure (hθ : IsInner θ) :
    ∃ σ : Measure Circle, IsClarkMeasure θ σ := by
  rcases hθ.eqOn_one_or_ne_one with h1 | h1
  · refine ⟨0, inferInstance, fun z hz ↦ ?_⟩
    simp [h1 hz]
  have hd : DifferentiableOn ℂ (fun z ↦ (1 + θ z) / (1 - θ z)) (ball 0 1) :=
    (hθ.differentiableOn.const_add 1).div (hθ.differentiableOn.const_sub 1)
      fun z hz ↦ sub_ne_zero.2 (h1 z hz).symm
  obtain ⟨μ, hμ, h⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add hd fun z hz ↦ by
    rw [re_add_div_sub, norm_one]
    have h2 := hθ.norm_le_one z hz
    have h3 := norm_nonneg (θ z)
    exact div_nonneg (by nlinarith) (sq_nonneg _)
  refine ⟨μ, hμ, fun z hz ↦ ?_⟩
  rw [← re_herglotzTransform_eq_integral μ hz, h z hz]
  simp

/-- The square of the norm in `L²` of a continuous function on the circle. -/
theorem norm_sq_toLp_eq_integral (σ : Measure Circle) [IsFiniteMeasure σ] (G : C(Circle, ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ G‖ ^ 2 = ∫ ζ, ‖G ζ‖ ^ 2 ∂σ := by
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    ContinuousMap.inner_toLp, ← integral_ofReal]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp [RCLike.mul_conj]

/-- `|a|² ≤ (1 + δ) |b|² + (1 + δ⁻¹) |c|²` if `a = b + c`. -/
private lemma norm_add_sq_le_weighted (b c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖b + c‖ ^ 2 ≤ (1 + δ) * ‖b‖ ^ 2 + (1 + δ⁻¹) * ‖c‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le b c) 2
  have h2 : 2 * (‖b‖ * ‖c‖) ≤ δ * ‖b‖ ^ 2 + δ⁻¹ * ‖c‖ ^ 2 := by
    have h3 : 0 ≤ δ⁻¹ * (δ * ‖b‖ - ‖c‖) ^ 2 := by positivity
    have h4 : δ⁻¹ * (δ * ‖b‖ - ‖c‖) ^ 2
        = δ * ‖b‖ ^ 2 - 2 * (‖b‖ * ‖c‖) + δ⁻¹ * ‖c‖ ^ 2 := by
      field_simp
      ring
    linarith
  nlinarith

/-- The inequality `∫ |a|² w ≤ (1 + δ) ∫ |b|² w + (1 + δ⁻¹) ∫ |c|² w` for `a = b + c`. -/
private lemma integral_norm_sq_mul_le {μ : Measure UnitAddCircle} {a b c : UnitAddCircle → ℂ}
    {w : UnitAddCircle → ℝ} (hw : ∀ t, 0 ≤ w t) (h : ∀ t, a t = b t + c t)
    (hb : Integrable (fun t ↦ ‖b t‖ ^ 2 * w t) μ) (hc : Integrable (fun t ↦ ‖c t‖ ^ 2 * w t) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ t, ‖a t‖ ^ 2 * w t ∂μ ≤
      (1 + δ) * ∫ t, ‖b t‖ ^ 2 * w t ∂μ + (1 + δ⁻¹) * ∫ t, ‖c t‖ ^ 2 * w t ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hb.const_mul _) (hc.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun t ↦ mul_nonneg (sq_nonneg _) (hw t))
    ((hb.const_mul _).add (hc.const_mul _)) (.of_forall fun t ↦ ?_)
  have h1 := mul_le_mul_of_nonneg_right (norm_add_sq_le_weighted (b t) (c t) hδ) (hw t)
  simp only [h]
  linarith

/-- A real number bounded by all `(1 + δ) * y`, `δ > 0`, is at most `y`. -/
private lemma le_of_forall_le_one_add_mul {x y : ℝ} (h : ∀ δ : ℝ, 0 < δ → x ≤ (1 + δ) * y) :
    x ≤ y := by
  have h1 : Tendsto (fun δ : ℝ ↦ (1 + δ) * y) (𝓝[>] 0) (𝓝 ((1 + 0) * y)) :=
    ((tendsto_id.const_add 1).mul_const y).mono_left nhdsWithin_le_nhds
  rw [add_zero, one_mul] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall h)

private lemma one_sub_le_norm (hθ : IsInner θ) {s : ℝ} (hs0 : 0 < s) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - s ≤ ‖1 - (s : ℂ) * θ z‖ := by
  have h1 : ‖(s : ℂ) * θ z‖ ≤ s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact mul_le_of_le_one_right hs0.le (hθ.norm_le_one z hz)
  have h2 := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * θ z)
  rw [norm_one] at h2
  linarith

private lemma one_sub_mul_ne_zero (hθ : IsInner θ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - (s : ℂ) * θ z ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (one_sub_le_norm hθ hs0 hz))

private lemma re_dilation {s : ℝ} (hs0 : 0 < s) (z : ℂ) :
    ((1 + (s : ℂ) * θ z) / (1 - (s : ℂ) * θ z)).re
      = (1 - s ^ 2 * ‖θ z‖ ^ 2) / ‖1 - (s : ℂ) * θ z‖ ^ 2 := by
  rw [re_add_div_sub, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  ring

/-- The means of `|z f|²` for the density `Re ((1 + s θ) / (1 - s θ))` tend to `‖f‖²`. -/
private lemma tendsto_integral_dilation (hθ : IsInner θ) {f : HardySpace} (hf : f ∈ modelSpace θ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
      ‖(r : ℂ) * AddCircle.toCircle t * f.diskFunction (r * AddCircle.toCircle t)‖ ^ 2 *
        ((1 + (s : ℂ) * θ (r * AddCircle.toCircle t)) /
          (1 - (s : ℂ) * θ (r * AddCircle.toCircle t))).re ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 (‖f‖ ^ 2)) := by
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hmem : ∀ r ∈ Ico (0 : ℝ) 1, ∀ t : UnitAddCircle,
      (r : ℂ) * AddCircle.toCircle t ∈ ball (0 : ℂ) 1 := fun r hr t ↦ by
    simp [abs_of_nonneg hr.1, hr.2]
  have hint : ∀ {φ : UnitAddCircle → ℝ}, Continuous φ → Integrable φ AddCircle.haarAddCircle :=
    fun hφ ↦ hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨g, hg, hgf⟩ := exists_div_one_sub_mul hθ (a := (s : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hs0.le]) hf
  rw [Complex.norm_real, Real.norm_of_nonneg hs0.le] at hgf
  simp only [Complex.conj_ofReal] at hg
  have h1 : Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
      ‖g.diskFunction (r * AddCircle.toCircle t)‖ ^ 2 ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 (‖g‖ ^ 2)) := by
    refine g.tendsto_circleAverage_norm_sq_diskFunction.congr fun r ↦ ?_
    have := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z ↦ ‖g.diskFunction z‖ ^ 2) 0 r
    simpa only [add_zero] using this.symm
  have h2 := (((tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1)).pow 2).mul
    ((h1.const_mul (1 - s ^ 2)).add
      ((tendsto_integral_one_sub_norm_sq_mul hθ g).const_mul (s ^ 2))))
  rw [one_pow, one_mul, mul_zero, add_zero, hgf] at h2
  refine h2.congr' ?_
  filter_upwards [hr] with r hr
  have hgc := continuous_comp_radial g.differentiableOn_diskFunction.continuousOn hr
  have hθc := continuous_comp_radial hθ.differentiableOn.continuousOn hr
  have i1 : Integrable (fun t : UnitAddCircle ↦
      ‖g.diskFunction (r * AddCircle.toCircle t)‖ ^ 2) AddCircle.haarAddCircle :=
    hint (hgc.norm.pow 2)
  have i2 : Integrable (fun t : UnitAddCircle ↦
      (1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2) *
        ‖g.diskFunction (r * AddCircle.toCircle t)‖ ^ 2) AddCircle.haarAddCircle :=
    hint ((continuous_const.sub (hθc.norm.pow 2)).mul (hgc.norm.pow 2))
  simp only [id_eq]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
    (i2.const_mul _), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hz := hmem r hr t
  have hne0 := one_sub_mul_ne_zero hθ hs0 hs1 hz
  have e : f.diskFunction (r * AddCircle.toCircle t)
      = g.diskFunction (r * AddCircle.toCircle t)
        * (1 - (s : ℂ) * θ (r * AddCircle.toCircle t)) := by
    rw [hg hz, div_mul_cancel₀ _ hne0]
  have hne : ‖1 - (s : ℂ) * θ (r * AddCircle.toCircle t)‖ ≠ 0 := norm_ne_zero_iff.2 hne0
  simp only [re_dilation hs0, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    Circle.norm_coe, mul_one]
  field_simp
  ring

/-- The estimate of the identity of Clark for the dilation `s θ`, `0 < s < 1`. -/
private lemma clark_estimate (hθ : IsInner θ) {f : HardySpace} (hf : f ∈ modelSpace θ)
    {G₁ G₂ : ℂ → ℂ} (hG₁ : InDiscAlgebra G₁) (hG₂ : InDiscAlgebra G₂)
    (h : ∀ z ∈ ball (0 : ℂ) 1, z * f.diskFunction z = G₁ z + G₂ z * θ z)
    {M : ℝ} (hM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖G₂ z‖ ≤ M)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ρ : Measure Circle) [IsFiniteMeasure ρ]
    (hρ : ∀ z ∈ ball (0 : ℂ) 1, (ρ.herglotzTransform z).re
      = ((1 + (s : ℂ) * θ z) / (1 - (s : ℂ) * θ z)).re) {δ : ℝ} (hδ : 0 < δ) :
    ∫ ζ : Circle, ‖G₁ ζ + G₂ ζ‖ ^ 2 ∂ρ ≤
        (1 + δ) * ‖f‖ ^ 2 + (1 + δ⁻¹) * (4 * M ^ 2 * (1 - s ^ 2)) ∧
      ‖f‖ ^ 2 ≤ (1 + δ) * ∫ ζ : Circle, ‖G₁ ζ + G₂ ζ‖ ^ 2 ∂ρ
        + (1 + δ⁻¹) * (4 * M ^ 2 * (1 - s ^ 2)) := by
  set F : ℂ → ℂ := fun z ↦ (1 + (s : ℂ) * θ z) / (1 - (s : ℂ) * θ z)
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - s ≤ ‖1 - (s : ℂ) * θ z‖ := fun z hz ↦
    one_sub_le_norm hθ hs0 hz
  have hden0 : ∀ z ∈ ball (0 : ℂ) 1, 1 - (s : ℂ) * θ z ≠ 0 := fun z hz ↦
    one_sub_mul_ne_zero hθ hs0 hs1 hz
  have hFre : ∀ z ∈ ball (0 : ℂ) 1,
      (F z).re = (1 - s ^ 2 * ‖θ z‖ ^ 2) / ‖1 - (s : ℂ) * θ z‖ ^ 2 := fun z _ ↦
    re_dilation hs0 z
  have hnum : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ 1 - s ^ 2 * ‖θ z‖ ^ 2 := fun z hz ↦ by
    have h1 := hθ.norm_le_one z hz
    have h2 := norm_nonneg (θ z)
    have h3 : s * ‖θ z‖ ≤ 1 := by nlinarith
    have h4 := pow_le_one₀ (n := 2) (mul_nonneg hs0.le h2) h3
    nlinarith
  have hFre0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (F z).re := fun z hz ↦ by
    rw [hFre z hz]
    exact div_nonneg (hnum z hz) (sq_nonneg _)
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    ((hθ.differentiableOn.const_mul _).const_add 1).div
      ((hθ.differentiableOn.const_mul _).const_sub 1) hden0
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hmem : ∀ r ∈ Ico (0 : ℝ) 1, ∀ t : UnitAddCircle,
      (r : ℂ) * AddCircle.toCircle t ∈ ball (0 : ℂ) 1 := fun r hr t ↦ by
    simp [abs_of_nonneg hr.1, hr.2]
  -- the dilations of `G₁ + G₂`
  have hA : Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
        ‖G₁ (r * AddCircle.toCircle t) + G₂ (r * AddCircle.toCircle t)‖ ^ 2 *
          (F (r * AddCircle.toCircle t)).re ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 (∫ ζ : Circle, ‖G₁ ζ + G₂ ζ‖ ^ 2 ∂ρ)) := by
    have hH : InDiscAlgebra (fun z ↦ G₁ z + G₂ z) := ⟨hG₁.1.add hG₂.1, hG₁.2.add hG₂.2⟩
    have hrad : ∀ r ∈ Ico (0 : ℝ) 1,
        Continuous fun ζ : Circle ↦ G₁ (r * ζ) + G₂ (r * ζ) := fun r hr ↦
      hH.1.comp_continuous (continuous_const.mul continuous_subtypeVal) fun ζ ↦ by
        simp [abs_of_nonneg hr.1, hr.2.le]
    refine tendsto_integral_radial_mul_re hFd hFre0 ρ hρ
      (g := fun r z ↦ ‖G₁ (r * z) + G₂ (r * z)‖ ^ 2) (g₁ := fun z ↦ ‖G₁ z + G₂ z‖ ^ 2)
      ?_ (hH.continuous_circle.norm.pow 2) ?_
    · filter_upwards [hr] with r hr
      exact (hrad r hr).norm.pow 2
    · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hH.1
      have hu : UniformContinuousOn (fun w : ℂ ↦ ‖w‖ ^ 2) (closedBall 0 C) :=
        (isCompact_closedBall (0 : ℂ) C).uniformContinuousOn_of_continuous
          (by fun_prop : Continuous fun w : ℂ ↦ ‖w‖ ^ 2).continuousOn
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨η, hη, H⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
      filter_upwards [hr, Metric.tendstoUniformly_iff.1 hH.tendstoUniformly_radial η hη]
        with r hr h1 ζ
      refine H _ ?_ _ ?_ (h1 ζ)
      · exact mem_closedBall_zero_iff.2 (hC _ (by simp))
      · exact mem_closedBall_zero_iff.2 (hC _ (by simp [abs_of_nonneg hr.1, hr.2.le]))
  -- the dilations of `z f`
  set B : ℝ → ℝ := fun r ↦ ∫ t : UnitAddCircle,
    ‖(r : ℂ) * AddCircle.toCircle t * f.diskFunction (r * AddCircle.toCircle t)‖ ^ 2 *
      (F (r * AddCircle.toCircle t)).re ∂AddCircle.haarAddCircle
  have hB : Tendsto B (𝓝[<] 1) (𝓝 (‖f‖ ^ 2)) := tendsto_integral_dilation hθ hf hs0 hs1
  have hFcont : ∀ r ∈ Ico (0 : ℝ) 1, Continuous fun t : UnitAddCircle ↦
      (F (r * AddCircle.toCircle t)).re := fun r hr ↦
    Complex.continuous_re.comp (continuous_comp_radial hFd.continuousOn hr)
  have hint : ∀ {φ : UnitAddCircle → ℝ}, Continuous φ → Integrable φ AddCircle.haarAddCircle :=
    fun hφ ↦ hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the error term
  have hE : ∀ r ∈ Ico (0 : ℝ) 1, ∀ t : UnitAddCircle,
      ‖G₂ (r * AddCircle.toCircle t) * (1 - θ (r * AddCircle.toCircle t))‖ ^ 2 *
        (F (r * AddCircle.toCircle t)).re ≤
      4 * M ^ 2 * ((1 - s ^ 2) + s ^ 2 * (1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2)) := by
    intro r hr t
    have hz := hmem r hr t
    have h1 := hM _ (ball_subset_closedBall hz)
    have h2 : ‖1 - θ (r * AddCircle.toCircle t)‖
        ≤ 2 * ‖1 - (s : ℂ) * θ (r * AddCircle.toCircle t)‖ := by
      have e : 1 - θ (r * AddCircle.toCircle t)
          = (1 - (s : ℂ) * θ (r * AddCircle.toCircle t))
            - ((1 - s : ℝ) : ℂ) * θ (r * AddCircle.toCircle t) := by push_cast; ring
      rw [e, two_mul]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_right (by linarith) (hθ.norm_le_one _ hz)).trans (hden _ hz)
    have hd0 : 0 < ‖1 - (s : ℂ) * θ (r * AddCircle.toCircle t)‖ := norm_pos_iff.2 (hden0 _ hz)
    have h3 : ‖G₂ (r * AddCircle.toCircle t) * (1 - θ (r * AddCircle.toCircle t))‖
        ≤ M * (2 * ‖1 - (s : ℂ) * θ (r * AddCircle.toCircle t)‖) := by
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2)
      (hFre0 _ hz)).trans (le_of_eq ?_)
    rw [hFre _ hz]
    field_simp
    ring
  have hElim : Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
      4 * M ^ 2 * ((1 - s ^ 2) + s ^ 2 * (1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2))
        ∂AddCircle.haarAddCircle) (𝓝[<] 1) (𝓝 (4 * M ^ 2 * (1 - s ^ 2))) := by
    have h1 : Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
        (1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2) ∂AddCircle.haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
      refine (tendsto_integral_one_sub_norm_sq_mul hθ
        (HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩)).congr' ?_
      filter_upwards [hr] with r hr
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have h0 : ‖((r : ℂ) * AddCircle.toCircle t)‖ < 1 := by
        simpa using hmem r hr t
      simp [HardySpace.diskFunction_reproducingKernel _ h0]
    have h2 := ((h1.const_mul (s ^ 2)).const_add (1 - s ^ 2)).const_mul (4 * M ^ 2)
    rw [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hr] with r hr
    have hθc := continuous_comp_radial hθ.differentiableOn.continuousOn hr
    have i1 : Integrable (fun t : UnitAddCircle ↦
        1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2) AddCircle.haarAddCircle :=
      hint (continuous_const.sub (hθc.norm.pow 2))
    rw [integral_const_mul, integral_add (integrable_const _) (i1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have key : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (∫ t : UnitAddCircle,
          ‖G₁ (r * AddCircle.toCircle t) + G₂ (r * AddCircle.toCircle t)‖ ^ 2 *
            (F (r * AddCircle.toCircle t)).re ∂AddCircle.haarAddCircle) ≤
        (1 + δ) * B r + (1 + δ⁻¹) * ∫ t : UnitAddCircle, 4 * M ^ 2 *
          ((1 - s ^ 2) + s ^ 2 * (1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2))
            ∂AddCircle.haarAddCircle ∧
      B r ≤ (1 + δ) * (∫ t : UnitAddCircle,
          ‖G₁ (r * AddCircle.toCircle t) + G₂ (r * AddCircle.toCircle t)‖ ^ 2 *
            (F (r * AddCircle.toCircle t)).re ∂AddCircle.haarAddCircle)
        + (1 + δ⁻¹) * ∫ t : UnitAddCircle, 4 * M ^ 2 *
          ((1 - s ^ 2) + s ^ 2 * (1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2))
            ∂AddCircle.haarAddCircle := by
    filter_upwards [hr] with r hr
    have hθc := continuous_comp_radial hθ.differentiableOn.continuousOn hr
    have h1c := continuous_comp_radial (hG₁.1.mono ball_subset_closedBall) hr
    have h2c := continuous_comp_radial (hG₂.1.mono ball_subset_closedBall) hr
    have hfc := continuous_comp_radial f.differentiableOn_diskFunction.continuousOn hr
    have hzc : Continuous fun t : UnitAddCircle ↦ (r : ℂ) * AddCircle.toCircle t :=
      continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
    set w : UnitAddCircle → ℝ := fun t ↦ (F (r * AddCircle.toCircle t)).re
    set a : UnitAddCircle → ℂ := fun t ↦
      G₁ (r * AddCircle.toCircle t) + G₂ (r * AddCircle.toCircle t) with ha
    set b : UnitAddCircle → ℂ := fun t ↦
      (r : ℂ) * AddCircle.toCircle t * f.diskFunction (r * AddCircle.toCircle t) with hb
    set c : UnitAddCircle → ℂ := fun t ↦
      G₂ (r * AddCircle.toCircle t) * (1 - θ (r * AddCircle.toCircle t)) with hc
    have hw0 : ∀ t, 0 ≤ w t := fun t ↦ hFre0 _ (hmem r hr t)
    have hab : ∀ t, a t = b t + c t := fun t ↦ by
      simp only [ha, hb, hc, h _ (hmem r hr t)]
      ring
    have hwc : Continuous w := hFcont r hr
    have ia : Integrable (fun t ↦ ‖a t‖ ^ 2 * w t) AddCircle.haarAddCircle :=
      hint (((h1c.add h2c).norm.pow 2).mul hwc)
    have ib : Integrable (fun t ↦ ‖b t‖ ^ 2 * w t) AddCircle.haarAddCircle :=
      hint (((hzc.mul hfc).norm.pow 2).mul hwc)
    have ic : Integrable (fun t ↦ ‖c t‖ ^ 2 * w t) AddCircle.haarAddCircle :=
      hint (((h2c.mul (continuous_const.sub hθc)).norm.pow 2).mul hwc)
    have hcE : ∫ t, ‖c t‖ ^ 2 * w t ∂AddCircle.haarAddCircle ≤ ∫ t : UnitAddCircle, 4 * M ^ 2 *
        ((1 - s ^ 2) + s ^ 2 * (1 - ‖θ (r * AddCircle.toCircle t)‖ ^ 2))
          ∂AddCircle.haarAddCircle :=
      integral_mono ic (hint (continuous_const.mul (continuous_const.add
        (continuous_const.mul (continuous_const.sub (hθc.norm.pow 2)))))) (hE r hr)
    have hδ' : 0 ≤ 1 + δ⁻¹ := by positivity
    constructor
    · exact (integral_norm_sq_mul_le hw0 hab ib ic hδ).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcE hδ'))
    · have hba : ∀ t, b t = a t + -c t := fun t ↦ by rw [hab]; ring
      have h1 := integral_norm_sq_mul_le hw0 hba ia (by simpa only [norm_neg] using ic) hδ
      simp only [norm_neg] at h1
      exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcE hδ'))
  constructor
  · exact le_of_tendsto_of_tendsto hA ((hB.const_mul _).add (hElim.const_mul _))
      (key.mono fun _ h ↦ h.1)
  · exact le_of_tendsto_of_tendsto hB ((hA.const_mul _).add (hElim.const_mul _))
      (key.mono fun _ h ↦ h.2)

/-- The identity of Clark for the functions `f ∈ K_θ` with `z f = G₁ + G₂ θ`, where `G₁` and `G₂`
are in the disc algebra. -/
theorem IsClarkMeasure.integral_norm_sq (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ)
    {f : HardySpace} (hf : f ∈ modelSpace θ)
    {G₁ G₂ : ℂ → ℂ} (hG₁ : InDiscAlgebra G₁) (hG₂ : InDiscAlgebra G₂)
    (h : ∀ z ∈ ball (0 : ℂ) 1, z * f.diskFunction z = G₁ z + G₂ z * θ z) :
    ∫ ζ : Circle, ‖G₁ ζ + G₂ ζ‖ ^ 2 ∂σ = ‖f‖ ^ 2 := by
  have := hσ.1
  rcases hθ.eqOn_one_or_ne_one with h1 | h1
  · rw [hσ.eq_zero_of_eqOn_one h1, eq_zero_of_mem_modelSpace_of_eqOn_one h1 hf]
    simp
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG₂.1
  set s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2) with hsdef
  have hs0 : ∀ n, 0 < s n := fun n ↦ by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    simp only [hsdef]
    linarith
  have hs1 : ∀ n, s n < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hsdef]
    linarith
  have hslim : Tendsto s atTop (𝓝 1) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h3 := h2.const_sub 1
    rw [sub_zero] at h3
    refine h3.congr fun n ↦ ?_
    simp only [Function.comp_apply, hsdef, Nat.cast_add, Nat.cast_one]
    ring
  have hex : ∀ n, ∃ ρ : Measure Circle, IsFiniteMeasure ρ ∧ ∀ z ∈ ball (0 : ℂ) 1,
      (ρ.herglotzTransform z).re = ((1 + (s n : ℂ) * θ z) / (1 - (s n : ℂ) * θ z)).re := by
    intro n
    have hsθ : ∀ z ∈ ball (0 : ℂ) 1, ‖(s n : ℂ) * θ z‖ < 1 := fun z hz ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 n).le]
      exact (mul_le_of_le_one_right (hs0 n).le (hθ.norm_le_one z hz)).trans_lt (hs1 n)
    have hd : DifferentiableOn ℂ (fun z ↦ (1 + (s n : ℂ) * θ z) / (1 - (s n : ℂ) * θ z))
        (ball 0 1) :=
      ((hθ.differentiableOn.const_mul _).const_add 1).div
        ((hθ.differentiableOn.const_mul _).const_sub 1) fun z hz h0 ↦ by
          have := hsθ z hz
          rw [← sub_eq_zero.1 h0, norm_one] at this
          exact lt_irrefl _ this
    obtain ⟨μ, hμ, H⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add hd fun z hz ↦ by
      rw [re_add_div_sub, norm_one]
      have h2 := hsθ z hz
      have h3 := norm_nonneg ((s n : ℂ) * θ z)
      exact div_nonneg (by nlinarith) (sq_nonneg _)
    refine ⟨μ, hμ, fun z hz ↦ ?_⟩
    rw [H z hz]
    simp
  choose ρ hρfin hρ using hex
  have := hρfin
  let ρf : ℕ → FiniteMeasure Circle := fun n ↦ ⟨ρ n, hρfin n⟩
  let σf : FiniteMeasure Circle := ⟨σ, hσ.1⟩
  have hρf : ∀ n, (ρf n : Measure Circle) = ρ n := fun _ ↦ rfl
  have hσf : (σf : Measure Circle) = σ := rfl
  have hweak : Tendsto ρf atTop (𝓝 σf) := by
    refine tendsto_finiteMeasure_of_re_herglotzTransform_tendsto fun z hz ↦ ?_
    simp only [hρf, hσf]
    have hσz : (σ.herglotzTransform z).re = ((1 + θ z) / (1 - θ z)).re := by
      rw [re_herglotzTransform_eq_integral σ hz, hσ.2 z hz]
    rw [hσz]
    simp only [fun n ↦ hρ n z hz]
    have hs' : Tendsto (fun n ↦ (s n : ℂ) * θ z) atTop (𝓝 (θ z)) := by
      have := ((Complex.continuous_ofReal.tendsto 1).comp hslim).mul_const (θ z)
      simpa using this
    exact (Complex.continuous_re.tendsto _).comp
      ((hs'.const_add 1).div (hs'.const_sub 1) (sub_ne_zero.2 (h1 z hz).symm))
  have hH : Continuous fun ζ : Circle ↦ ‖G₁ ζ + G₂ ζ‖ ^ 2 :=
    (hG₁.continuous_circle.add hG₂.continuous_circle).norm.pow 2
  have hI := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hweak (.mkOfCompact ⟨_, hH⟩)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, hρf, hσf] at hI
  have herr : ∀ δ : ℝ, Tendsto (fun n ↦ (1 + δ⁻¹) * (4 * M ^ 2 * (1 - s n ^ 2))) atTop (𝓝 0) := by
    intro δ
    have := (((hslim.pow 2).const_sub 1).const_mul (4 * M ^ 2)).const_mul (1 + δ⁻¹)
    simpa using this
  have key := fun δ (hδ : 0 < δ) n ↦ clark_estimate hθ hf hG₁ hG₂ h hM (hs0 n) (hs1 n)
    (ρ n) (hρ n) hδ
  refine le_antisymm (le_of_forall_le_one_add_mul fun δ hδ ↦ ?_)
    (le_of_forall_le_one_add_mul fun δ hδ ↦ ?_)
  · have h2 := (herr δ).const_add ((1 + δ) * ‖f‖ ^ 2)
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' hI h2 fun n ↦ (key δ hδ n).1
  · have h2 := (hI.const_mul (1 + δ)).add (herr δ)
    rw [add_zero] at h2
    exact ge_of_tendsto' h2 fun n ↦ (key δ hδ n).2

/-- A relation `P` between `K` and `G` with `‖L g‖ = ‖x‖` for `(x, g) ∈ P`, whose first
components are dense in `K`, gives an isometry of `K` that extends it. -/
private lemma exists_linearIsometry_of_relation {H G F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : Submodule ℂ H) [CompleteSpace K]
    [AddCommGroup G] [Module ℂ G]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : Submodule ℂ (H × G)) (L : G →ₗ[ℂ] F) (hK : ∀ p ∈ P, p.1 ∈ K)
    (h : ∀ f ∈ K, (∀ p ∈ P, ⟪p.1, f⟫_ℂ = 0) → f = 0)
    (hn : ∀ p ∈ P, ‖L p.2‖ = ‖p.1‖) :
    ∃ J : K →ₗᵢ[ℂ] F, ∀ p ∈ P, ∀ hp : p.1 ∈ K, J ⟨p.1, hp⟩ = L p.2 := by
  let e : P →ₗ[ℂ] K :=
    ((LinearMap.fst ℂ H G).comp P.subtype).codRestrict K fun p ↦ hK p p.property
  let T : P →ₗ[ℂ] F := L.comp ((LinearMap.snd ℂ H G).comp P.subtype)
  have h1 : (LinearMap.range e).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    exact fun f hf ↦ Subtype.ext
      (h f f.property fun p hp ↦ hf (e ⟨p, hp⟩) (LinearMap.mem_range_self e _))
  have h2 := Submodule.dense_iff_topologicalClosure_eq_top.2 h1
  have h3 : DenseRange e := by rwa [LinearMap.coe_range] at h2
  have hn' : ∀ p, ‖T p‖ = ‖e p‖ := fun p ↦ hn p p.property
  exact ⟨T.extendOfIsometry h3 hn',
    fun p hp _ ↦ LinearMap.extendOfIsometry_eq _ h3 hn' ⟨p, hp⟩⟩

/-- Clark's embedding, followed by the multiplication by a unimodular continuous function. -/
theorem IsClarkMeasure.exists_embedding_smul (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ)
    (u : C(Circle, ℂ)) (hu : ∀ ζ, ‖u ζ‖ = 1) :
    ∃ J : modelSpace θ →ₗᵢ[ℂ] Lp ℂ 2 σ, ∀ (f : modelSpace θ) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, z * (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      J f =ᵐ[σ] fun ζ : Circle ↦ u ζ * (G₁ ζ + G₂ ζ) := by
  have := hσ.1
  -- the pairs `(f, G₁ + G₂)` with `z f = G₁ + G₂ θ`
  let P : Submodule ℂ (HardySpace × C(Circle, ℂ)) :=
    { carrier := {p | p.1 ∈ modelSpace θ ∧ ∃ G₁ G₂ : ℂ → ℂ, InDiscAlgebra G₁ ∧ InDiscAlgebra G₂ ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          z * p.1.diskFunction z = G₁ z + G₂ z * θ z) ∧
        ∀ ζ : Circle, p.2 ζ = G₁ ζ + G₂ ζ}
      zero_mem' := ⟨zero_mem _, 0, 0, ⟨continuousOn_const, differentiableOn_const 0⟩,
        ⟨continuousOn_const, differentiableOn_const 0⟩,
        fun z _ ↦ by simp [HardySpace.diskFunction_zero], fun ζ ↦ by simp⟩
      add_mem' := by
        rintro p q ⟨hp, F₁, F₂, hF₁, hF₂, hF, hFc⟩ ⟨hq, H₁, H₂, hH₁, hH₂, hH, hHc⟩
        refine ⟨add_mem hp hq, F₁ + H₁, F₂ + H₂, ⟨hF₁.1.add hH₁.1, hF₁.2.add hH₁.2⟩,
          ⟨hF₂.1.add hH₂.1, hF₂.2.add hH₂.2⟩, fun z hz ↦ ?_, fun ζ ↦ ?_⟩
        · have hz' : ‖z‖ < 1 := by simpa using hz
          rw [Prod.fst_add, HardySpace.diskFunction_add _ _ hz', mul_add,
            hF z hz, hH z hz, Pi.add_apply, Pi.add_apply]
          ring
        · rw [Prod.snd_add, add_apply, hFc, hHc, Pi.add_apply, Pi.add_apply]
          ring
      smul_mem' := by
        rintro c p ⟨hp, F₁, F₂, hF₁, hF₂, hF, hFc⟩
        refine ⟨Submodule.smul_mem _ c hp, c • F₁, c • F₂, ⟨hF₁.1.const_smul c, hF₁.2.const_smul c⟩,
          ⟨hF₂.1.const_smul c, hF₂.2.const_smul c⟩, fun z hz ↦ ?_, fun ζ ↦ ?_⟩
        · rw [Prod.smul_fst, HardySpace.diskFunction_smul]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [mul_left_comm, hF z hz]
          ring
        · rw [Prod.smul_snd, smul_apply, hFc]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring }
  let L : C(Circle, ℂ) →ₗ[ℂ] Lp ℂ 2 σ :=
    (ContinuousMap.toLp (E := ℂ) 2 σ ℂ).toLinearMap.comp (LinearMap.mulLeft ℂ u)
  have hnorm : ∀ p ∈ P, ‖L p.2‖ = ‖p.1‖ := by
    rintro ⟨f, H⟩ ⟨hf, G₁, G₂, hG₁, hG₂, h, hH⟩
    have h1 : ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ (u * H)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_toLp_eq_integral, ← hσ.integral_norm_sq hθ hf hG₁ hG₂ h]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      simp only [mul_apply, norm_mul, hu, one_mul, hH]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have hker : ∀ w ∈ ball (0 : ℂ) 1, ∃ p ∈ P, ∀ f ∈ modelSpace θ,
      ⟪p.1, f⟫_ℂ = f.diskFunction w := by
    intro w hw
    obtain ⟨k, hk, hkf⟩ := exists_isModelKernel hθ hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - conj w * z ≠ 0 := fun z hz h0 ↦ by
      have h1 : ‖conj w * z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        rw [mem_closedBall_zero_iff] at hz
        exact (mul_le_of_le_one_right (norm_nonneg w) hz).trans_lt hw'
      rw [← sub_eq_zero.1 h0, norm_one] at h1
      exact lt_irrefl _ h1
    have hG : ∀ c : ℂ, InDiscAlgebra fun z ↦ c * (z / (1 - conj w * z)) := fun c ↦ by
      have hd : DifferentiableOn ℂ (fun z ↦ c * (z / (1 - conj w * z))) (closedBall 0 1) :=
        (differentiableOn_id.div ((differentiableOn_id.const_mul _).const_sub 1) hne).const_mul c
      exact ⟨hd.continuousOn, hd.mono ball_subset_closedBall⟩
    let H : C(Circle, ℂ) :=
      ⟨fun ζ ↦ 1 * ((ζ : ℂ) / (1 - conj w * ζ))
          + -conj (θ w) * ((ζ : ℂ) / (1 - conj w * ζ)),
        (hG 1).continuous_circle.add (hG (-conj (θ w))).continuous_circle⟩
    refine ⟨((k : HardySpace), H), ⟨k.property, _, _, hG 1, hG (-conj (θ w)), fun z hz ↦ ?_,
      fun ζ ↦ rfl⟩, fun f hf ↦ hkf ⟨f, hf⟩⟩
    rw [show (k : HardySpace).diskFunction z = modelKernel θ w z from hk hz]
    simp only [modelKernel]
    ring
  have horth : ∀ f ∈ modelSpace θ, (∀ p ∈ P, ⟪p.1, f⟫_ℂ = 0) → f = 0 := fun f hfm hf ↦ by
    have h2 : EqOn f.diskFunction 0 (ball 0 1) := fun w hw ↦ by
      obtain ⟨p, hpP, hp⟩ := hker w hw
      rw [Pi.zero_apply, ← hp f hfm]
      exact hf p hpP
    exact (HardySpace.eqOn_diskFunction_zero_iff _).1 h2
  have : CompleteSpace (modelSpace θ) :=
    (Submodule.isClosed_orthogonal (innerMultiples θ)).completeSpace_coe
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_relation (modelSpace θ) P L
    (fun p hp ↦ hp.left) horth hnorm
  refine ⟨J, fun f G₁ G₂ hG₁ hG₂ h ↦ ?_⟩
  let H : C(Circle, ℂ) := ⟨fun ζ ↦ G₁ ζ + G₂ ζ, hG₁.continuous_circle.add hG₂.continuous_circle⟩
  have h1 : J f = L H := hJ ((f : HardySpace), H) ⟨f.property, G₁, G₂, hG₁, hG₂, h, fun ζ ↦ rfl⟩
    f.property
  rw [h1]
  exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) σ (u * H)

/-- **Clark's embedding.** There is an isometry of `K_θ` in `L²(σ)` that gives the boundary values
of the functions `f` with `z f = G₁ + G₂ θ`; on the support of `σ` the values of `θ` are `1`. -/
theorem IsClarkMeasure.exists_embedding (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ) :
    ∃ J : modelSpace θ →ₗᵢ[ℂ] Lp ℂ 2 σ, ∀ (f : modelSpace θ) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, z * (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      J f =ᵐ[σ] fun ζ : Circle ↦ conj (ζ : ℂ) * (G₁ ζ + G₂ ζ) :=
  hσ.exists_embedding_smul hθ ⟨fun ζ ↦ conj (ζ : ℂ),
    Complex.continuous_conj.comp continuous_subtypeVal⟩ fun ζ ↦ by simp

end ReverseCarleson

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Clark
public import ReverseCarleson.Model.Dimension

/-!
# Theorem 3.1 for an inner function that vanishes at the origin

Here `Θ = z θ` with `θ` inner and `σ` is the Clark measure of `θ`. Following the proof of Theorem
3.1 in Hartmann, Massaneda, Nicolau and Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces*,
MR3240999, we embed `K_Θ = ℂ ⊕ z K_θ` in `L²(σ)` (`IsClarkMeasure.exists_embedding_mul`) and prove
the reverse inequality (3.1) for the reproducing kernels
(`IsClarkMeasure.exists_le_integral_modelKernel`). For the kernels of large norm we compare with
the kernels of `K_θ`; for those of bounded norm we use compactness and the fact that `σ` is not
concentrated at one point.

## Implementation notes

* `exists_eq_mul` and `finrank_modelSpace_le` are the case `a = 0` of the Blaschke factor results
  of `Model/Dimension`.
* SIMPLIFICATION: in `exists_le_integral_modelKernel` the splitting `k_w^Θ = k_w^θ + conj θ(w) θ`
  is used only as an identity of functions on the circle.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ θ : ℂ → ℂ} {σ : Measure Circle}

/-- A subspace that embeds isometrically in a line has dimension at most one. -/
private lemma finrank_le_one_of_isometry {H W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Submodule ℂ H) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J : K →ₗᵢ[ℂ] W) {x : W} (hx : ∀ y : W, y ∈ Submodule.span ℂ {x}) :
    FiniteDimensional ℂ K ∧ Module.finrank ℂ K ≤ 1 := by
  have htop : Submodule.span ℂ {x} = ⊤ := eq_top_iff.2 fun y _ ↦ hx y
  have : FiniteDimensional ℂ W := ⟨htop ▸ Submodule.fg_span_singleton x⟩
  have h1 : Module.finrank ℂ W ≤ 1 :=
    finrank_le_one x fun y ↦ Submodule.mem_span_singleton.1 (hx y)
  exact ⟨FiniteDimensional.of_injective J.toLinearMap J.injective,
    (LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) J.injective).trans h1⟩

/-- An inner function that vanishes at the origin is `z θ` with `θ` inner. -/
theorem IsInner.exists_eq_mul (hΘ : IsInner Θ) (h0 : Θ 0 = 0) :
    ∃ θ : ℂ → ℂ, IsInner θ ∧ ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z := by
  obtain ⟨θ, hθ, h⟩ := hΘ.exists_eq_blaschke_mul (a := 0) (by simp) h0
  exact ⟨θ, hθ, fun z hz ↦ by simpa using h z hz⟩

/-- If `Θ = z θ` with `θ` inner, then `Θ` is inner. -/
theorem IsInner.of_eq_mul (hθ : IsInner θ) (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) :
    IsInner Θ := by
  refine ⟨(differentiableOn_id.mul hθ.differentiableOn).congr h, fun z hz ↦ ?_, ?_⟩
  · rw [h z hz, norm_mul]
    have h1 : ‖z‖ < 1 := by simpa using hz
    nlinarith [hθ.norm_le_one z hz, norm_nonneg z, norm_nonneg (θ z)]
  · filter_upwards [hθ.tendsto_norm] with t ht
    have h1 : Tendsto (fun r : ℝ ↦ |r|) (𝓝[<] 1) (𝓝 1) := by
      simpa using (continuous_abs.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    have h2 := h1.mul ht
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [h _ (by simpa [abs_of_pos hr.1] using hr.2)]
    simp

/-- If `Θ = z θ`, the backward shift maps `K_Θ` into `K_θ`: `K_Θ = ℂ ⊕ z K_θ`. -/
theorem backwardShift_mem_of_eq_mul (hθ : IsInner θ) (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z)
    {f : HardySpace} (hf : f ∈ modelSpace Θ) : backwardShift f ∈ modelSpace θ := by
  have hΘ := IsInner.of_eq_mul hθ h
  rw [mem_modelSpace_iff hθ]
  intro g
  have e1 : innerMul isInner_id (innerMul hθ g) = innerMul hΘ g := by
    refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    rw [diskFunction_innerMul isInner_id _ hz, diskFunction_innerMul hΘ g hz]
    dsimp only
    rw [diskFunction_innerMul hθ g hz, h z hz, mul_assoc]
  set k : HardySpace := HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩ with hk
  have e2 : innerMul isInner_id (backwardShift f) + f.diskFunction 0 • k = f := by
    refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [HardySpace.diskFunction_add _ _ hz', HardySpace.diskFunction_smul]
    change _ + f.diskFunction 0 * _ = _
    rw [diskFunction_innerMul isInner_id _ hz, diskFunction_eq_add_backwardShift f hz, hk,
      HardySpace.diskFunction_reproducingKernel _ hz']
    simp only [map_zero, zero_mul, sub_zero, inv_one, mul_one]
    ring
  have h0 : ⟪innerMul hΘ g, k⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hk, HardySpace.inner_reproducingKernel,
      diskFunction_innerMul hΘ g (mem_ball_self one_pos)]
    simp [h 0 (mem_ball_self one_pos)]
  have h4 := (mem_modelSpace_iff hΘ).1 hf g
  have h5 : ⟪innerMul hΘ g, f.diskFunction 0 • k⟫_ℂ
      = f.diskFunction 0 * ⟪innerMul hΘ g, k⟫_ℂ := by
    rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, inner_smul_right]
  rw [← e2, inner_add_right, h5, h0, mul_zero, add_zero, ← e1,
    LinearIsometry.inner_map_map] at h4
  exact h4

/-- If `Θ = z θ`, the dimension of `K_Θ` is at most the dimension of `K_θ` plus one. -/
theorem finrank_modelSpace_le (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) [FiniteDimensional ℂ (modelSpace θ)] :
    FiniteDimensional ℂ (modelSpace Θ) ∧
      Module.finrank ℂ (modelSpace Θ) ≤ Module.finrank ℂ (modelSpace θ) + 1 := by
  have h' := finrank_modelSpace_blaschke_mul (Θ := Θ) hθ (a := 0) (by simp)
    fun z hz ↦ by simpa using h z hz
  exact ⟨h'.1.2 inferInstance, (h'.2 inferInstance).le⟩

/-- The embedding of `K_Θ = ℂ ⊕ z K_θ` in `L²(σ)`: it gives the boundary values of the functions
`f = G₁ + G₂ θ` with `G₁` and `G₂` in the disc algebra. -/
theorem IsClarkMeasure.exists_embedding_mul (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) (hσ : IsClarkMeasure θ σ) :
    ∃ J : modelSpace Θ →L[ℂ] Lp ℂ 2 σ, ∀ (f : modelSpace Θ) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      J f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ := by
  have := hσ.isFiniteMeasure
  obtain ⟨J₀, hJ₀⟩ := hσ.exists_embedding_smul hθ 1 fun _ ↦ by simp
  set one : Lp ℂ 2 σ := ContinuousMap.toLp (E := ℂ) 2 σ ℂ 1 with hone
  let S : modelSpace Θ →L[ℂ] modelSpace θ :=
    (backwardShift.comp (modelSpace Θ).subtypeL).codRestrict (modelSpace θ)
      fun f ↦ backwardShift_mem_of_eq_mul hθ h f.property
  let ev : modelSpace Θ →L[ℂ] ℂ :=
    (innerSL ℂ (HardySpace.reproducingKernel ⟨0, mem_ball_self one_pos⟩)).comp
      (modelSpace Θ).subtypeL
  have hev : ∀ f : modelSpace Θ, ev f = (f : HardySpace).diskFunction 0 := fun f ↦
    HardySpace.inner_reproducingKernel _ _
  refine ⟨ev.smulRight one + J₀.toContinuousLinearMap.comp S, fun f G₁ G₂ hG₁ hG₂ hf ↦ ?_⟩
  set c := (f : HardySpace).diskFunction 0
  have hG : InDiscAlgebra fun z ↦ G₁ z - c :=
    ⟨hG₁.left.sub continuousOn_const, hG₁.right.sub (differentiableOn_const _)⟩
  have h1 := hJ₀ (S f) (fun z ↦ G₁ z - c) G₂ hG hG₂ fun z hz ↦ by
    have h2 := diskFunction_eq_add_backwardShift (f : HardySpace) hz
    rw [hf z hz] at h2
    change z * (backwardShift (f : HardySpace)).diskFunction z = G₁ z - c + G₂ z * θ z
    linear_combination -h2
  have e : (ev.smulRight one + J₀.toContinuousLinearMap.comp S) f = c • one + J₀ (S f) := by
    change ev f • one + J₀ (S f) = _
    rw [hev]
  rw [e]
  filter_upwards [Lp.coeFn_add (c • one) (J₀ (S f)), Lp.coeFn_smul c one,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σ (1 : C(Circle, ℂ)), h1] with ζ h2 h3 h4 h5
  rw [h2, Pi.add_apply, h3, Pi.smul_apply, hone, h4, h5]
  simp only [one_apply, smul_eq_mul, mul_one, one_mul]
  ring

/-- If `K_Θ` has dimension at least three, the Clark measure of `θ` is not concentrated at one
point. -/
theorem IsClarkMeasure.measure_compl_singleton_ne_zero (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) (hσ : IsClarkMeasure θ σ)
    (hB : ∀ n ≤ 2, ¬ IsFiniteBlaschke Θ n) (ζ : Circle) :
    σ {ζ}ᶜ ≠ 0 := by
  intro h0
  have := hσ.isFiniteMeasure
  obtain ⟨J₀, -⟩ := hσ.exists_embedding_smul hθ 1 fun _ ↦ by simp
  set one : Lp ℂ 2 σ := ContinuousMap.toLp (E := ℂ) 2 σ ℂ 1 with hone
  have hsmul : ∀ g : Lp ℂ 2 σ, g = g ζ • one := by
    intro g
    refine Lp.ext ?_
    have hae : ∀ᵐ τ ∂σ, τ = ζ := by
      rw [ae_iff]
      exact h0
    filter_upwards [hae, Lp.coeFn_smul (g ζ) one,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σ (1 : C(Circle, ℂ))] with τ h1 h2 h3
    rw [h2, Pi.smul_apply, hone, h3, h1]
    simp
  have hsurj : ∀ g : Lp ℂ 2 σ, g ∈ Submodule.span ℂ {one} := fun g ↦
    Submodule.mem_span_singleton.2 ⟨g ζ, (hsmul g).symm⟩
  obtain ⟨hfin, hdim⟩ := finrank_le_one_of_isometry (modelSpace θ) J₀ hsurj
  have h2 := finrank_modelSpace_le hθ h
  have := h2.left
  exact hB _ (by omega) (isFiniteBlaschke_of_finiteDimensional (IsInner.of_eq_mul hθ h))

/-- On the circle, `|1 - conj u ζ| = |ζ - u|`. -/
private lemma norm_one_sub_conj_mul (u : ℂ) (ζ : Circle) : ‖1 - conj u * ζ‖ = ‖(ζ : ℂ) - u‖ := by
  have e : 1 - conj u * ζ = ζ * conj ((ζ : ℂ) - u) := by
    rw [map_sub, mul_sub, Complex.mul_conj, Circle.normSq_coe, mul_comm (ζ : ℂ)]
    simp
  rw [e, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]

/-- If `σ` is not concentrated at one point, the integrals `∫ |ζ - u|² dσ` with `|u| ≤ 1` have a
positive lower bound. -/
private lemma exists_pos_le_integral_norm_sub_sq [IsFiniteMeasure σ]
    (hσ : ∀ τ : Circle, σ {τ}ᶜ ≠ 0) :
    ∃ v : ℝ, 0 < v ∧ ∀ u : ℂ, ‖u‖ ≤ 1 → v ≤ ∫ ζ : Circle, ‖(ζ : ℂ) - u‖ ^ 2 ∂σ := by
  set φ : ℂ → ℝ := fun u ↦ ∫ ζ : Circle, ‖(ζ : ℂ) - u‖ ^ 2 ∂σ with hφ
  have hvc : Continuous fun ζ : Circle ↦ (ζ : ℂ) := continuous_subtypeVal
  have hφc : Continuous φ := by
    have hF : Continuous (Function.uncurry fun (u : ℂ) (ζ : Circle) ↦ ‖(ζ : ℂ) - u‖ ^ 2) :=
      (((hvc.comp continuous_snd).sub continuous_fst).norm.pow 2)
    simpa only [hφ, setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := σ) hF isCompact_univ
  have hφpos : ∀ u : ℂ, 0 < φ u := fun u ↦ by
    have h0 : 0 ≤ φ u := integral_nonneg fun _ ↦ sq_nonneg _
    refine h0.lt_of_ne fun hu ↦ ?_
    have hae : ∀ᵐ ζ : Circle ∂σ, (ζ : ℂ) = u := by
      have hi : Integrable (fun ζ : Circle ↦ ‖(ζ : ℂ) - u‖ ^ 2) σ :=
        ((hvc.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      filter_upwards [(integral_eq_zero_iff_of_nonneg
        (fun ζ : Circle ↦ sq_nonneg ‖(ζ : ℂ) - u‖) hi).1 hu.symm] with ζ hζ
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hζ))
    have hex : ∃ τ : Circle, ∀ᵐ ζ : Circle ∂σ, ζ = τ := by
      by_cases hu1 : ‖u‖ = 1
      · refine ⟨⟨u, mem_sphere_zero_iff_norm.2 hu1⟩, ?_⟩
        filter_upwards [hae] with ζ hζ
        exact Circle.coe_injective hζ
      · refine ⟨1, ?_⟩
        filter_upwards [hae] with ζ hζ
        exact absurd (hζ ▸ Circle.norm_coe ζ) hu1
    obtain ⟨τ, hτ⟩ := hex
    exact hσ τ (ae_iff.1 hτ)
  obtain ⟨u₀, -, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) hφc.continuousOn
  exact ⟨φ u₀, hφpos u₀, fun u hu ↦ hmin (mem_closedBall_zero_iff.2 hu)⟩

/-- The integral in (3.1) is at least a quarter of `∫ |ζ - Θ(w)|² dσ`. -/
private lemma integral_norm_sub_sq_div_le [IsFiniteMeasure σ] {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) :
    (∫ ζ : Circle, ‖(ζ : ℂ) - u‖ ^ 2 ∂σ) / 4 ≤
      ∫ ζ : Circle, ‖(1 - conj u * ζ) / (1 - conj w * ζ)‖ ^ 2 ∂σ := by
  have hvc : Continuous fun ζ : Circle ↦ (ζ : ℂ) := continuous_subtypeVal
  have hint : ∀ {g : Circle → ℝ}, Continuous g → Integrable g σ := fun hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hne (ζ : Circle) : 1 - conj w * ζ ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe ζ).le hw
  have hgc : Continuous fun ζ : Circle ↦ (1 - conj u * ζ) / (1 - conj w * ζ) :=
    (continuous_const.sub (continuous_const.mul hvc)).div
      (continuous_const.sub (continuous_const.mul hvc)) hne
  rw [← integral_div]
  refine integral_mono (hint (((hvc.sub continuous_const).norm.pow 2).div_const _))
    (hint (hgc.norm.pow 2)) fun ζ ↦ ?_
  have h5 : ‖1 - conj w * ζ‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    linarith
  have h6 : 0 < ‖1 - conj w * ζ‖ := norm_pos_iff.2 (hne ζ)
  change ‖(ζ : ℂ) - u‖ ^ 2 / 4 ≤ ‖(1 - conj u * ζ) / (1 - conj w * ζ)‖ ^ 2
  rw [norm_div, div_pow, norm_one_sub_conj_mul u]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos h6 2) (by nlinarith)

/-- The inequality (3.1) for the kernels of large norm: they are compared with the kernels of
`K_θ`, whose norms in `L²(σ)` are known from the definition of the Clark measure. -/
private lemma div_four_le_integral_of_le (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) (hσ : IsClarkMeasure θ σ) [IsFiniteMeasure σ]
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, θ z ≠ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hbig : (2 * (1 + ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ‖)) ^ 2 ≤
      (1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2)) :
    (1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2) / 4 ≤
      ∫ ζ : Circle, ‖(1 - conj (Θ w) * ζ) / (1 - conj w * ζ)‖ ^ 2 ∂σ := by
  set A : ℝ := ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have hq : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  set N2 : ℝ := (1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2) with hN2
  have hN0 : 0 ≤ N2 := (sq_nonneg _).trans hbig
  have hne (ζ : Circle) : 1 - conj w * ζ ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe ζ).le hw1
  have hvc : Continuous fun ζ : Circle ↦ (ζ : ℂ) := continuous_subtypeVal
  have hgc : Continuous fun ζ : Circle ↦ (1 - conj (Θ w) * ζ) / (1 - conj w * ζ) :=
    (continuous_const.sub (continuous_const.mul hvc)).div
      (continuous_const.sub (continuous_const.mul hvc)) hne
  have huc : Continuous fun ζ : Circle ↦ (1 - conj (θ w)) / (1 - conj w * ζ) :=
    continuous_const.div (continuous_const.sub (continuous_const.mul hvc)) hne
  let G : C(Circle, ℂ) := ⟨_, hgc⟩
  let U : C(Circle, ℂ) := ⟨_, huc⟩
  set c : C(Circle, ℂ) := ContinuousMap.const Circle (conj (θ w)) with hc
  have hGU : G = U + c := by
    ext ζ
    change (1 - conj (Θ w) * ζ) / (1 - conj w * ζ)
      = (1 - conj (θ w)) / (1 - conj w * ζ) + conj (θ w)
    rw [div_add' _ _ _ (hne ζ), h w hw, map_mul]
    ring
  have hc1 : ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ c‖ ≤ A := by
    have e : c = conj (θ w) • (1 : C(Circle, ℂ)) := by
      ext ζ
      simp [hc]
    have h1A : ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ 1‖ ≤ A :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right hA0
        ((ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp))
    rw [e, map_smul, norm_smul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ.norm_le_one w hw)).trans h1A
  set K : ℝ := (1 - ‖θ w‖ ^ 2) / (1 - ‖w‖ ^ 2) with hK
  have hUK : ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ U‖ ^ 2 = K := by
    have hP := hσ.re_eq hw
    rw [re_add_div_sub, norm_one, one_pow] at hP
    have e : ∀ ζ : Circle, ‖U ζ‖ ^ 2 = ‖1 - θ w‖ ^ 2 / (1 - ‖w‖ ^ 2) *
        ((1 - ‖w‖ ^ 2) / ‖(ζ : ℂ) - w‖ ^ 2) := fun ζ ↦ by
      change ‖(1 - conj (θ w)) / (1 - conj w * ζ)‖ ^ 2 = _
      have e1 : ‖1 - conj (θ w)‖ = ‖1 - θ w‖ := by
        rw [← Complex.norm_conj (1 - θ w), map_sub, map_one]
      rw [norm_div, div_pow, e1, norm_one_sub_conj_mul]
      field_simp
    have h10 : ‖1 - θ w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (h1 w hw).symm)
    rw [norm_sq_toLp_eq_integral]
    simp only [e]
    rw [integral_const_mul, ← hP, hK]
    field_simp
  have htri : ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ U‖
      ≤ ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ G‖ + A := by
    have e : U = G - c := by rw [hGU, add_sub_cancel_right]
    rw [e, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hc1)
  set N := √N2
  have hNN : N ^ 2 = N2 := Real.sq_sqrt hN0
  have hNR : 2 * (1 + A) ≤ N := Real.le_sqrt_of_sq_le hbig
  have hNK : N - 1 ≤ ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ U‖ := by
    have h2 : N2 = K + ‖θ w‖ ^ 2 := by
      have h3 : ‖Θ w‖ = ‖w‖ * ‖θ w‖ := by rw [h w hw, norm_mul]
      rw [hN2, hK, h3]
      field_simp
      ring
    have h4 := pow_le_one₀ (n := 2) (norm_nonneg _) (hθ.norm_le_one w hw)
    have : 1 ≤ N := le_trans (by linarith) hNR
    refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hUK]
    nlinarith
  have h6 : N / 2 ≤ ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ G‖ := by linarith
  have h7 := pow_le_pow_left₀ (by positivity) h6 2
  rw [norm_sq_toLp_eq_integral σ G, div_pow, hNN] at h7
  norm_num at h7
  exact h7

/-- The reverse inequality (3.1) for the reproducing kernels, when `Θ` vanishes at the origin. -/
theorem IsClarkMeasure.exists_le_integral_modelKernel (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = z * θ z) (hσ : IsClarkMeasure θ σ)
    (hB : ∀ n ≤ 2, ¬ IsFiniteBlaschke Θ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1,
      C * ((1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ≤
        ∫ ζ : Circle, ‖(1 - conj (Θ w) * ζ) / (1 - conj w * ζ)‖ ^ 2 ∂σ := by
  have := hσ.isFiniteMeasure
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, θ z ≠ 1 := by
    refine hθ.eqOn_one_or_ne_one.resolve_left fun h1 ↦ hB 1 one_le_two ?_
    exact ⟨1, fun _ ↦ 0, by simp, fun _ ↦ by simp, fun z hz ↦ by simp [h z hz, h1 hz]⟩
  obtain ⟨v, hv0, hv⟩ := exists_pos_le_integral_norm_sub_sq (σ := σ)
    (hσ.measure_compl_singleton_ne_zero hθ h hB)
  set R : ℝ := 2 * (1 + ‖ContinuousMap.toLp (E := ℂ) 2 σ ℂ‖)
  have : 0 < R := by positivity
  refine ⟨min (1 / 4) (v / (4 * R ^ 2)), lt_min (by norm_num) (by positivity), fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := by simpa using hw
  have hΘ := IsInner.of_eq_mul hθ h
  have hN0 : 0 ≤ (1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
    refine div_nonneg ?_ (by nlinarith [norm_nonneg w])
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (hΘ.norm_le_one w hw)
    linarith
  by_cases hbig : R ^ 2 ≤ (1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2)
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hN0).trans ?_
    rw [one_div_mul_eq_div]
    exact div_four_le_integral_of_le hθ h hσ h1 hw hbig
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0).trans ?_
    refine le_trans ?_ (integral_norm_sub_sq_div_le hw1 (Θ w))
    refine le_trans ?_ (div_le_div_of_nonneg_right (hv _ (hΘ.norm_le_one w hw)) zero_le_four)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hbig).le hv0.le]

end ReverseCarleson

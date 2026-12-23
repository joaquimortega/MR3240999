/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Origin
public import ReverseCarleson.Model.Crofoot
public import ReverseCarleson.Model.Aleksandrov
import all ReverseCarleson.Model.Clark
import all ReverseCarleson.Model.Crofoot

/-!
# Theorem 3.1: failure of the reproducing kernel thesis in the model spaces

## Implementation notes

* SIMPLIFICATION: the paper takes `dμ = (1 - |a|²) / |1 - conj a Θ|² dμ_a`, with `a = Θ(0)`. This
  measure is comparable to the Clark measure `σ` of `Θ_a / z`, and the statement only asks for some
  `μ`, so we take `μ = σ` and put the factor into the embedding,
  `J f = √(1 - |a|²) / (1 + conj a ζ) · J_a (U f)`, where `U` is the Crofoot transform.
* `import all` is used only to unfold `InDiscAlgebra` and `frostmanShift`, whose bodies are not
  exposed by their modules.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

variable {θ : ℂ → ℂ} {a : ℂ} {σ : Measure Circle}

private lemma one_add_conj_mul_ne_zero (ha : ‖a‖ < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    1 + conj a * u ≠ 0 := by
  intro h
  have h1 : ‖conj a * u‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hu) ha
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at h1
  exact lt_irrefl _ h1

private lemma one_sub_conj_mul_ne_zero (ha : ‖a‖ < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    1 - conj a * u ≠ 0 := by
  have := one_add_conj_mul_ne_zero ha (u := -u) (by rwa [norm_neg])
  rwa [mul_neg, ← sub_eq_add_neg] at this

private lemma sqrt_sq_eq (ha : ‖a‖ < 1) :
    (√(1 - ‖a‖ ^ 2) : ℂ) ^ 2 = 1 - conj a * a := by
  have : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [← Complex.ofReal_pow, Real.sq_sqrt this, Complex.conj_mul']
  push_cast; ring

private lemma sqrt_pos' (ha : ‖a‖ < 1) : 0 < √(1 - ‖a‖ ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg a])

private lemma eventually_mem_ball (ζ : Circle) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  simpa [abs_of_pos hr.1] using hr.2

private lemma tendsto_radial_of_continuousOn {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (ζ : Circle) : Tendsto (fun r : ℝ ↦ G (r * ζ)) (𝓝[<] 1) (𝓝 (G ζ)) := by
  have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (𝓝[<] 1) (𝓝[closedBall 0 1] (ζ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ ↦ (r : ℂ) * ζ := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_ball ζ] with r hr using ball_subset_closedBall hr
  exact (hG ζ (by simp)).tendsto.comp h1

/-- Multiplication by a continuous function on `L²` of a finite measure on the circle. -/
private lemma exists_mulL [IsFiniteMeasure σ] {m : Circle → ℂ} (hm : Continuous m) :
    ∃ M : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ, ∀ g, M g =ᵐ[σ] fun ζ ↦ m ζ * g ζ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuousOn
  have hmem : MemLp m ∞ σ :=
    memLp_top_of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))
  refine ⟨(ContinuousLinearMap.mul ℂ ℂ).holderL σ ∞ 2 2 (hmem.toLp m), fun g ↦ ?_⟩
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hmem.toLp m) g,
    hmem.coeFn_toLp] with ζ h1 h2
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 (hmem.toLp m) g) ζ = _
  rw [h1, h2]
  rfl

private lemma diskFunction_sub' (x y : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (x - y).diskFunction z = x.diskFunction z - y.diskFunction z := by
  have h2 := (x - y).diskFunction_add y hz
  rw [sub_add_cancel] at h2
  rw [h2, add_sub_cancel_right]

/-- The boundary value of `Θ` on the support of the Clark measure. -/
private def bdry (a : ℂ) (ζ : Circle) : ℂ := (ζ + a) / (1 + conj a * ζ)

private lemma tendsto_theta_radial (hΘ : IsInner Θ) (ha : ‖a‖ < 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, frostmanShift a Θ z = z * θ z) {ζ : Circle}
    (hζ : Tendsto (fun r : ℝ ↦ θ (r * ζ)) (𝓝[<] 1) (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ Θ (r * ζ)) (𝓝[<] 1) (𝓝 (bdry a ζ)) := by
  have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ * θ (r * ζ)) (𝓝[<] 1) (𝓝 ζ) := by
    have h0 := (tendsto_radial_of_continuousOn (G := fun z ↦ z) continuousOn_id ζ).mul hζ
    rwa [mul_one] at h0
  have h2 := (h1.add_const a).div ((h1.const_mul (conj a)).const_add 1)
    (one_add_conj_mul_ne_zero ha (by simp))
  refine h2.congr' ?_
  filter_upwards [eventually_mem_ball ζ] with r hr
  have hd := one_sub_conj_mul_ne_zero ha (hΘ.norm_le_one _ hr)
  have hc : 1 - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha.le
  rw [Pi.div_apply, ← h _ hr]
  have e1 : frostmanShift a Θ (r * ζ) + a = (1 - conj a * a) * Θ (r * ζ) /
      (1 - conj a * Θ (r * ζ)) := by
    rw [frostmanShift, div_add' _ _ _ hd]; ring
  have e2 : 1 + conj a * frostmanShift a Θ (r * ζ) = (1 - conj a * a) /
      (1 - conj a * Θ (r * ζ)) := by
    rw [frostmanShift, mul_div_assoc', add_div' _ _ _ hd]; ring
  rw [e1, e2]
  field_simp

/-- If `f = G₁ + G₂ Θ` with `G₁`, `G₂` in the disc algebra, then the Crofoot transform of `f` is
`H₁ + H₂ θ`, and so `J f = G₁ + G₂ ϑ`. -/
private lemma ae_eq_of_decomp (hΘ : IsInner Θ) (ha : ‖a‖ < 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, frostmanShift a Θ z = z * θ z)
    (U : modelSpace Θ ≃ₗᵢ[ℂ] modelSpace (frostmanShift a Θ))
    (hU : ∀ f : modelSpace Θ, EqOn (U f : HardySpace).diskFunction
      (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
      (ball 0 1))
    (Ja : modelSpace (frostmanShift a Θ) →L[ℂ] Lp ℂ 2 σ)
    (hJa : ∀ (f : modelSpace (frostmanShift a Θ)) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      Ja f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ)
    {f : modelSpace Θ} {G₁ G₂ : ℂ → ℂ} (hG₁ : InDiscAlgebra G₁) (hG₂ : InDiscAlgebra G₂)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * Θ z) :
    ∀ᵐ ζ : Circle ∂σ, (√(1 - ‖a‖ ^ 2) : ℂ) / (1 + conj a * ζ) * Ja (U f) ζ =
      G₁ ζ + G₂ ζ * bdry a ζ := by
  set c : ℂ := (√(1 - ‖a‖ ^ 2) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_pos' ha).ne'
  have hcc : c ^ 2 = 1 - conj a * a := sqrt_sq_eq ha
  have key := hJa (U f) (fun z ↦ (G₁ z + a * G₂ z) / c) (fun z ↦ z * (conj a * G₁ z + G₂ z) / c)
    ⟨(hG₁.1.add (hG₂.1.const_smul a)).div_const c,
      (hG₁.2.add (hG₂.2.const_mul a)).div_const c⟩
    ⟨(continuousOn_id.mul ((hG₁.1.const_smul (conj a)).add hG₂.1)).div_const c,
      (differentiableOn_id.mul ((hG₁.2.const_mul (conj a)).add hG₂.2)).div_const c⟩ ?_
  · filter_upwards [key] with ζ hζ
    have hd := one_add_conj_mul_ne_zero ha (u := ζ) (by simp)
    rw [hζ, bdry]
    field_simp
    ring
  · intro z hz
    have hd := one_sub_conj_mul_ne_zero ha (hΘ.norm_le_one _ hz)
    have e : z * θ z = (Θ z - a) / (1 - conj a * Θ z) := (h z hz).symm
    have e' : z * (conj a * G₁ z + G₂ z) / c * θ z = (conj a * G₁ z + G₂ z) / c * (z * θ z) := by
      ring
    refine (hU f hz).trans ?_
    beta_reduce
    rw [e', e, hf z hz]
    field_simp
    rw [hcc]
    ring

/-- `|Θ(0)| < 1`: otherwise `Θ` is a unimodular constant. -/
private lemma norm_apply_zero_lt_one (hΘ : IsInner Θ) (hB : ¬ IsFiniteBlaschke Θ 0) :
    ‖Θ 0‖ < 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine (hΘ.norm_le_one 0 h0).lt_of_ne fun h1 ↦ hB ?_
  have hmax : IsMaxOn (norm ∘ Θ) (ball 0 1) 0 := fun z hz ↦ by
    simpa [h1] using hΘ.norm_le_one z hz
  have hcst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hΘ.differentiableOn h0 hmax
  exact ⟨Θ 0, Fin.elim0, h1, fun i ↦ i.elim0, fun z hz ↦ by simpa using hcst hz⟩

private lemma norm_sq_eq_integral (g : Lp ℂ 2 σ) : ‖g‖ ^ 2 = ∫ ζ, ‖g ζ‖ ^ 2 ∂σ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g).symm.trans ?_
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ζ ↦ inner_self_eq_norm_sq_to_K _)

private lemma inDiscAlgebra_szego {w : ℂ} (hw : ‖w‖ < 1) :
    InDiscAlgebra fun z ↦ (1 - conj w * z)⁻¹ := by
  have h : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - conj w * z ≠ 0 := fun z hz ↦
    one_sub_conj_mul_ne_zero hw (by simpa using hz)
  have hd : Differentiable ℂ fun z ↦ 1 - conj w * z := by fun_prop
  exact ⟨hd.continuous.continuousOn.inv₀ h,
    hd.differentiableOn.inv fun z hz ↦ h z (ball_subset_closedBall hz)⟩

/-- The Crofoot transform of a reproducing kernel of `K_Θ` is a multiple of the reproducing kernel
of the model space of the Frostman shift. -/
private lemma crofoot_modelKernel (hΘ : IsInner Θ) (ha : ‖a‖ < 1)
    (U : modelSpace Θ ≃ₗᵢ[ℂ] modelSpace (frostmanShift a Θ))
    (hU : ∀ f : modelSpace Θ, EqOn (U f : HardySpace).diskFunction
      (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
      (ball 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {k : modelSpace Θ} (hk : IsModelKernel Θ w k)
    {k' : modelSpace (frostmanShift a Θ)} (hk' : IsModelKernel (frostmanShift a Θ) w k') :
    U k = ((√(1 - ‖a‖ ^ 2) : ℂ) / (1 - a * conj (Θ w)))⁻¹ • k' := by
  have hc0 : (√(1 - ‖a‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_pos' ha).ne'
  have hl0 : 1 - a * conj (Θ w) ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).2
      (one_sub_conj_mul_ne_zero ha (hΘ.norm_le_one w hw))
    simpa using this
  refine Subtype.ext (eq_of_eqOn_diskFunction fun z hz ↦ ?_)
  rw [Submodule.coe_smul, HardySpace.diskFunction_smul, hU k hz, hk' hz,
    modelKernel_frostmanShift hΘ ha hw hz]
  beta_reduce
  rw [hk hz]
  field_simp

/-- The norm of `J_a k` for a reproducing kernel `k` of `K_{zθ}`. -/
private lemma norm_sq_apply_modelKernel {Θ' : ℂ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ' z = z * θ z)
    (Ja : modelSpace Θ' →L[ℂ] Lp ℂ 2 σ)
    (hJa : ∀ (f : modelSpace Θ') (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      Ja f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ)
    {w : ℂ} (hw : ‖w‖ < 1) {k : modelSpace Θ'} (hk : IsModelKernel Θ' w k) :
    ‖Ja k‖ ^ 2 = ∫ ζ : Circle, ‖(1 - conj (Θ' w) * ζ) / (1 - conj w * ζ)‖ ^ 2 ∂σ := by
  set s : ℂ → ℂ := fun z ↦ (1 - conj w * z)⁻¹ with hs
  set t : ℂ := conj (Θ' w)
  have hsd : InDiscAlgebra s := inDiscAlgebra_szego hw
  have key := hJa k s (fun z ↦ -t * z * s z) hsd
    ⟨(continuousOn_const.mul continuousOn_id).mul hsd.1,
      (differentiableOn_id.const_mul (-t)).mul hsd.2⟩ fun z hz ↦ by
      rw [hk hz, modelKernel, h z hz, hs]
      ring
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [key] with ζ hζ
  rw [hζ, hs]
  congr 2
  ring

/-- Inequality (3.1) for the embedding `J_a` and the Crofoot transforms of the kernels. -/
private lemma exists_le_norm_apply_crofoot (hΘ : IsInner Θ) (ha : ‖a‖ < 1) (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, frostmanShift a Θ z = z * θ z)
    (hσ : IsClarkMeasure θ σ) (hB : ∀ n ≤ 2, ¬ IsFiniteBlaschke (frostmanShift a Θ) n)
    (U : modelSpace Θ ≃ₗᵢ[ℂ] modelSpace (frostmanShift a Θ))
    (hU : ∀ f : modelSpace Θ, EqOn (U f : HardySpace).diskFunction
      (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
      (ball 0 1))
    (Ja : modelSpace (frostmanShift a Θ) →L[ℂ] Lp ℂ 2 σ)
    (hJa : ∀ (f : modelSpace (frostmanShift a Θ)) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      Ja f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k →
      C * ‖k‖ ≤ ‖Ja (U k)‖ := by
  have hΘa := hΘ.frostmanShift ha
  obtain ⟨C, hC, hle⟩ := hσ.exists_le_integral_modelKernel hθ h hB
  refine ⟨√C, Real.sqrt_pos.2 hC, fun w hw k hk ↦ ?_⟩
  obtain ⟨k', hk', -⟩ := exists_isModelKernel hΘa hw
  have hUk := crofoot_modelKernel hΘ ha U hU hw hk hk'
  set l : ℂ := (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - a * conj (Θ w))
  have h1 : √C * ‖k'‖ ≤ ‖Ja k'‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hC.le, IsModelKernel.norm_sq hΘa hw hk',
      norm_sq_apply_modelKernel h Ja hJa (by simpa using hw) hk']
    exact hle w hw
  calc √C * ‖k‖ = ‖l⁻¹‖ * (√C * ‖k'‖) := by
        have e : ‖U k‖ = ‖l⁻¹‖ * ‖k'‖ := by
          rw [hUk, ← Submodule.norm_coe, Submodule.coe_smul, norm_smul, Submodule.norm_coe]
        rw [← U.norm_map k, e]; ring
    _ ≤ ‖l⁻¹‖ * ‖Ja k'‖ := by gcongr
    _ = ‖Ja (U k)‖ := by rw [hUk, map_smul, norm_smul]

/-- The function `1 - θ` is a nonzero element of `K_{zθ}`. -/
private lemma exists_one_sub_mem (hθ : IsInner θ) {Θ' : ℂ → ℂ} (hΘ' : IsInner Θ')
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ' z = z * θ z) (hB : ¬ IsFiniteBlaschke Θ' 1) :
    ∃ f : modelSpace Θ', f ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = 1 - θ z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set one : HardySpace := HardySpace.reproducingKernel ⟨0, h0⟩ with hone
  have hval : ∀ z ∈ ball (0 : ℂ) 1,
      (one - innerMul hθ one).diskFunction z = 1 - θ z := fun z hz ↦ by
    have hz' : ‖z‖ < 1 := by simpa using hz
    have e1 : one.diskFunction z = 1 := by
      rw [hone, HardySpace.diskFunction_reproducingKernel _ hz']
      simp
    rw [diskFunction_sub' _ _ hz', diskFunction_innerMul hθ one hz]
    simp [e1]
  have hmem : one - innerMul hθ one ∈ modelSpace Θ' := by
    refine (mem_modelSpace_iff hΘ').2 fun g ↦ ?_
    set x := innerMul isInner_id g with hx
    have e : innerMul hΘ' g = innerMul hθ x := by
      refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
      rw [diskFunction_innerMul hΘ' g hz, diskFunction_innerMul hθ x hz]
      beta_reduce
      rw [hx, diskFunction_innerMul isInner_id g hz, h z hz]
      ring
    have hzero : ∀ y : HardySpace, y.diskFunction 0 = 0 → ⟪y, one⟫_ℂ = 0 := fun y hy ↦ by
      rw [← inner_conj_symm, hone, HardySpace.inner_reproducingKernel]
      simp [hy]
    have hx0 : x.diskFunction 0 = 0 := by
      rw [hx, diskFunction_innerMul isInner_id g h0]
      simp
    have hx1 : (innerMul hθ x).diskFunction 0 = 0 := by
      rw [diskFunction_innerMul hθ x h0]
      simp [hx0]
    rw [e, inner_sub_right, LinearIsometry.inner_map_map, hzero _ hx0, hzero _ hx1, sub_zero]
  refine ⟨⟨_, hmem⟩, fun hf ↦ hB ?_, hval⟩
  have hf' : one - innerMul hθ one = 0 := congrArg Subtype.val hf
  refine ⟨1, fun _ ↦ 0, norm_one, by simp, fun z hz ↦ ?_⟩
  have := hval z hz
  rw [hf', HardySpace.diskFunction_zero, eq_comm, sub_eq_zero] at this
  simp [h z hz, ← this]

/-- The function `g₀ = U⁻¹ (1 - θ)` of the fourth part: `J_a U g₀ = 0`, and the radial limit of
`g₀` is `0`. -/
private lemma exists_ne_zero_apply_crofoot_eq_zero (hΘ : IsInner Θ) (ha : ‖a‖ < 1)
    (hθ : IsInner θ) (h : ∀ z ∈ ball (0 : ℂ) 1, frostmanShift a Θ z = z * θ z)
    (hσ : IsClarkMeasure θ σ) (hB : ¬ IsFiniteBlaschke (frostmanShift a Θ) 1)
    (U : modelSpace Θ ≃ₗᵢ[ℂ] modelSpace (frostmanShift a Θ))
    (hU : ∀ f : modelSpace Θ, EqOn (U f : HardySpace).diskFunction
      (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
      (ball 0 1))
    (Ja : modelSpace (frostmanShift a Θ) →L[ℂ] Lp ℂ 2 σ)
    (hJa : ∀ (f : modelSpace (frostmanShift a Θ)) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      Ja f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ) :
    ∃ g : modelSpace Θ, g ≠ 0 ∧ Ja (U g) = 0 ∧ ∀ᵐ ζ : Circle ∂σ,
      Tendsto (fun r : ℝ ↦ (g : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 0) := by
  have hc0 : (√(1 - ‖a‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_pos' ha).ne'
  obtain ⟨f₀, hf₀, hf₀v⟩ := exists_one_sub_mem hθ (hΘ.frostmanShift ha) h hB
  have hUg : U (U.symm f₀) = f₀ := U.apply_symm_apply f₀
  refine ⟨U.symm f₀, fun h0 ↦ hf₀ (U.symm.map_eq_zero_iff.1 h0), ?_, ?_⟩
  · have h1 : InDiscAlgebra fun _ ↦ 1 := ⟨continuousOn_const, differentiableOn_const 1⟩
    have h2 : InDiscAlgebra fun _ ↦ -1 := ⟨continuousOn_const, differentiableOn_const (-1)⟩
    rw [hUg]
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    filter_upwards [hJa f₀ _ _ h1 h2 fun z hz ↦ by rw [hf₀v z hz]; ring] with ζ e
    simpa using e
  · filter_upwards [hσ.ae_tendsto_radial hθ] with ζ hζ
    have hlim := ((((tendsto_theta_radial hΘ ha h hζ).const_mul (conj a)).const_sub 1).mul
      (hζ.const_sub 1)).div_const (√(1 - ‖a‖ ^ 2) : ℂ)
    rw [sub_self, mul_zero, zero_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_ball ζ] with r hr
    have hd := one_sub_conj_mul_ne_zero ha (hΘ.norm_le_one _ hr)
    have e := hU (U.symm f₀) hr
    rw [hUg, hf₀v _ hr] at e
    rw [e]
    field_simp

/-- The multiplier `√(1 - |a|²) / (1 + conj a ζ)` is bounded below. -/
private lemma norm_le_of_ae_eq_mul (ha : ‖a‖ < 1) {u v : Lp ℂ 2 σ}
    (h : v =ᵐ[σ] fun ζ : Circle ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 + conj a * ζ) * u ζ) :
    ‖u‖ ≤ 2 / ‖(√(1 - ‖a‖ ^ 2) : ℂ)‖ * ‖v‖ := by
  set c : ℂ := (√(1 - ‖a‖ ^ 2) : ℂ)
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (sqrt_pos' ha).ne')
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h] with ζ e
  have hd : 0 < ‖1 + conj a * ζ‖ :=
    norm_pos_iff.2 (one_add_conj_mul_ne_zero ha (by simp))
  have h2 : ‖1 + conj a * ζ‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    linarith
  have e2 : 2 / ‖c‖ * (‖c‖ / ‖1 + conj a * ζ‖) = 2 / ‖1 + conj a * ζ‖ := by field_simp
  rw [e, norm_mul, norm_div, ← mul_assoc, e2]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rwa [one_le_div hd]

/-- The general form of the first two parts: if `f = G₁ + G₂ Θ` with `G₁`, `G₂` in the disc
algebra, then `J f = G₁ + G₂ ϑ`, and this is the radial limit of `f`. -/
private lemma ae_eq_and_tendsto_of_decomp (hΘ : IsInner Θ) (ha : ‖a‖ < 1) (hθ : IsInner θ)
    (h : ∀ z ∈ ball (0 : ℂ) 1, frostmanShift a Θ z = z * θ z) (hσ : IsClarkMeasure θ σ)
    (U : modelSpace Θ ≃ₗᵢ[ℂ] modelSpace (frostmanShift a Θ))
    (hU : ∀ f : modelSpace Θ, EqOn (U f : HardySpace).diskFunction
      (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
      (ball 0 1))
    (Ja : modelSpace (frostmanShift a Θ) →L[ℂ] Lp ℂ 2 σ)
    (hJa : ∀ (f : modelSpace (frostmanShift a Θ)) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      Ja f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ)
    (J : modelSpace Θ →L[ℂ] Lp ℂ 2 σ)
    (hJf : ∀ f : modelSpace Θ, J f =ᵐ[σ] fun ζ : Circle ↦
      (√(1 - ‖a‖ ^ 2) : ℂ) / (1 + conj a * ζ) * Ja (U f) ζ)
    (f : modelSpace Θ) (G₁ G₂ : ℂ → ℂ) (hG₁ : InDiscAlgebra G₁) (hG₂ : InDiscAlgebra G₂)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, (f : HardySpace).diskFunction z = G₁ z + G₂ z * Θ z) :
    (J f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ * bdry a ζ) ∧ ∀ᵐ ζ : Circle ∂σ,
      Tendsto (fun r : ℝ ↦ (f : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 (J f ζ)) := by
  have h1 : J f =ᵐ[σ] fun ζ : Circle ↦ G₁ ζ + G₂ ζ * bdry a ζ := by
    filter_upwards [hJf f, ae_eq_of_decomp hΘ ha h U hU Ja hJa hG₁ hG₂ hf] with ζ e1 e2
    rw [e1, e2]
  refine ⟨h1, ?_⟩
  filter_upwards [h1, hσ.ae_tendsto_radial hθ] with ζ e1 e2
  rw [e1]
  refine ((tendsto_radial_of_continuousOn hG₁.1 ζ).add ((tendsto_radial_of_continuousOn
    hG₂.1 ζ).mul (tendsto_theta_radial hΘ ha h e2))).congr' ?_
  filter_upwards [eventually_mem_ball ζ] with r hr
  exact (hf _ hr).symm

/-- **Theorem 3.1**, for every inner function that is not a Blaschke product of degree at most two
(the final note of the paper). There are a finite measure `μ` on the circle and a bounded operator
`J : K_Θ → L²(μ)`, the embedding, such that:
* `J f` is the restriction of `f` to the circle if `f` is continuous on the closed disc (these
  functions are dense in `K_Θ`, `dense_continuous_modelSpace`, so `J` is unique);
* if `k` is a reproducing kernel, then `J k` is the radial limit of `k`, `μ`-almost everywhere;
* `C ‖k‖₂ ≤ ‖k‖_{L²(μ)}` for the reproducing kernels, inequality (3.1);
* there is a function `f ≠ 0` with `J f = 0`, with radial limit `0` `μ`-almost everywhere;
* there is no constant `C > 0` with `C ‖f‖₂ ≤ ‖f‖_{L²(μ)}` for the functions `f` of `K_Θ` that are
  continuous on the closed disc.

The paper writes `K_Θ ⊂ L²(μ)` and uses that every `f ∈ K_Θ` has boundary values `μ`-almost
everywhere (Poltoratski's theorem, reference [10] of the paper). We do not prove or claim this for a
general `f`: `J f` is defined by continuity from the functions that are continuous on the closed
disc, and it is identified with the radial limits of `f` only for those functions, for the
reproducing kernels and for the function `f` of the fourth part. -/
theorem theorem3_1_of_degree (hΘ : IsInner Θ) (hB : ∀ n ≤ 2, ¬ IsFiniteBlaschke Θ n) :
    ∃ (μ : Measure Circle) (_ : IsFiniteMeasure μ) (J : modelSpace Θ →L[ℂ] Lp ℂ 2 μ),
      (∀ (f : modelSpace Θ) (F : ℂ → ℂ), IsContinuousExtension (f : HardySpace) F →
        J f =ᵐ[μ] fun ζ : Circle ↦ F ζ) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k → ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (k : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 (J k ζ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k →
        C * ‖k‖ ≤ ‖J k‖) ∧
      (∃ f : modelSpace Θ, f ≠ 0 ∧ J f = 0 ∧ ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (f : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 0)) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : modelSpace Θ) (F : ℂ → ℂ),
        IsContinuousExtension (f : HardySpace) F → C * ‖f‖ ≤ ‖J f‖ := by
  have ha : ‖Θ 0‖ < 1 := norm_apply_zero_lt_one hΘ (hB 0 (by norm_num))
  set a := Θ 0 with haa
  have hΘa := hΘ.frostmanShift ha
  have hBa : ∀ n ≤ 2, ¬ IsFiniteBlaschke (frostmanShift a Θ) n := fun n hn h ↦
    hB n hn ((isFiniteBlaschke_frostmanShift_iff hΘ ha n).1 h)
  obtain ⟨θ, hθ, h⟩ := hΘa.exists_eq_mul (by simp [frostmanShift, ← haa])
  obtain ⟨σ, hσ⟩ := exists_isClarkMeasure hθ
  have : IsFiniteMeasure σ := hσ.1
  obtain ⟨Ja, hJa⟩ := hσ.exists_embedding_mul hθ h
  obtain ⟨U, hU⟩ := exists_crofoot hΘ ha
  set c : ℂ := (√(1 - ‖a‖ ^ 2) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_pos' ha).ne'
  have hd (ζ : Circle) : 1 + conj a * ζ ≠ 0 := one_add_conj_mul_ne_zero ha (by simp)
  obtain ⟨M, hM⟩ := exists_mulL (σ := σ) (m := fun ζ : Circle ↦ c / (1 + conj a * ζ))
    (continuous_const.div (by fun_prop) hd)
  set J := M.comp (Ja.comp U.toLinearIsometry.toContinuousLinearMap)
  have hJf (f : modelSpace Θ) : J f =ᵐ[σ] fun ζ : Circle ↦ c / (1 + conj a * ζ) * Ja (U f) ζ :=
    hM (Ja (U f))
  have hrep := ae_eq_and_tendsto_of_decomp hΘ ha hθ h hσ U hU Ja hJa J hJf
  have hcont (f : modelSpace Θ) (F : ℂ → ℂ) (hF : IsContinuousExtension (f : HardySpace) F) :
      J f =ᵐ[σ] fun ζ : Circle ↦ F ζ := by
    have h0 : InDiscAlgebra fun _ ↦ 0 := ⟨continuousOn_const, differentiableOn_const 0⟩
    have hFd : InDiscAlgebra F :=
      ⟨hF.1, (f : HardySpace).differentiableOn_diskFunction.congr hF.2.symm⟩
    filter_upwards [(hrep f F _ hFd h0 fun z hz ↦ by simp [hF.2 hz]).1] with ζ e
    simpa using e
  obtain ⟨g₀, hg0, hg1, hg2⟩ := exists_ne_zero_apply_crofoot_eq_zero hΘ ha hθ h hσ
    (hBa 1 (by norm_num)) U hU Ja hJa
  have hJg : J g₀ = 0 := by
    change M (Ja (U g₀)) = 0
    rw [hg1, map_zero]
  refine ⟨σ, this, J, hcont, fun w hw k hk ↦ ?_, ?_, ⟨g₀, hg0, hJg, hg2⟩, ?_⟩
  · have hw' : ‖w‖ < 1 := by simpa using hw
    have hs := inDiscAlgebra_szego hw'
    refine (hrep k _ (fun z ↦ -conj (Θ w) * (1 - conj w * z)⁻¹) hs
      ⟨continuousOn_const.mul hs.1, hs.2.const_mul _⟩ fun z hz ↦ ?_).2
    rw [hk hz, modelKernel]
    ring
  · obtain ⟨C, hC, hle⟩ := exists_le_norm_apply_crofoot hΘ ha hθ h hσ hBa U hU Ja hJa
    have : 0 < ‖c‖ := norm_pos_iff.2 hc0
    refine ⟨‖c‖ / 2 * C, by positivity, fun w hw k hk ↦ ?_⟩
    have hb : ‖Ja (U k)‖ ≤ 2 / ‖c‖ * ‖J k‖ := norm_le_of_ae_eq_mul ha (hJf k)
    calc ‖c‖ / 2 * C * ‖k‖ = ‖c‖ / 2 * (C * ‖k‖) := by ring
      _ ≤ ‖c‖ / 2 * (2 / ‖c‖ * ‖J k‖) :=
        mul_le_mul_of_nonneg_left ((hle w hw k hk).trans hb) (by positivity)
      _ = ‖J k‖ := by field_simp
  · rintro ⟨C, hC, hle⟩
    have hcl : IsClosed {f : modelSpace Θ | C * ‖f‖ ≤ ‖J f‖} :=
      isClosed_le (continuous_const.mul continuous_subtypeVal.norm) J.continuous.norm
    have hsub : {f : modelSpace Θ | ∃ F : ℂ → ℂ, IsContinuousExtension (f : HardySpace) F} ⊆
        {f | C * ‖f‖ ≤ ‖J f‖} := fun f ⟨F, hF⟩ ↦ hle f F hF
    have := closure_minimal hsub hcl ((dense_continuous_modelSpace hΘ).closure_eq ▸ mem_univ g₀)
    rw [mem_ofPred_eq, hJg, norm_zero] at this
    have hpos : 0 < ‖(g₀ : HardySpace)‖ := norm_pos_iff.2 fun h0 ↦ hg0 (Subtype.ext h0)
    exact this.not_gt (mul_pos hC hpos)

/-- **Theorem 3.1** of the paper, with `K_Θ ⊂ L²(μ)` understood as the bounded operator `J`, for an
inner function that is not a finite Blaschke product (the unimodular constants are the Blaschke
products of degree `0`). See `theorem3_1_of_degree` for the meaning of each part and for what is not
claimed. -/
theorem theorem3_1 (hΘ : IsInner Θ) (hB : ∀ n, ¬ IsFiniteBlaschke Θ n) :
    ∃ (μ : Measure Circle) (_ : IsFiniteMeasure μ) (J : modelSpace Θ →L[ℂ] Lp ℂ 2 μ),
      (∀ (f : modelSpace Θ) (F : ℂ → ℂ), IsContinuousExtension (f : HardySpace) F →
        J f =ᵐ[μ] fun ζ : Circle ↦ F ζ) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k → ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (k : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 (J k ζ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k →
        C * ‖k‖ ≤ ‖J k‖) ∧
      (∃ f : modelSpace Θ, f ≠ 0 ∧ J f = 0 ∧ ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (f : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 0)) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : modelSpace Θ) (F : ℂ → ℂ),
        IsContinuousExtension (f : HardySpace) F → C * ‖f‖ ≤ ‖J f‖ :=
  theorem3_1_of_degree hΘ fun n _ ↦ hB n

end ReverseCarleson

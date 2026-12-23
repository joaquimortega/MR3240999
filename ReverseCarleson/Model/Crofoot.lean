/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Dimension
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# The Frostman shift and the Crofoot transform

## Implementation notes

* NOTEBOOK: the paper prints `1 - conj a * Θ w` in the constant `c_{a,w}`; a conjugate is
  missing, the correct constant is the one of `modelKernel_frostmanShift`.
* SIMPLIFICATION: for surjectivity only `U ∘ V = 1` is needed, and the orthogonality of `U f` to
  `Θ_a H²` follows from `g = f + conj a Θ g`, without series.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ} {a : ℂ}

/-- The Frostman shift `Θ_a = (Θ - a) / (1 - conj a Θ)`. -/
def frostmanShift (a : ℂ) (Θ : ℂ → ℂ) (z : ℂ) : ℂ := (Θ z - a) / (1 - conj a * Θ z)

private theorem one_sub_mul_ne_zero {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    1 - x * y ≠ 0 := by
  refine sub_ne_zero.2 fun hc ↦ ?_
  have : ‖x * y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx
  rw [← hc, norm_one] at this
  exact this.false

private theorem frostmanShift_eq_blaschkeFactor (ha : ‖a‖ < 1) (Θ : ℂ → ℂ) (z : ℂ) :
    ReverseCarleson.frostmanShift a Θ z = blaschkeFactor a (Θ z) :=
  (blaschkeFactor_of_norm_lt_one ha (Θ z)).symm

/-- The Frostman shift of an inner function is an inner function. -/
theorem IsInner.frostmanShift (hΘ : IsInner Θ) (ha : ‖a‖ < 1) : IsInner (frostmanShift a Θ) := by
  have hac : ‖conj a‖ < 1 := by rwa [Complex.norm_conj]
  refine ⟨?_, fun z hz ↦ ?_, ?_⟩
  · exact (hΘ.differentiableOn.sub_const a).div
      ((differentiableOn_const 1).sub (hΘ.differentiableOn.const_mul _))
      fun z hz ↦ one_sub_mul_ne_zero hac (hΘ.norm_le_one z hz)
  · rw [frostmanShift_eq_blaschkeFactor ha]
    exact norm_blaschkeFactor_le_one ha.le (hΘ.norm_le_one z hz)
  · filter_upwards [hΘ.tendsto_norm] with t ht
    set w : ℝ → ℂ := fun r ↦ Θ (r * AddCircle.toCircle t)
    have hid (ζ : ℂ) : Complex.normSq (1 - conj a * ζ) - Complex.normSq (ζ - a) =
        (1 - Complex.normSq a) * (1 - Complex.normSq ζ) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have hmem : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖w r‖ ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact hΘ.norm_le_one _ (by simpa [abs_of_pos hr.1] using hr.2)
    have hsq : Tendsto (fun r ↦ 1 - ‖blaschkeFactor a (w r)‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
      have hlim : Tendsto (fun r ↦ (1 - ‖w r‖ ^ 2) / (1 - ‖a‖) ^ 2) (𝓝[<] 1) (𝓝 0) := by
        have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2)).div_const ((1 - ‖a‖) ^ 2)
        simpa using this
      have ha1 : 0 < 1 - ‖a‖ := sub_pos.2 ha
      have key : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ 1 - ‖blaschkeFactor a (w r)‖ ^ 2 ∧
          1 - ‖blaschkeFactor a (w r)‖ ^ 2 ≤ (1 - ‖w r‖ ^ 2) / (1 - ‖a‖) ^ 2 := by
        filter_upwards [hmem] with r hr
        have h1 := norm_blaschkeFactor_le_one ha.le hr
        refine ⟨sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h1), ?_⟩
        have hne := one_sub_mul_ne_zero hac hr
        have hd : 1 - ‖a‖ ≤ ‖1 - conj a * w r‖ := by
          refine le_trans ?_ (norm_sub_norm_le _ _)
          rw [norm_one, norm_mul, Complex.norm_conj]
          exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) hr) _
        have hd0 : 0 < ‖1 - conj a * w r‖ := norm_pos_iff.2 hne
        have he : 1 - ‖blaschkeFactor a (w r)‖ ^ 2 =
            (1 - ‖a‖ ^ 2) * (1 - ‖w r‖ ^ 2) / ‖1 - conj a * w r‖ ^ 2 := by
          have h2 := hid (w r)
          simp only [Complex.normSq_eq_norm_sq] at h2
          rw [blaschkeFactor_of_norm_lt_one ha, norm_div, div_pow, ← h2, sub_div,
            div_self (pow_ne_zero 2 hd0.ne')]
        have hw0 : 0 ≤ 1 - ‖w r‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hr)
        rw [he]
        refine div_le_div₀ hw0 ?_ (pow_pos ha1 2) (pow_le_pow_left₀ ha1.le hd 2)
        exact mul_le_of_le_one_left hw0 (sub_le_self _ (sq_nonneg _))
      exact squeeze_zero' (key.mono fun _ h ↦ h.1) (key.mono fun _ h ↦ h.2) hlim
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq).sqrt
    rw [sub_zero, Real.sqrt_one] at h1
    refine h1.congr fun r ↦ ?_
    rw [sub_sub_cancel, Real.sqrt_sq (norm_nonneg _), frostmanShift_eq_blaschkeFactor ha]

private theorem sqrt_mul_sqrt_eq (ha : ‖a‖ < 1) :
    (√(1 - ‖a‖ ^ 2) : ℂ) * (√(1 - ‖a‖ ^ 2) : ℂ) = 1 - conj a * a := by
  have h : 0 ≤ 1 - ‖a‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ha.le)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h, Complex.conj_mul']
  push_cast
  ring

/-- The Crofoot transform as an isometry of `K_Θ` into the model space of the Frostman shift. -/
private theorem exists_crofoot_isometry (hΘ : IsInner Θ) (ha : ‖a‖ < 1) :
    ∃ U : modelSpace Θ →ₗᵢ[ℂ] modelSpace (ReverseCarleson.frostmanShift a Θ), ∀ f : modelSpace Θ,
      EqOn (U f : HardySpace).diskFunction
        (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
        (ball 0 1) := by
  have hac : ‖conj a‖ < 1 := by rwa [Complex.norm_conj]
  have hne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 1 - conj a * Θ z ≠ 0 :=
    one_sub_mul_ne_zero hac (hΘ.norm_le_one z hz)
  have hΘa := hΘ.frostmanShift ha
  have h0 : 0 ≤ 1 - ‖a‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ha.le)
  choose g hg hgn using fun f : modelSpace Θ ↦ exists_div_one_sub_mul hΘ ha f.property
  set c : ℂ := (√(1 - ‖a‖ ^ 2) : ℂ) with hc
  have hdisk (f : modelSpace Θ) : EqOn (c • g f).diskFunction
      (fun z ↦ c / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z) (ball 0 1) := by
    intro z hz
    rw [HardySpace.diskFunction_smul, hg f hz]
    ring
  have hmem (f : modelSpace Θ) : c • g f ∈ modelSpace (ReverseCarleson.frostmanShift a Θ) := by
    refine Submodule.smul_mem _ _ ((mem_modelSpace_iff hΘa).2 fun h ↦ ?_)
    have hb : ∀ z ∈ ball (0 : ℂ) 1, 1 - ‖a‖ ≤ ‖1 - conj a * Θ z‖ := by
      intro z hz
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_one, norm_mul, Complex.norm_conj]
      exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) (hΘ.norm_le_one z hz)) _
    have ha' : 0 < 1 - ‖a‖ := sub_pos.2 ha
    obtain ⟨h', hh', -⟩ := exists_mul_bounded (G := fun z ↦ (1 - conj a * Θ z)⁻¹)
      (M := (1 - ‖a‖)⁻¹)
      (((differentiableOn_const 1).sub (hΘ.differentiableOn.const_mul _)).inv hne)
      (fun z hz ↦ by
        rw [norm_inv]
        exact inv_anti₀ ha' (hb z hz)) h
    have he : innerMul hΘa h = innerMul hΘ h' + (-a) • h' := by
      refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      rw [diskFunction_innerMul hΘa h hz, (innerMul hΘ h').diskFunction_add _ hz',
        HardySpace.diskFunction_smul, diskFunction_innerMul hΘ h' hz]
      simp only [hh' hz, ReverseCarleson.frostmanShift]
      ring
    have h1 : ⟪innerMul hΘ h', (f : HardySpace)⟫_ℂ = 0 := (mem_modelSpace_iff hΘ).1 f.property h'
    have h2 := eq_add_smul_innerMul hΘ ha (hg f)
    have h3 : ⟪innerMul hΘ h', g f⟫_ℂ = conj a * ⟪h', g f⟫_ℂ := by
      conv_lhs => rw [h2]
      rw [inner_add_right, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
        LinearIsometry.inner_map_map, h1, zero_add]
    rw [he, inner_add_left, inner_smul_left (𝕜 := ℂ) (E := HardySpace), h3, map_neg]
    ring
  refine ⟨⟨⟨⟨fun f ↦ ⟨c • g f, hmem f⟩, fun x y ↦ ?_⟩, fun d x ↦ ?_⟩, fun f ↦ ?_⟩, hdisk⟩
  · refine Subtype.ext (eq_of_eqOn_diskFunction fun z hz ↦ ?_)
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    change (c • g (x + y)).diskFunction z = (c • g x + c • g y).diskFunction z
    rw [(c • g x).diskFunction_add _ hz', hdisk _ hz, hdisk _ hz, hdisk _ hz]
    simp only [Submodule.coe_add, (x : HardySpace).diskFunction_add _ hz']
    ring
  · refine Subtype.ext (eq_of_eqOn_diskFunction fun z hz ↦ ?_)
    change (c • g (d • x)).diskFunction z = (d • (c • g x)).diskFunction z
    rw [HardySpace.diskFunction_smul (c • g x), hdisk _ hz, hdisk _ hz]
    simp only [Submodule.coe_smul, HardySpace.diskFunction_smul]
    ring
  · change ‖c • g f‖ = ‖(f : HardySpace)‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_smul, mul_pow, hc, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h0, hgn]

/-- **The Crofoot transform**: `f ↦ √(1 - |a|²) f / (1 - conj a Θ)` is an isometry of `K_Θ` onto the
model space of the Frostman shift. -/
theorem exists_crofoot (hΘ : IsInner Θ) (ha : ‖a‖ < 1) :
    ∃ U : modelSpace Θ ≃ₗᵢ[ℂ] modelSpace (frostmanShift a Θ), ∀ f : modelSpace Θ,
      EqOn (U f : HardySpace).diskFunction
        (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
        (ball 0 1) := by
  have hac : ‖conj a‖ < 1 := by rwa [Complex.norm_conj]
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  obtain ⟨U, hU⟩ := exists_crofoot_isometry hΘ ha
  obtain ⟨V, hV⟩ := exists_crofoot_isometry (hΘ.frostmanShift ha) ha'
  -- the second Frostman shift is `Θ` in the disc
  have hkey (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      (1 - conj (-a) * ReverseCarleson.frostmanShift a Θ z) * (1 - conj a * Θ z) =
        1 - conj a * a := by
    have hne := one_sub_mul_ne_zero hac (hΘ.norm_le_one z hz)
    simp only [ReverseCarleson.frostmanShift, map_neg]
    generalize Θ z = x at hne ⊢
    field_simp
    ring
  have haa : 1 - conj a * a ≠ 0 := one_sub_mul_ne_zero hac ha.le
  have hback : EqOn (ReverseCarleson.frostmanShift (-a) (ReverseCarleson.frostmanShift a Θ)) Θ
      (ball 0 1) := by
    intro z hz
    have hne := one_sub_mul_ne_zero hac (hΘ.norm_le_one z hz)
    have h1 := hkey z hz
    have h2 : 1 - conj (-a) * ReverseCarleson.frostmanShift a Θ z ≠ 0 :=
      left_ne_zero_of_mul (h1.trans_ne haa)
    rw [ReverseCarleson.frostmanShift, div_eq_iff h2, sub_neg_eq_add]
    simp only [ReverseCarleson.frostmanShift, map_neg]
    generalize Θ z = x at hne ⊢
    have hne' : 1 - x * conj a ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  have hsurj : Function.Surjective U := by
    intro y
    have hmem : (V y : HardySpace) ∈ modelSpace Θ := by
      rw [← modelSpace_congr hback]
      exact (V y).property
    refine ⟨⟨_, hmem⟩, Subtype.ext (eq_of_eqOn_diskFunction fun z hz ↦ ?_)⟩
    have hne := one_sub_mul_ne_zero hac (hΘ.norm_le_one z hz)
    have h1 := hkey z hz
    have h2 : 1 - conj (-a) * ReverseCarleson.frostmanShift a Θ z ≠ 0 :=
      left_ne_zero_of_mul (h1.trans_ne haa)
    rw [hU _ hz]
    simp only [hV y hz, norm_neg]
    have h3 := sqrt_mul_sqrt_eq ha
    rw [← h1] at h3
    set c : ℂ := (√(1 - ‖a‖ ^ 2) : ℂ)
    rw [← mul_assoc, div_mul_div_comm, h3, mul_comm (1 - conj a * Θ z), div_self
      (mul_ne_zero h2 hne), one_mul]
  -- `LinearIsometryEquiv.ofSurjective` does not elaborate here: two additive structures
  exact ⟨⟨LinearEquiv.ofBijective U.toLinearMap ⟨fun _ _ h ↦ U.injective h, hsurj⟩, U.norm_map⟩, hU⟩

/-- The Crofoot transform of the reproducing kernels, with the constant
`c_{a,w} = √(1 - |a|²) / (1 - a conj (Θ w))`. -/
theorem modelKernel_frostmanShift (hΘ : IsInner Θ) (ha : ‖a‖ < 1) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    modelKernel (frostmanShift a Θ) w z =
      (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) *
        ((√(1 - ‖a‖ ^ 2) : ℂ) / (1 - a * conj (Θ w)) * modelKernel Θ w z) := by
  have hac : ‖conj a‖ < 1 := by rwa [Complex.norm_conj]
  have h1 : 1 - conj a * Θ z ≠ 0 := one_sub_mul_ne_zero hac (hΘ.norm_le_one z hz)
  have h2 : 1 - a * conj (Θ w) ≠ 0 :=
    one_sub_mul_ne_zero ha (by rw [Complex.norm_conj]; exact hΘ.norm_le_one w hw)
  have key : 1 - conj (ReverseCarleson.frostmanShift a Θ w) *
      ReverseCarleson.frostmanShift a Θ z = (1 - conj a * a) *
        (1 - conj (Θ w) * Θ z) / ((1 - a * conj (Θ w)) * (1 - conj a * Θ z)) := by
    simp only [ReverseCarleson.frostmanShift, map_div₀, map_sub, map_one, map_mul,
      Complex.conj_conj]
    generalize Θ z = x at h1 ⊢
    generalize conj (Θ w) = y at h2 ⊢
    have h2' : 1 - y * a ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  rw [modelKernel, modelKernel, key, ← sqrt_mul_sqrt_eq ha]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The Frostman shift does not change the property of being a Blaschke product of degree `n`. -/
theorem isFiniteBlaschke_frostmanShift_iff (hΘ : IsInner Θ) (ha : ‖a‖ < 1) (n : ℕ) :
    IsFiniteBlaschke (frostmanShift a Θ) n ↔ IsFiniteBlaschke Θ n := by
  obtain ⟨U, -⟩ := exists_crofoot hΘ ha
  have hrank := U.toLinearEquiv.finrank_eq
  constructor
  · intro h
    obtain ⟨hfin, hn⟩ := h.finrank_modelSpace
    have : FiniteDimensional ℂ (modelSpace Θ) := Module.Finite.equiv U.toLinearEquiv.symm
    have h1 := isFiniteBlaschke_of_finiteDimensional hΘ
    rwa [hrank, hn] at h1
  · intro h
    obtain ⟨hfin, hn⟩ := h.finrank_modelSpace
    have : FiniteDimensional ℂ (modelSpace (frostmanShift a Θ)) :=
      Module.Finite.equiv U.toLinearEquiv
    have h1 := isFiniteBlaschke_of_finiteDimensional (hΘ.frostmanShift ha)
    rwa [← hrank, hn] at h1

end ReverseCarleson

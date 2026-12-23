/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.Analysis.Fourier.Hardy.HarmonicMajorant
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

/-!
# Multiplication by an inner function and the model space

For an inner function `Θ`, multiplication by `Θ` is an isometry `innerMul` of `H²`, and the model
space `K_Θ` is the orthogonal complement of its range (Section 3 of Hartmann, Massaneda, Nicolau
and Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces*, MR3240999). The file also gives the
backward shift, the reproducing kernels of `K_Θ`, and the formula for the norm of
`f / (1 - conj a Θ)` that is behind the Clark measures and the Crofoot transform.

Since `IsInner` only says that `|Θ(r e(t))| → 1` for almost every `t`, the isometry is proved by
computing the norms on the circles of radius `r < 1` and letting `r → 1⁻`.

## Implementation notes

* SIMPLIFICATION: in `exists_div_one_sub_mul` no series `∑ conj a ^ n Θ ^ n f` is used. The
  quotient `g = f / (1 - conj a Θ)` is in `H²` by `exists_mul_bounded`, and `g = f + conj a Θ g`
  is an orthogonal decomposition.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

private theorem diskFunction_sub' (x y : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (x - y).diskFunction z = x.diskFunction z - y.diskFunction z := by
  simpa [HardySpace.diskEvaluation_apply] using
    map_sub (HardySpace.diskEvaluation ⟨z, mem_ball_zero_iff.2 hz⟩) x y

/-- Two functions of `H²` with the same holomorphic function in the disc are equal. -/
theorem eq_of_eqOn_diskFunction {x y : HardySpace}
    (h : EqOn x.diskFunction y.diskFunction (ball 0 1)) : x = y := by
  refine sub_eq_zero.1 ((x - y).eqOn_diskFunction_zero_iff.1 fun z hz ↦ ?_)
  rw [diskFunction_sub' x y (by simpa using hz), h hz, sub_self, Pi.zero_apply]

/-- A function holomorphic in the disc is continuous on the circle of radius `r`, `|r| < 1`,
parametrized by `UnitAddCircle`. -/
theorem continuous_comp_circle {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ}
    (hr : |r| < 1) : Continuous fun t : UnitAddCircle ↦ F (r * AddCircle.toCircle t) :=
  hF.continuousOn.comp_continuous (continuous_const.mul
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) fun t ↦ by simpa using hr

private theorem eventually_abs_lt_one : ∀ᶠ r : ℝ in 𝓝[<] 1, |r| < 1 :=
  eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun _ hr ↦ abs_lt.mpr hr

private theorem memLp_comp_circle (h : HardySpace) {r : ℝ} (hr : |r| < 1) :
    MemLp (fun t ↦ h.diskFunction (r * AddCircle.toCircle t)) 2
      (AddCircle.haarAddCircle (T := 1)) :=
  (continuous_comp_circle h.differentiableOn_diskFunction hr).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- For `|w| ≤ 1` the denominator `1 - conj a * w` has modulus at least `1 - |a|`. -/
theorem one_sub_norm_le_norm_one_sub_conj_mul (a : ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - conj a * w‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one, norm_mul, Complex.norm_conj]
  exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) hw) _

/-- Schwarz–Pick type estimate for the Möbius map with zero `a`: for `|a| < 1` and `|w| ≤ 1`,
`1 - |(w - a) / (1 - conj a w)|² ≤ (1 - |a|²) / (1 - |a|)² * (1 - |w|²)`. -/
theorem one_sub_norm_sq_moebius_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖(w - a) / (1 - conj a * w)‖ ^ 2 ≤
      (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 * (1 - ‖w‖ ^ 2) := by
  have he := one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw ha)
  rw [pseudoHyperbolicExpr_def] at he
  rw [he, mul_comm (1 - ‖w‖ ^ 2), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_left (mul_nonneg ?_ ?_) (pow_pos (sub_pos.2 ha) 2)
    (pow_le_pow_left₀ (sub_pos.2 ha).le (one_sub_norm_le_norm_one_sub_conj_mul a hw) 2)
  · exact sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ha.le)
  · exact sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hw)

/-- The pairing of `H²` is the limit of the pairings on the circles of radius `r < 1`. -/
theorem tendsto_integral_conj_diskFunction_mul (g f : HardySpace) :
    Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle, conj (g.diskFunction (r * AddCircle.toCircle t)) *
      f.diskFunction (r * AddCircle.toCircle t) ∂AddCircle.haarAddCircle) (𝓝[<] 1)
      (𝓝 ⟪g, f⟫_ℂ) := by
  let F : HardySpace → ℝ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fun h r ↦
    if hr : |r| < 1 then (memLp_comp_circle h hr).toLp _ else 0
  have hF (h : HardySpace) : Tendsto (F h) (𝓝[<] 1)
      (𝓝 (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine h.tendsto_eLpNorm_diskFunction_sub.congr' ?_
    filter_upwards [eventually_abs_lt_one] with r hr
    refine eLpNorm_congr_ae ?_
    simp only [F, hr, ↓reduceDIte]
    filter_upwards [(memLp_comp_circle h hr).coeFn_toLp] with t ht
    simp [ht]
  rw [Submodule.coe_inner]
  refine ((hF g).inner (hF f)).congr' ?_
  filter_upwards [eventually_abs_lt_one] with r hr
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  simp only [F, hr, ↓reduceDIte]
  filter_upwards [(memLp_comp_circle g hr).coeFn_toLp, (memLp_comp_circle f hr).coeFn_toLp]
    with t ht ht'
  rw [ht, ht', RCLike.inner_apply']

/-- The square means of `h ∈ H²` on the circles of radius `r → 1` converge to `‖h‖²`. -/
theorem tendsto_integral_norm_sq_diskFunction (h : HardySpace) :
    Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
      ‖h.diskFunction (r * AddCircle.toCircle t)‖ ^ 2 ∂AddCircle.haarAddCircle) (𝓝[<] 1)
      (𝓝 (‖h‖ ^ 2)) := by
  refine h.tendsto_circleAverage_norm_sq_diskFunction.congr fun r ↦ ?_
  simpa only [add_zero] using (AddCircle.integral_haarAddCircle_comp_toCircle
    (T := 1) (fun w ↦ ‖h.diskFunction w‖ ^ 2) 0 r).symm

/-- The dilations of `h ∈ H²` converge to the boundary function in `L²`. -/
theorem tendsto_integral_norm_sq_diskFunction_sub (h : HardySpace) :
    Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
      ‖h.diskFunction (r * AddCircle.toCircle t) -
        (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 0) := by
  have h1 := h.tendsto_eLpNorm_diskFunction_sub
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have h3 := h2.pow 2
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_abs_lt_one] with r hr
  have hm : MemLp (fun t ↦ h.diskFunction (r * AddCircle.toCircle t) -
      (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) 2 AddCircle.haarAddCircle :=
    (memLp_comp_circle h hr).sub (Lp.memLp _)
  have h0 : 0 ≤ ∫ t : UnitAddCircle, ‖h.diskFunction (r * AddCircle.toCircle t) -
      (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ by positivity
  simp only [Function.comp_apply]
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- For an inner function `Θ` and `h ∈ H²`, the integrals of `(1 - |Θ|²) |h|²` on the circles of
radius `r` tend to `0` as `r → 1⁻`. -/
theorem tendsto_integral_one_sub_norm_sq_mul (hΘ : IsInner Θ) (h : HardySpace) :
    Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle, (1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2) *
      ‖h.diskFunction (r * AddCircle.toCircle t)‖ ^ 2 ∂AddCircle.haarAddCircle) (𝓝[<] 1)
      (𝓝 0) := by
  set b : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
  have hb : Integrable (fun t ↦ ‖b t‖ ^ 2) AddCircle.haarAddCircle :=
    (Lp.memLp b).integrable_norm_pow two_ne_zero
  have hbound {r : ℝ} (hr : |r| < 1) (t : UnitAddCircle) :
      0 ≤ 1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2 ∧
        1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2 ≤ 1 := by
    have h1 := hΘ.norm_le_one (r * AddCircle.toCircle t) (by simpa using hr)
    have h2 := pow_le_one₀ (n := 2) (norm_nonneg _) h1
    exact ⟨by linarith, by linarith [sq_nonneg ‖Θ (r * AddCircle.toCircle t)‖]⟩
  have hmeas {r : ℝ} (hr : |r| < 1) : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ 1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2)
      AddCircle.haarAddCircle :=
    (continuous_const.sub ((continuous_comp_circle hΘ.differentiableOn hr).norm.pow
      2)).aestronglyMeasurable
  have hint {r : ℝ} (hr : |r| < 1) : Integrable
      (fun t : UnitAddCircle ↦ (1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2) * ‖b t‖ ^ 2)
      AddCircle.haarAddCircle := by
    refine hb.bdd_mul (c := 1) (hmeas hr) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hbound hr t).1]
    exact (hbound hr t).2
  have h2 : Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
      (1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2) * ‖b t‖ ^ 2 ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 (∫ _ : UnitAddCircle, (0 : ℝ) ∂AddCircle.haarAddCircle)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖b t‖ ^ 2) ?_ ?_ hb ?_
    · filter_upwards [eventually_abs_lt_one] with r hr
      exact (hint hr).aestronglyMeasurable
    · filter_upwards [eventually_abs_lt_one] with r hr
      refine Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (hbound hr t).1, norm_pow, norm_norm]
      exact mul_le_of_le_one_left (by positivity) (hbound hr t).2
    · filter_upwards [hΘ.tendsto_norm] with t ht
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2)).mul_const (‖b t‖ ^ 2)
      simpa using this
  rw [integral_zero] at h2
  have h3 := ((tendsto_integral_norm_sq_diskFunction_sub h).const_mul 2).add (h2.const_mul 2)
  rw [mul_zero, add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_abs_lt_one] with r hr
    exact integral_nonneg fun t ↦ mul_nonneg (hbound hr t).1 (by positivity)
  · filter_upwards [eventually_abs_lt_one] with r hr
    have hd : Integrable (fun t : UnitAddCircle ↦
        ‖h.diskFunction (r * AddCircle.toCircle t) - b t‖ ^ 2) AddCircle.haarAddCircle :=
      ((memLp_comp_circle h hr).sub (Lp.memLp b)).integrable_norm_pow two_ne_zero
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hd.const_mul 2)
      ((hint hr).const_mul 2)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦
      mul_nonneg (hbound hr t).1 (by positivity))
      ((hd.const_mul 2).add ((hint hr).const_mul 2)) (Eventually.of_forall fun t ↦ ?_)
    set u := h.diskFunction (r * AddCircle.toCircle t)
    set q := 1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2
    have hu : ‖u‖ ^ 2 ≤ 2 * ‖u - b t‖ ^ 2 + 2 * ‖b t‖ ^ 2 := by
      have := norm_le_norm_sub_add u (b t)
      nlinarith [norm_nonneg u, sq_nonneg (‖u - b t‖ - ‖b t‖)]
    have hq0 : 0 ≤ q := (hbound hr t).1
    have hq1 : q ≤ 1 := (hbound hr t).2
    calc q * ‖u‖ ^ 2 ≤ q * (2 * ‖u - b t‖ ^ 2 + 2 * ‖b t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hu hq0
      _ ≤ 2 * ‖u - b t‖ ^ 2 + 2 * (q * ‖b t‖ ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_right hq1 (sq_nonneg ‖u - b t‖)]

/-- The product of a function of `H²` and a bounded holomorphic function is in `H²`. -/
theorem exists_mul_bounded {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ M) (h : HardySpace) :
    ∃ g : HardySpace, EqOn g.diskFunction (fun z ↦ G z * h.diskFunction z) (ball 0 1) ∧
      ‖g‖ ≤ M * ‖h‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  obtain ⟨g, hg, hn⟩ := HardySpace.exists_eqOn_diskFunction_of_harmonic_majorant
    (F := fun z ↦ G z * h.diskFunction z) (hG.mul h.differentiableOn_diskFunction)
    (u := M ^ 2 • h.poissonMajorant)
    (fun w hw ↦ (h.harmonicOnNhd_poissonMajorant w hw).const_smul) fun w hw ↦ by
      have hw' : ‖w‖ < 1 := by simpa using hw
      rw [norm_mul, mul_pow, Pi.smul_apply, smul_eq_mul]
      gcongr
      · exact hM w hw
      · exact h.norm_sq_diskFunction_le_poissonMajorant hw'
  refine ⟨g, hg.symm, ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, h.poissonMajorant_zero, ← mul_pow] at hn
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hn

/-- Multiplication by an inner function is an isometry of `H²`. -/
theorem exists_innerMul (hΘ : IsInner Θ) :
    ∃ T : HardySpace →ₗᵢ[ℂ] HardySpace, ∀ h : HardySpace,
      EqOn (T h).diskFunction (fun z ↦ Θ z * h.diskFunction z) (ball 0 1) := by
  choose T hT _ using exists_mul_bounded hΘ.differentiableOn hΘ.norm_le_one
  have hnorm (h : HardySpace) : ‖T h‖ = ‖h‖ := by
    have h1 := (tendsto_integral_norm_sq_diskFunction h).sub
      (tendsto_integral_one_sub_norm_sq_mul hΘ h)
    rw [sub_zero] at h1
    have h2 : ‖T h‖ ^ 2 = ‖h‖ ^ 2 := by
      refine tendsto_nhds_unique (tendsto_integral_norm_sq_diskFunction (T h)) (h1.congr' ?_)
      filter_upwards [eventually_abs_lt_one] with r hr
      have hi : Integrable (fun t : UnitAddCircle ↦
          ‖h.diskFunction (r * AddCircle.toCircle t)‖ ^ 2) AddCircle.haarAddCircle :=
        (memLp_comp_circle h hr).integrable_norm_pow two_ne_zero
      have hi' : Integrable (fun t : UnitAddCircle ↦
          ‖(T h).diskFunction (r * AddCircle.toCircle t)‖ ^ 2) AddCircle.haarAddCircle :=
        (memLp_comp_circle (T h) hr).integrable_norm_pow two_ne_zero
      have he (t : UnitAddCircle) : (1 - ‖Θ (r * AddCircle.toCircle t)‖ ^ 2) *
          ‖h.diskFunction (r * AddCircle.toCircle t)‖ ^ 2 =
          ‖h.diskFunction (r * AddCircle.toCircle t)‖ ^ 2 -
            ‖(T h).diskFunction (r * AddCircle.toCircle t)‖ ^ 2 := by
        rw [hT h (show (r : ℂ) * AddCircle.toCircle t ∈ ball (0 : ℂ) 1 by simpa using hr)]
        simp only [norm_mul]
        ring
      simp only [he]
      rw [integral_sub hi hi', sub_sub_cancel]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  refine ⟨⟨⟨⟨T, fun x y ↦ ?_⟩, fun c x ↦ ?_⟩, hnorm⟩, hT⟩
  · refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [(T x).diskFunction_add _ hz', hT _ hz, hT _ hz, hT _ hz]
    simp only [x.diskFunction_add _ hz', mul_add]
  · refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    rw [RingHom.id_apply, (T x).diskFunction_smul, hT _ hz, hT _ hz]
    simp only [x.diskFunction_smul]
    ring

/-- Multiplication by the inner function `Θ`, as an isometry of `H²`. -/
def innerMul (hΘ : IsInner Θ) : HardySpace →ₗᵢ[ℂ] HardySpace := (exists_innerMul hΘ).choose

/-- The holomorphic function of `innerMul hΘ h` is `Θ h`. -/
theorem diskFunction_innerMul (hΘ : IsInner Θ) (h : HardySpace) :
    EqOn (innerMul hΘ h).diskFunction (fun z ↦ Θ z * h.diskFunction z) (ball 0 1) :=
  (exists_innerMul hΘ).choose_spec h

/-- The model space is the orthogonal complement of `Θ H²`. -/
theorem mem_modelSpace_iff (hΘ : IsInner Θ) {f : HardySpace} :
    f ∈ modelSpace Θ ↔ ∀ h : HardySpace, ⟪innerMul hΘ h, f⟫_ℂ = 0 := by
  have he : innerMultiples Θ = LinearMap.range (innerMul hΘ).toLinearMap := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro g ⟨h, hg⟩
      exact ⟨h, eq_of_eqOn_diskFunction ((diskFunction_innerMul hΘ h).trans hg.symm)⟩
    · rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨h, diskFunction_innerMul hΘ h⟩
  rw [modelSpace, he, Submodule.mem_orthogonal]
  exact ⟨fun H h ↦ H _ ⟨h, rfl⟩, fun H u ⟨h, hu⟩ ↦ hu ▸ H h⟩

/-- The model space depends only on the values of `Θ` in the disc. -/
theorem modelSpace_congr {Θ Θ' : ℂ → ℂ} (h : EqOn Θ Θ' (ball 0 1)) :
    modelSpace Θ = modelSpace Θ' := by
  unfold modelSpace innerMultiples
  congr 2
  ext g
  exact exists_congr fun k ↦ ⟨fun H z hz ↦ by rw [H hz]; simp [h hz],
    fun H z hz ↦ by rw [H hz]; simp [h hz]⟩

/-- The identity is an inner function. -/
theorem isInner_id : IsInner fun z ↦ z := by
  refine ⟨differentiableOn_id, fun z hz ↦ (by simpa using hz : ‖z‖ < 1).le,
    Eventually.of_forall fun t ↦ ?_⟩
  have h1 : Tendsto (fun r : ℝ ↦ |r|) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuous_abs.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using h1

/-- The backward shift `S* f = (f - f(0)) / z`: the adjoint of the multiplication by `z`. -/
def backwardShift : HardySpace →L[ℂ] HardySpace :=
  (innerMul isInner_id).toContinuousLinearMap.adjoint

/-- `f = f(0) + z S* f`. -/
theorem diskFunction_eq_add_backwardShift (f : HardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.diskFunction z = f.diskFunction 0 + z * (backwardShift f).diskFunction z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hz' : ‖z‖ < 1 := by simpa using hz
  set k := HardySpace.reproducingKernel ⟨z, hz⟩ with hk
  set k0 := HardySpace.reproducingKernel ⟨0, h0⟩ with hk0
  have hS : innerMul isInner_id (conj z • k) = k - k0 := by
    refine eq_of_eqOn_diskFunction fun v hv ↦ ?_
    have hv' : ‖v‖ < 1 := by simpa using hv
    have hne' : 1 - v * conj z ≠ 0 := by
      rw [mul_comm]
      exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hv'.le hz'
    rw [diskFunction_innerMul _ _ hv, diskFunction_sub' _ _ hv']
    simp only [HardySpace.diskFunction_smul, hk, hk0,
      HardySpace.diskFunction_reproducingKernel _ hv', map_zero, zero_mul, sub_zero, inv_one]
    linear_combination (-1 : ℂ) * mul_inv_cancel₀ hne'
  have h1 : ⟪conj z • k, backwardShift f⟫_ℂ = ⟪k - k0, f⟫_ℂ := by
    rw [backwardShift, ContinuousLinearMap.adjoint_inner_right, ← hS]
    rfl
  rw [inner_smul_left (𝕜 := ℂ) (E := HardySpace), inner_sub_left, hk, hk0,
    HardySpace.inner_reproducingKernel,
    HardySpace.inner_reproducingKernel, HardySpace.inner_reproducingKernel,
    Complex.conj_conj] at h1
  simp only at h1
  rw [h1]
  ring

/-- The decomposition `f = f(0) + z S* f` is orthogonal. -/
theorem norm_sq_eq_add_backwardShift (f : HardySpace) :
    ‖f‖ ^ 2 = ‖f.diskFunction 0‖ ^ 2 + ‖backwardShift f‖ ^ 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  set k0 := HardySpace.reproducingKernel ⟨0, h0⟩ with hk0
  set g := innerMul isInner_id (backwardShift f) with hg
  have hk (z : ℂ) (hz : ‖z‖ < 1) : k0.diskFunction z = 1 := by
    simp [hk0, HardySpace.diskFunction_reproducingKernel _ hz]
  have hf : f = f.diskFunction 0 • k0 + g := by
    refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [(f.diskFunction 0 • k0).diskFunction_add _ hz', k0.diskFunction_smul, hk z hz', mul_one,
      hg, diskFunction_innerMul _ _ hz]
    exact diskFunction_eq_add_backwardShift f hz
  have horth : ⟪f.diskFunction 0 • k0, g⟫_ℂ = 0 := by
    rw [inner_smul_left (𝕜 := ℂ) (E := HardySpace), hk0, HardySpace.inner_reproducingKernel]
    simp only
    rw [hg, diskFunction_innerMul _ _ h0]
    simp
  have hn : ‖k0‖ = 1 := by
    rw [hk0, HardySpace.norm_reproducingKernel]
    simp
  conv_lhs => rw [hf]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, hn, mul_one,
    hg, LinearIsometry.norm_map]
  ring

/-- The model space is invariant under the backward shift. -/
theorem backwardShift_mem_modelSpace (hΘ : IsInner Θ) {f : HardySpace} (hf : f ∈ modelSpace Θ) :
    backwardShift f ∈ modelSpace Θ := by
  rw [mem_modelSpace_iff hΘ] at hf ⊢
  intro h
  have hc : innerMul isInner_id (innerMul hΘ h) = innerMul hΘ (innerMul isInner_id h) := by
    refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    rw [diskFunction_innerMul _ _ hz, diskFunction_innerMul _ _ hz]
    simp only [diskFunction_innerMul hΘ _ hz, diskFunction_innerMul isInner_id _ hz]
    ring
  rw [backwardShift, ContinuousLinearMap.adjoint_inner_right]
  change ⟪innerMul isInner_id (innerMul hΘ h), f⟫_ℂ = 0
  rw [hc]
  exact hf _

/-- The reproducing kernel of the model space. -/
theorem exists_isModelKernel (hΘ : IsInner Θ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ k : modelSpace Θ, IsModelKernel Θ w k ∧
      ∀ f : modelSpace Θ, ⟪k, f⟫_ℂ = (f : HardySpace).diskFunction w := by
  set kw := HardySpace.reproducingKernel ⟨w, hw⟩ with hkw
  set k : HardySpace := kw - conj (Θ w) • innerMul hΘ kw with hk
  have hkK : k ∈ modelSpace Θ := by
    rw [mem_modelSpace_iff hΘ]
    intro h
    rw [hk, inner_sub_right, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
      LinearIsometry.inner_map_map,
      ← inner_conj_symm (innerMul hΘ h) kw, ← inner_conj_symm h kw, hkw,
      HardySpace.inner_reproducingKernel, HardySpace.inner_reproducingKernel]
    simp only
    rw [diskFunction_innerMul hΘ h hw, map_mul, sub_self]
  refine ⟨⟨k, hkK⟩, fun z hz ↦ ?_, fun f ↦ ?_⟩
  · have hz' : ‖z‖ < 1 := by simpa using hz
    change k.diskFunction z = modelKernel Θ w z
    rw [hk, diskFunction_sub' _ _ hz', HardySpace.diskFunction_smul,
      diskFunction_innerMul hΘ kw hz]
    simp only [hkw, HardySpace.diskFunction_reproducingKernel _ hz', modelKernel]
    ring
  · change ⟪k, (f : HardySpace)⟫_ℂ = _
    rw [hk, inner_sub_left, inner_smul_left (𝕜 := ℂ) (E := HardySpace),
      (mem_modelSpace_iff hΘ).1 f.property,
      mul_zero, sub_zero,
      hkw, HardySpace.inner_reproducingKernel]

/-- The norm of the reproducing kernel of the model space. -/
theorem IsModelKernel.norm_sq (hΘ : IsInner Θ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {k : modelSpace Θ} (hk : IsModelKernel Θ w k) :
    ‖k‖ ^ 2 = (1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
  obtain ⟨k', hk', hr⟩ := exists_isModelKernel hΘ hw
  have he : k = k' := Subtype.ext (eq_of_eqOn_diskFunction (hk.trans hk'.symm))
  subst he
  have h := hr k
  rw [inner_self_eq_norm_sq_to_K, hk hw, modelKernel, Complex.conj_mul',
    Complex.conj_mul'] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

/-- A function of `H²` whose holomorphic function is `f / (1 - conj a Θ)` solves
`g = f + conj a Θ g`. -/
theorem eq_add_smul_innerMul (hΘ : IsInner Θ) {a : ℂ} (ha : ‖a‖ < 1) {f g : HardySpace}
    (hg : EqOn g.diskFunction (fun z ↦ f.diskFunction z / (1 - conj a * Θ z)) (ball 0 1)) :
    g = f + conj a • innerMul hΘ g := by
  refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hne : 1 - conj a * Θ z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hΘ.norm_le_one z hz) ha
  rw [f.diskFunction_add _ hz', (innerMul hΘ g).diskFunction_smul, diskFunction_innerMul hΘ g hz]
  simp only [hg hz]
  generalize Θ z = c at hne ⊢
  field_simp
  ring

/-- For an inner function `Θ` and `|a| < 1`, the quotient `h / (1 - conj a Θ)` of a function of
`H²` is in `H²`. -/
theorem exists_div_one_sub_conj_mul (hΘ : IsInner Θ) {a : ℂ} (ha : ‖a‖ < 1) (h : HardySpace) :
    ∃ g : HardySpace,
      EqOn g.diskFunction (fun z ↦ h.diskFunction z / (1 - conj a * Θ z)) (ball 0 1) := by
  have ha' : 0 < 1 - ‖a‖ := sub_pos.2 ha
  have hb : ∀ z ∈ ball (0 : ℂ) 1, 1 - ‖a‖ ≤ ‖1 - conj a * Θ z‖ := fun z hz ↦
    one_sub_norm_le_norm_one_sub_conj_mul a (hΘ.norm_le_one z hz)
  obtain ⟨g, hg, -⟩ := exists_mul_bounded (G := fun z ↦ (1 - conj a * Θ z)⁻¹)
    (M := (1 - ‖a‖)⁻¹)
    (((differentiableOn_const 1).sub (hΘ.differentiableOn.const_mul _)).inv
      fun z hz ↦ norm_pos_iff.1 (ha'.trans_le (hb z hz)))
    (fun z hz ↦ by
      rw [norm_inv]
      exact inv_anti₀ ha' (hb z hz)) h
  exact ⟨g, fun z hz ↦ (hg hz).trans (inv_mul_eq_div _ _)⟩

/-- For `f` in the model space and `|a| < 1`, `(1 - |a|²) ‖f / (1 - conj a Θ)‖² = ‖f‖²`. -/
theorem exists_div_one_sub_mul (hΘ : IsInner Θ) {a : ℂ} (ha : ‖a‖ < 1) {f : HardySpace}
    (hf : f ∈ modelSpace Θ) :
    ∃ g : HardySpace,
      EqOn g.diskFunction (fun z ↦ f.diskFunction z / (1 - conj a * Θ z)) (ball 0 1) ∧
      (1 - ‖a‖ ^ 2) * ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
  obtain ⟨g, hg⟩ := exists_div_one_sub_conj_mul hΘ ha f
  refine ⟨g, hg, ?_⟩
  have he := eq_add_smul_innerMul hΘ ha hg
  have horth : ⟪f, conj a • innerMul hΘ g⟫_ℂ = 0 := by
    rw [inner_smul_right (𝕜 := ℂ) (E := HardySpace), inner_eq_zero_symm.1
      ((mem_modelSpace_iff hΘ).1 hf g), mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← he, norm_smul, Complex.norm_conj, LinearIsometry.norm_map] at h
  linear_combination h

end ReverseCarleson

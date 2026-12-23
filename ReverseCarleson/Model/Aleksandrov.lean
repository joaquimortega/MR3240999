/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Inner
public import ReverseCarleson.Model.KreinSmulian
public import ReverseCarleson.Model.Kolmogorov
public import AnalysisToolkit.CirclePolynomials.Hardy
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Aleksandrov's theorem: the continuous functions are dense in the model space

## Main results

* `dense_continuous_modelSpace`: **Aleksandrov's theorem**, the functions of `K_Θ` with a
  continuous extension to the closed disc are dense in `K_Θ`.
* `exists_hardySpace_of_eq_mul`: **Smirnov's theorem**, if `φ ∈ H²` and `φ = Θ G` with `G` in all
  the spaces `H^q`, `q < 1`, then `G ∈ H²`.
* `circleAverage_rpow_le_of_eq_mul`: dividing by an inner function preserves the bound of the
  means of order `q < 1`.

For the density, a vector `φ ∈ K_Θ` orthogonal to the continuous functions of `K_Θ` is considered.
The functionals on `C(𝕋)` whose Cauchy transform is `Θ G`, with `G` in all the `H^q`, form a
weak-star closed subspace (Krein–Smulian, Kolmogorov and Montel). Hence the pairing with `φ` lies
in it, so `φ = Θ G`, and Smirnov's theorem gives `φ ∈ Θ H²`, so `φ = 0`.

The paper (A. Hartmann, X. Massaneda, A. Nicolau and J. Ortega-Cerdà, *Reverse Carleson measures
in Hardy and model spaces*) quotes this theorem of Aleksandrov.

## Implementation notes

The Poisson bound for `‖G‖ ^ q` comes from the comparison of this subharmonic function with a
Poisson integral. It gives the locally uniform bounds needed for Montel's theorem and the
estimate in Smirnov's theorem.

SIMPLIFICATION: in Smirnov's theorem the uniform convergence `P_{z/ρ} → P_z` is not used. One has
`‖φ_ρ‖ ^ 2 ≤ (1 + x) ‖φ‖ ^ 2 + (1 + 1 / x) ‖φ_ρ - φ‖ ^ 2`, and dominated convergence applies to
the integral of `P_{z/ρ} ‖φ‖ ^ 2`. One parameter `x → 0` serves both for this inequality and for
the level `η = 1 - x` of the splitting.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- `G` is in `H^q` for every `q < 1`. -/
def InHardyBelowOne (G : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ G (ball 0 1) ∧ ∀ q ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
    Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 r ≤ C

private theorem norm_ofReal_mul_toCircle {ρ : ℝ} (hρ : 0 ≤ ρ) (t : UnitAddCircle) :
    ‖(ρ : ℂ) * AddCircle.toCircle t‖ = ρ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

private theorem continuous_rpow_comp_circle {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    {ρ q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hq : 0 ≤ q) :
    Continuous fun t : UnitAddCircle ↦ ‖G (ρ * AddCircle.toCircle t)‖ ^ q :=
  (continuous_comp_circle hG (abs_lt.2 ⟨by linarith, hρ1⟩)).norm.rpow_const fun _ ↦ Or.inr hq

private theorem poissonKernel_le_of_norm_le {w : ℂ} {a : ℝ} (hw : ‖w‖ ≤ a) (ha : a < 1)
    (t : UnitAddCircle) :
    poissonKernel 0 w (AddCircle.toCircle t) ≤ ((1 - a) ^ 2)⁻¹ := by
  have h1 : 1 - a ≤ dist w (AddCircle.toCircle t : ℂ) := by
    have := norm_sub_norm_le (AddCircle.toCircle t : ℂ) w
    rw [Circle.norm_coe] at this
    rw [dist_comm, dist_eq_norm]
    linarith
  refine (poissonKernel_le_of_le_dist (R := 1) (sub_pos.2 ha) ?_ ?_ h1).trans ?_
  · simpa using hw.trans ha.le
  · simp
  · rw [sub_zero, one_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖w‖]) (sq_nonneg _)

/-- The solution of the Dirichlet problem on the disc of radius `ρ`, with its representation as a
Poisson integral against the Haar measure. -/
private theorem exists_harmonic_eq_integral_poissonKernel {g : ℂ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ContinuousOn g (sphere 0 ρ)) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u (ball 0 ρ) ∧ ContinuousOn u (closedBall 0 ρ) ∧
      EqOn u g (sphere 0 ρ) ∧ ∀ w ∈ ball (0 : ℂ) ρ,
        u w = ∫ t : UnitAddCircle, poissonKernel 0 (w / ρ) (AddCircle.toCircle t)
          * g (ρ * AddCircle.toCircle t) ∂AddCircle.haarAddCircle := by
  obtain ⟨u, hh, hc, he⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := (0 : ℂ)) hg
  refine ⟨u, hh, hc, he, fun w hw ↦ ?_⟩
  have h : Real.circleAverage (poissonKernel 0 w • u) 0 ρ = u w :=
    InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul
      ⟨hh, by rwa [closure_ball 0 hρ.ne']⟩ hw
  rw [← h, circleAverage_zero_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hmem : (ρ : ℂ) * AddCircle.toCircle t ∈ sphere (0 : ℂ) ρ :=
    mem_sphere_zero_iff_norm.2 (norm_ofReal_mul_toCircle hρ.le t)
  have hsub : (ρ : ℂ) * AddCircle.toCircle t - w = ρ * (AddCircle.toCircle t - w / ρ) := by
    rw [mul_sub, mul_div_cancel₀ _ hρc]
  have hP : poissonKernel 0 w (ρ * AddCircle.toCircle t)
      = poissonKernel 0 (w / ρ) (AddCircle.toCircle t) := by
    simp only [poissonKernel_def, sub_zero]
    rw [hsub, norm_ofReal_mul_toCircle hρ.le, Circle.norm_coe, norm_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have := hρ.ne'
    field_simp
  simp only [Pi.smul_apply', hP, he hmem, smul_eq_mul]

/-- The **Poisson bound** for `‖G‖ ^ q`, `G` holomorphic in the disc. -/
private theorem norm_rpow_le_integral_poissonKernel {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) {q : ℝ} (hq : 0 ≤ q) {z : ℂ} {ρ : ℝ}
    (hz : ‖z‖ < ρ) (hρ1 : ρ < 1) :
    ‖G z‖ ^ q ≤ ∫ t : UnitAddCircle, poissonKernel 0 (z / ρ) (AddCircle.toCircle t)
      * ‖G (ρ * AddCircle.toCircle t)‖ ^ q ∂AddCircle.haarAddCircle := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hz
  set u : ℂ → ℝ := fun w ↦ ‖G w‖ ^ q
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have huc : ContinuousOn u (closedBall 0 ρ) :=
    (hG.continuousOn.mono hsub).norm.rpow_const fun _ _ ↦ Or.inr hq
  have hsh : SubharmonicOn u (ball 0 ρ) := by
    refine ⟨huc.mono ball_subset_closedBall, fun x hx ↦ Eventually.frequently ?_⟩
    have hx1 : x ∈ ball (0 : ℂ) 1 := hsub (ball_subset_closedBall hx)
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 isOpen_ball x hx1
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    exact AnalyticOnNhd.norm_rpow_le_setAverage_ball ((hG.analyticOnNhd isOpen_ball).mono
      ((closedBall_subset_ball hr.2).trans hεU)) hr.1 hq
  obtain ⟨v, hvh, hvc, hve, hvP⟩ := exists_harmonic_eq_integral_poissonKernel hρ (g := u)
    (huc.mono sphere_subset_closedBall)
  have hzb : z ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 hz
  exact (hsh.le_of_le_sphere huc hvh hvc (fun x hx ↦ (hve hx).ge) z
    (ball_subset_closedBall hzb)).trans_eq (hvP z hzb)

/-- Bounded means of `‖G‖ ^ q` give a pointwise bound for `‖G‖ ^ q` on compact parts of the
disc. -/
private theorem norm_rpow_le_of_circleAverage_le {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) {q C : ℝ} (hq : 0 ≤ q)
    (hC : ∀ r ∈ Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 r ≤ C) {z : ℂ}
    {ρ a : ℝ} (hz : ‖z‖ < ρ) (hρ1 : ρ < 1) (hza : ‖z‖ / ρ ≤ a) (ha : a < 1) :
    ‖G z‖ ^ q ≤ ((1 - a) ^ 2)⁻¹ * C := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hz
  have hzρ : ‖z / (ρ : ℂ)‖ ≤ a := by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine (norm_rpow_le_integral_poissonKernel hG hq hz hρ1).trans ?_
  have c := continuous_rpow_comp_circle hG hρ.le hρ1 hq
  refine (integral_mono (g := fun t ↦ ((1 - a) ^ 2)⁻¹ * ‖G (ρ * AddCircle.toCircle t)‖ ^ q)
    ((continuous_poissonKernel_toCircle (hzρ.trans_lt ha)).mul c).integrable_of_compactSpace
    (c.integrable_of_compactSpace.const_mul _) fun t ↦
      mul_le_mul_of_nonneg_right (poissonKernel_le_of_norm_le hzρ ha t)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  rw [integral_const_mul, ← circleAverage_zero_eq_integral (fun z ↦ ‖G z‖ ^ q)]
  exact mul_le_mul_of_nonneg_left (hC ρ ⟨hρ.le, hρ1⟩) (inv_nonneg.2 (sq_nonneg _))

/-- A continuous function on the circle, transported to the unit circle of the plane. -/
private theorem exists_continuousOn_sphere_eq (g : C(UnitAddCircle, ℂ)) :
    ∃ G : ℂ → ℂ, ContinuousOn G (sphere 0 1) ∧
      ∀ t : UnitAddCircle, G (AddCircle.toCircle t) = g t := by
  classical
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hmem : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ Submonoid.unitSphere ℂ := fun z hz ↦ hz
  let G : ℂ → ℂ := fun z ↦ if h : z ∈ sphere (0 : ℂ) 1 then g (e.symm ⟨z, hmem z h⟩) else 0
  refine ⟨G, ?_, fun t ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (sphere (0 : ℂ) 1).domRestrict G
        = fun z : sphere (0 : ℂ) 1 ↦ g (e.symm ⟨z.val, hmem z.val z.property⟩) :=
      funext fun z ↦ dite_eq_left z.property
    rw [this]
    exact g.continuous.comp (e.symm.continuous.comp
      (continuous_subtypeVal.subtype_mk fun z ↦ hmem z.val z.property))
  · have ht : (AddCircle.toCircle t : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    refine (dite_eq_left ht).trans (congrArg g ?_)
    refine (congrArg e.symm ?_).trans (e.symm_apply_apply t)
    exact Subtype.ext (by simp [e, AddCircle.homeomorphCircle_apply])

/-- A continuous function on the circle without negative Fourier coefficients is the boundary
function of an element of `H²` with a continuous extension to the closed disc. -/
private theorem exists_hardySpace_continuousExtension (g : C(UnitAddCircle, ℂ))
    (hg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff g n = 0) :
    ∃ x : HardySpace, (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g ∧
      ∃ F : ℂ → ℂ, IsContinuousExtension x F := by
  have hmem : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g ∈ hardySubmodule := by
    rw [mem_hardySubmodule_iff]
    intro n hn
    rw [AddCircle.fourierCoeff_toLp]
    exact hg n hn
  refine ⟨⟨_, hmem⟩, rfl, ?_⟩
  set x : HardySpace := ⟨_, hmem⟩
  obtain ⟨G, hG, hGt⟩ := exists_continuousOn_sphere_eq g
  obtain ⟨u, -, huc, -, huP⟩ := exists_harmonic_eq_integral_poissonKernel
    (g := fun z ↦ (G z).re) one_pos (Complex.continuous_re.comp_continuousOn hG)
  obtain ⟨v, -, hvc, -, hvP⟩ := exists_harmonic_eq_integral_poissonKernel
    (g := fun z ↦ (G z).im) one_pos (Complex.continuous_im.comp_continuousOn hG)
  refine ⟨fun w ↦ (u w : ℂ) + Complex.I * (v w : ℂ),
    (Complex.continuous_ofReal.comp_continuousOn huc).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hvc)), fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hP : Continuous fun t : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle t) :=
    continuous_poissonKernel_toCircle hw1
  simp only [huP w hw, hvP w hw, x.diskFunction_eq_integral_poissonKernel hw1,
    Complex.ofReal_one, div_one, one_mul, hGt]
  have h1 : Integrable (fun t ↦ poissonKernel 0 w (AddCircle.toCircle t) * (g t).re)
      AddCircle.haarAddCircle :=
    (hP.mul (Complex.continuous_re.comp g.continuous)).integrable_of_compactSpace
  have h2 : Integrable (fun t ↦ poissonKernel 0 w (AddCircle.toCircle t) * (g t).im)
      AddCircle.haarAddCircle :=
    (hP.mul (Complex.continuous_im.comp g.continuous)).integrable_of_compactSpace
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add h1.ofReal (h2.ofReal.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g]
    with t ht
  change (_ : ℂ) * (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g) t = _
  rw [ht]
  conv_lhs => rw [← Complex.re_add_im (g t)]
  push_cast
  ring

/-- The sets where an inner function is small on the circle of radius `ρ` have small measure. -/
private theorem tendsto_measureReal_norm_le (hΘ : IsInner Θ) {η : ℝ} (hη : η < 1) :
    Tendsto (fun ρ : ℝ ↦ AddCircle.haarAddCircle.real
      {t : UnitAddCircle | ‖Θ (ρ * AddCircle.toCircle t)‖ ≤ η}) (𝓝[<] 1) (𝓝 0) := by
  set E : ℝ → Set UnitAddCircle := fun ρ ↦ {t | ‖Θ (ρ * AddCircle.toCircle t)‖ ≤ η}
  have hρ : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hEm : ∀ ρ ∈ Ioo (0 : ℝ) 1, MeasurableSet (E ρ) := fun ρ h ↦
    (isClosed_le (continuous_comp_circle hΘ.differentiableOn
      (abs_lt.2 ⟨by linarith [h.1], h.2⟩)).norm
      continuous_const).measurableSet
  have h : Tendsto (fun ρ ↦ ∫ t, (E ρ).indicator (fun _ ↦ (1 : ℝ)) t ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 (∫ _ : UnitAddCircle, (0 : ℝ) ∂AddCircle.haarAddCircle)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hρ] with ρ h
      exact (aestronglyMeasurable_const.indicator (hEm ρ h))
    · exact Eventually.of_forall fun ρ ↦ ae_of_all _ fun t ↦
        (norm_indicator_le_norm_self _ _).trans_eq norm_one
    · filter_upwards [hΘ.tendsto_norm] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht.eventually (eventually_gt_nhds hη)] with ρ h
      exact (indicator_of_notMem (show t ∉ E ρ from not_le.2 h) _).symm
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [hρ] with ρ h
  exact integral_indicator_one (hEm ρ h)

/-- Hölder's inequality with a weight:
`∫ w f ^ q ≤ (∫ w f ^ s) ^ (q / s) * (∫ w) ^ (1 - q / s)` for `0 < q < s`. -/
private theorem integral_mul_rpow_le_rpow_mul_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w f : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hf0 : ∀ a, 0 ≤ f a)
    (hf : AEMeasurable f μ) (hw : Integrable w μ) {q s : ℝ} (hq : 0 < q) (hqs : q < s)
    (hwf : Integrable (fun a ↦ w a * f a ^ s) μ) :
    ∫ a, w a * f a ^ q ∂μ ≤ (∫ a, w a * f a ^ s ∂μ) ^ (q / s) * (∫ a, w a ∂μ) ^ (1 - q / s) := by
  have hs : 0 < s := hq.trans hqs
  have hsq : 0 < s - q := sub_pos.2 hqs
  have hpq : (s / q).HolderConjugate (s / (s - q)) := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_div hq).2 hqs, ?_⟩
    rw [inv_div, inv_div]
    field_simp
    ring
  have hF : ∀ a, (w a ^ (q / s) * f a ^ q) ^ (s / q) = w a * f a ^ s := fun a ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw0 a) _) (Real.rpow_nonneg (hf0 a) _),
      ← Real.rpow_mul (hw0 a), ← Real.rpow_mul (hf0 a), mul_div_cancel₀ _ hq.ne',
      div_mul_div_cancel₀ hs.ne', div_self hq.ne', Real.rpow_one]
  have hG : ∀ a, (w a ^ (1 - q / s)) ^ (s / (s - q)) = w a := fun a ↦ by
    have : (1 - q / s) * (s / (s - q)) = 1 := by
      have := hs.ne'
      have := hsq.ne'
      field_simp
    rw [← Real.rpow_mul (hw0 a), this, Real.rpow_one]
  have hF0 : ∀ a, 0 ≤ w a ^ (q / s) * f a ^ q := fun a ↦
    mul_nonneg (Real.rpow_nonneg (hw0 a) _) (Real.rpow_nonneg (hf0 a) _)
  have hG0 : ∀ a, 0 ≤ w a ^ (1 - q / s) := fun a ↦ Real.rpow_nonneg (hw0 a) _
  have hwm := hw.aemeasurable
  have hFm : MemLp (fun a ↦ w a ^ (q / s) * f a ^ q) (ENNReal.ofReal (s / q)) μ := by
    refine (integrable_norm_rpow_iff ((hwm.pow_const _).mul
      (hf.pow_const _)).aestronglyMeasurable (by simpa using div_pos hs hq)
      ENNReal.ofReal_ne_top).1 ?_
    simpa only [Pi.mul_apply, ENNReal.toReal_ofReal (div_pos hs hq).le,
      Real.norm_of_nonneg (hF0 _), hF]
      using hwf
  have hGm : MemLp (fun a ↦ w a ^ (1 - q / s)) (ENNReal.ofReal (s / (s - q))) μ := by
    refine (integrable_norm_rpow_iff (hwm.pow_const _).aestronglyMeasurable
      (by simpa using div_pos hs hsq) ENNReal.ofReal_ne_top).1 ?_
    simpa only [ENNReal.toReal_ofReal (div_pos hs hsq).le, Real.norm_of_nonneg (hG0 _), hG]
      using hw
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hF0) (ae_of_all _ hG0) hFm hGm
  have hFG : ∀ a, w a ^ (q / s) * f a ^ q * w a ^ (1 - q / s) = w a * f a ^ q := fun a ↦ by
    rw [mul_right_comm, ← Real.rpow_add_of_nonneg (hw0 a) (div_nonneg hq.le hs.le)
      (sub_nonneg.2 ((div_le_one hs).2 hqs.le)), add_sub_cancel, Real.rpow_one]
  simpa only [hF, hG, hFG, one_div_div, sub_div, div_self hs.ne'] using h

/-- The splitting of the circle of radius `ρ` according to the size of the inner function. -/
private theorem integral_mul_rpow_le_of_eq_mul (hΘ : IsInner Θ) {F G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hFG : ∀ z ∈ ball (0 : ℂ) 1, F z = Θ z * G z)
    {q s η ρ B M : ℝ} (hq : 0 < q) (hqs : q < s) (hη : 0 < η) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hB : Real.circleAverage (fun z ↦ ‖G z‖ ^ s) 0 ρ ≤ B) {w : UnitAddCircle → ℝ}
    (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t) (hwM : ∀ t, w t ≤ M) :
    ∫ t, w t * ‖G (ρ * AddCircle.toCircle t)‖ ^ q ∂AddCircle.haarAddCircle
      ≤ (η ^ q)⁻¹ * (∫ t, w t * ‖F (ρ * AddCircle.toCircle t)‖ ^ q ∂AddCircle.haarAddCircle)
        + M * (B ^ (q / s) * (AddCircle.haarAddCircle.real
          {t : UnitAddCircle | ‖Θ (ρ * AddCircle.toCircle t)‖ ≤ η}) ^ (1 - q / s)) := by
  set E : Set UnitAddCircle := {t | ‖Θ (ρ * AddCircle.toCircle t)‖ ≤ η} with hE
  have hs : 0 < s := hq.trans hqs
  have hM : 0 ≤ M := (hw0 0).trans (hwM 0)
  have hEm : MeasurableSet E :=
    (isClosed_le (continuous_comp_circle hΘ.differentiableOn
      (abs_lt.2 ⟨by linarith [hρ.1], hρ.2⟩)).norm
      continuous_const).measurableSet
  have hGc := continuous_rpow_comp_circle hG hρ.1.le hρ.2 hq.le
  have hGs := (continuous_rpow_comp_circle hG hρ.1.le hρ.2 hs.le).integrable_of_compactSpace
    (μ := AddCircle.haarAddCircle)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := (hΘ.differentiableOn.mul hG).congr hFG
  have hFc := continuous_rpow_comp_circle hFd hρ.1.le hρ.2 hq.le
  have h1 : Integrable (fun t ↦ w t * ‖G (ρ * AddCircle.toCircle t)‖ ^ q)
      AddCircle.haarAddCircle := (hw.mul hGc).integrable_of_compactSpace
  have h2 : Integrable (fun t ↦ (η ^ q)⁻¹ * (w t * ‖F (ρ * AddCircle.toCircle t)‖ ^ q))
      AddCircle.haarAddCircle := (hw.mul hFc).integrable_of_compactSpace.const_mul _
  have h3 : Integrable (E.indicator fun t ↦ ‖G (ρ * AddCircle.toCircle t)‖ ^ q)
      AddCircle.haarAddCircle := hGc.integrable_of_compactSpace.indicator hEm
  have hpt : ∀ t, w t * ‖G (ρ * AddCircle.toCircle t)‖ ^ q
      ≤ (η ^ q)⁻¹ * (w t * ‖F (ρ * AddCircle.toCircle t)‖ ^ q)
        + M * E.indicator (fun t ↦ ‖G (ρ * AddCircle.toCircle t)‖ ^ q) t := by
    intro t
    have hz : (ρ : ℂ) * AddCircle.toCircle t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_ofReal_mul_toCircle hρ.1.le]
      exact hρ.2
    have hηq : 0 < η ^ q := Real.rpow_pos_of_pos hη q
    have hF0 : 0 ≤ (η ^ q)⁻¹ * (w t * ‖F (ρ * AddCircle.toCircle t)‖ ^ q) :=
      mul_nonneg (inv_nonneg.2 hηq.le)
        (mul_nonneg (hw0 t) (Real.rpow_nonneg (norm_nonneg _) _))
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht]
      exact (mul_le_mul_of_nonneg_right (hwM t) (Real.rpow_nonneg (norm_nonneg _) _)).trans
        (le_add_of_nonneg_left hF0)
    · rw [indicator_of_notMem ht, mul_zero, add_zero]
      have hΘt : η ≤ ‖Θ (ρ * AddCircle.toCircle t)‖ := (not_le.1 ht).le
      have hle : η ^ q * ‖G (ρ * AddCircle.toCircle t)‖ ^ q
          ≤ ‖F (ρ * AddCircle.toCircle t)‖ ^ q := by
        rw [← Real.mul_rpow hη.le (norm_nonneg _), hFG _ hz, norm_mul]
        exact Real.rpow_le_rpow (mul_nonneg hη.le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hΘt (norm_nonneg _)) hq.le
      rw [le_inv_mul_iff₀ hηq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hle (hw0 t)
  have hH : ∫ t, E.indicator (fun t ↦ ‖G (ρ * AddCircle.toCircle t)‖ ^ q) t
      ∂AddCircle.haarAddCircle ≤ B ^ (q / s) * AddCircle.haarAddCircle.real E ^ (1 - q / s) := by
    set χ : UnitAddCircle → ℝ := E.indicator fun _ ↦ 1 with hχ
    have hind : ∀ (r : ℝ) t, χ t * ‖G (ρ * AddCircle.toCircle t)‖ ^ r
        = E.indicator (fun t ↦ ‖G (ρ * AddCircle.toCircle t)‖ ^ r) t := fun r t ↦ by
      by_cases ht : t ∈ E <;> simp [hχ, ht]
    have h := integral_mul_rpow_le_rpow_mul_rpow (μ := AddCircle.haarAddCircle) (w := χ)
      (f := fun t ↦ ‖G (ρ * AddCircle.toCircle t)‖)
      (fun t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t) (fun _ ↦ norm_nonneg _)
      (continuous_comp_circle hG (abs_lt.2 ⟨by linarith [hρ.1], hρ.2⟩)).norm.aemeasurable
      ((integrable_const 1).indicator hEm) hq hqs
      (by simpa only [hind] using hGs.indicator hEm)
    have hm : ∫ t, χ t ∂AddCircle.haarAddCircle = AddCircle.haarAddCircle.real E :=
      integral_indicator_one hEm
    simp only [hm, hind] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg measureReal_nonneg _))
    refine Real.rpow_le_rpow (integral_nonneg fun t ↦
      indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) t) ?_ (div_nonneg hq.le hs.le)
    rw [circleAverage_zero_eq_integral] at hB
    exact (integral_mono (hGs.indicator hEm) hGs fun t ↦
      indicator_le_self' (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) t).trans hB
  refine (integral_mono h1 (h2.add (h3.const_mul M)) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h2 (h3.const_mul M), integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hH hM)

/-- The error term of the splitting tends to `0`. -/
private theorem tendsto_splitting_error (hΘ : IsInner Θ) {η : ℝ} (hη : η < 1) (M B : ℝ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ρ : ℝ ↦ M * (B * (AddCircle.haarAddCircle.real
      {t : UnitAddCircle | ‖Θ (ρ * AddCircle.toCircle t)‖ ≤ η}) ^ a)) (𝓝[<] 1) (𝓝 0) := by
  have h := (tendsto_measureReal_norm_le hΘ hη).rpow_const (p := a) (Or.inr ha.le)
  rw [Real.zero_rpow ha.ne'] at h
  simpa only [mul_zero] using (h.const_mul B).const_mul M

/-- The radial functions of `φ ∈ H²` converge to the boundary function in `L²`. -/
private theorem tendsto_integral_norm_sq_diskFunction_sub (φ : HardySpace) :
    Tendsto (fun ρ : ℝ ↦ ∫ t, ‖φ.diskFunction (ρ * AddCircle.toCircle t)
        - (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 0) := by
  have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    φ.tendsto_eLpNorm_diskFunction_sub).pow 2
  rw [ENNReal.toReal_zero, zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
  have hmem : MemLp (fun t : UnitAddCircle ↦ φ.diskFunction (ρ * AddCircle.toCircle t)
      - (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) 2 AddCircle.haarAddCircle :=
    ((continuous_comp_circle φ.differentiableOn_diskFunction
      (abs_lt.2 ⟨by linarith [hρ.1], hρ.2⟩)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).sub (Lp.memLp _)
  have h2 := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have h0 : 0 ≤ ∫ t, ‖φ.diskFunction (ρ * AddCircle.toCircle t)
      - (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun t ↦ sq_nonneg _
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
  rw [Function.comp_apply, h2, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_two,
    ← Real.rpow_mul h0, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

/-- The Poisson integrals of `|φ|²` at the points `z / ρ` tend to the one at `z`. -/
private theorem tendsto_integral_poissonKernel_div_mul (φ : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun ρ : ℝ ↦ ∫ t : UnitAddCircle, poissonKernel 0 (z / ρ) (AddCircle.toCircle t)
        * ‖(φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 (φ.poissonMajorant z)) := by
  set f : UnitAddCircle → ℂ := ⇑(φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
  set P : ℝ → UnitAddCircle → ℝ :=
    fun ρ t ↦ poissonKernel 0 (z / ρ) (AddCircle.toCircle t)
  obtain ⟨ρ₀, hzρ₀, hρ₀1⟩ := exists_between hz
  have hρ₀0 : 0 < ρ₀ := (norm_nonneg _).trans_lt hzρ₀
  have ha1 : ‖z‖ / ρ₀ < 1 := (div_lt_one hρ₀0).2 hzρ₀
  have hzρ : ∀ ρ ∈ Ioo ρ₀ 1, ‖z / (ρ : ℂ)‖ ≤ ‖z‖ / ρ₀ := fun ρ hρ ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ₀0.trans hρ.1).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hρ₀0 hρ.1.le
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo ρ₀ 1 := Ioo_mem_nhdsLT hρ₀1
  have hf2 : Integrable (fun t ↦ ‖f t‖ ^ 2) AddCircle.haarAddCircle :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  rw [HardySpace.poissonMajorant_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ((1 - ‖z‖ / ρ₀) ^ 2)⁻¹ * ‖f t‖ ^ 2) ?_ ?_ (hf2.const_mul _)
    (ae_of_all _ fun t ↦ Tendsto.mul_const _ ?_)
  · filter_upwards [hev] with ρ hρ
    exact (continuous_poissonKernel_toCircle
      ((hzρ ρ hρ).trans_lt ha1)).aestronglyMeasurable.mul hf2.aestronglyMeasurable
  · filter_upwards [hev] with ρ hρ
    refine ae_of_all _ fun t ↦ ?_
    have h0 : 0 ≤ P ρ t := poissonKernel_nonneg (by simpa using ((hzρ ρ hρ).trans_lt ha1).le)
    rw [Real.norm_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le_of_norm_le (hzρ ρ hρ) ha1 t) (sq_nonneg _)
  · have hc : ContinuousAt (fun ρ : ℝ ↦ poissonKernel 0 (z / ρ) (AddCircle.toCircle t)) 1 := by
      simp only [poissonKernel_def, sub_zero]
      have hdiv : ContinuousAt (fun ρ : ℝ ↦ z / (ρ : ℂ)) 1 :=
        continuousAt_const.div Complex.continuous_ofReal.continuousAt (by simp)
      refine ContinuousAt.div (continuousAt_const.sub (hdiv.norm.pow 2))
        ((continuousAt_const.sub hdiv).norm.pow 2) (pow_ne_zero 2 ?_)
      rw [Complex.ofReal_one, div_one, norm_ne_zero_iff, sub_ne_zero]
      intro h'
      rw [← h', Circle.norm_coe] at hz
      exact lt_irrefl _ hz
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa only [Complex.ofReal_one, div_one] using this

/-- Replacing `f` by `g` in a weighted `L²` norm, with a bounded weight. -/
private theorem integral_mul_norm_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {f g : α → ℂ} {M x : ℝ} (hw : AEStronglyMeasurable w μ) (hw0 : ∀ a, 0 ≤ w a)
    (hwM : ∀ a, w a ≤ M) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hx : 0 < x) :
    ∫ a, w a * ‖g a‖ ^ 2 ∂μ
      ≤ (1 + x) * (∫ a, w a * ‖f a‖ ^ 2 ∂μ) + (1 + x⁻¹) * M * ∫ a, ‖g a - f a‖ ^ 2 ∂μ := by
  have hbdd : ∀ᵐ a ∂μ, ‖w a‖ ≤ M := ae_of_all _ fun a ↦ by
    rw [Real.norm_of_nonneg (hw0 a)]
    exact hwM a
  have i0 : Integrable (fun a ↦ w a * ‖g a‖ ^ 2) μ :=
    (hg.integrable_norm_pow two_ne_zero).bdd_mul hw hbdd
  have i1 : Integrable (fun a ↦ w a * ‖f a‖ ^ 2) μ :=
    (hf.integrable_norm_pow two_ne_zero).bdd_mul hw hbdd
  have i2 : Integrable (fun a ↦ ‖g a - f a‖ ^ 2) μ := (hg.sub hf).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
    (i2.const_mul _)]
  refine integral_mono i0 ((i1.const_mul _).add (i2.const_mul _)) fun a ↦ ?_
  have hxi : 0 ≤ x⁻¹ := inv_nonneg.2 hx.le
  have htri : ‖g a‖ ≤ ‖f a‖ + ‖g a - f a‖ := by
    simpa only [add_sub_cancel] using norm_add_le (f a) (g a - f a)
  have hsq : ‖g a‖ ^ 2 ≤ (1 + x) * ‖f a‖ ^ 2 + (1 + x⁻¹) * ‖g a - f a‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    linarith [two_mul_le_add_mul_sq (a := ‖f a‖) (b := ‖g a - f a‖) hx]
  refine (mul_le_mul_of_nonneg_left hsq (hw0 a)).trans ?_
  have hle := mul_le_mul_of_nonneg_right (hwM a)
    (mul_nonneg (add_nonneg zero_le_one hxi) (sq_nonneg ‖g a - f a‖))
  linarith

/-- **Jensen's inequality** for the Poisson measure: the mean of `|u| ^ (1 / 2)` is at most the
fourth root of the mean of `|u| ^ 2`. -/
private theorem integral_poissonKernel_mul_rpow_le {w : ℂ} (hw : ‖w‖ < 1) {u : UnitAddCircle → ℂ}
    (hu : Continuous u) :
    ∫ t, poissonKernel 0 w (AddCircle.toCircle t) * ‖u t‖ ^ (1 / 2 : ℝ) ∂AddCircle.haarAddCircle
      ≤ (∫ t, poissonKernel 0 w (AddCircle.toCircle t) * ‖u t‖ ^ 2 ∂AddCircle.haarAddCircle)
        ^ (1 / 4 : ℝ) := by
  have hP : Continuous fun t : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle t) :=
    continuous_poissonKernel_toCircle hw
  have h := integral_mul_rpow_le_rpow_mul_rpow (μ := AddCircle.haarAddCircle)
    (w := fun t : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle t))
    (f := fun t ↦ ‖u t‖)
    (fun t ↦ poissonKernel_nonneg (by simpa using hw.le)) (fun _ ↦ norm_nonneg _)
    hu.norm.aemeasurable hP.integrable_of_compactSpace (q := 1 / 2) (s := 2) (by norm_num)
    (by norm_num) (by
      simp only [Real.rpow_two]
      exact (hP.mul (hu.norm.pow 2)).integrable_of_compactSpace)
  simp only [Real.rpow_two, integral_poissonKernel_toCircle hw, Real.one_rpow, mul_one] at h
  norm_num only at h ⊢
  exact h

/-- The estimate of Smirnov's theorem before the limit in the level of the splitting: for
`0 < x < 1`, `|G z| ^ (1 / 2) ≤ (1 - x) ^ (-1 / 2) ((1 + x) P[|φ|²](z)) ^ (1 / 4)`. -/
private theorem norm_rpow_le_of_eq_mul_of_mem_Ioo (hΘ : IsInner Θ) {φ : HardySpace}
    {G : ℂ → ℂ} (hG : InHardyBelowOne G)
    (h : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = Θ z * G z) {z : ℂ} (hz : ‖z‖ < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖G z‖ ^ (1 / 2 : ℝ)
      ≤ ((1 - x) ^ (1 / 2 : ℝ))⁻¹ * ((1 + x) * φ.poissonMajorant z) ^ (1 / 4 : ℝ) := by
  obtain ⟨B, hB⟩ := hG.2 (3 / 4) ⟨by norm_num, by norm_num⟩
  set f : UnitAddCircle → ℂ := ⇑(φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
  set φρ : ℝ → UnitAddCircle → ℂ := fun ρ t ↦ φ.diskFunction (ρ * AddCircle.toCircle t)
  obtain ⟨ρ₀, hzρ₀, hρ₀1⟩ := exists_between hz
  have hρ₀0 : 0 < ρ₀ := (norm_nonneg _).trans_lt hzρ₀
  set a := ‖z‖ / ρ₀
  have ha1 : a < 1 := (div_lt_one hρ₀0).2 hzρ₀
  set M := ((1 - a) ^ 2)⁻¹
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo ρ₀ 1 := Ioo_mem_nhdsLT hρ₀1
  have hzρ : ∀ ρ ∈ Ioo ρ₀ 1, ‖z / (ρ : ℂ)‖ ≤ a := by
    intro ρ hρ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ₀0.trans hρ.1).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hρ₀0 hρ.1.le
  set η := 1 - x with hη
  have hη0 : 0 < η := by rw [hη]; linarith [hx.2]
  have hη1 : η < 1 := by rw [hη]; linarith [hx.1]
  have h1 := ((tendsto_integral_poissonKernel_div_mul φ hz).const_mul (1 + x)).add
    ((tendsto_integral_norm_sq_diskFunction_sub φ).const_mul ((1 + x⁻¹) * M))
  rw [mul_zero, add_zero] at h1
  have h2 := ((h1.rpow_const (p := 1 / 4) (Or.inr (by norm_num))).const_mul
    (η ^ (1 / 2 : ℝ))⁻¹).add
    (tendsto_splitting_error hΘ hη1 M (B ^ ((1 / 2 : ℝ) / (3 / 4)))
      (a := 1 - (1 / 2 : ℝ) / (3 / 4)) (by norm_num))
  rw [add_zero] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [hev] with ρ hρ
  have hρ0 : 0 < ρ := hρ₀0.trans hρ.1
  have hw : ‖z / (ρ : ℂ)‖ < 1 := (hzρ ρ hρ).trans_lt ha1
  have hP : Continuous fun t : UnitAddCircle ↦ poissonKernel 0 (z / ρ) (AddCircle.toCircle t) :=
    continuous_poissonKernel_toCircle hw
  have hP0 : ∀ t : UnitAddCircle, 0 ≤ poissonKernel 0 (z / ρ) (AddCircle.toCircle t) :=
    fun t ↦ poissonKernel_nonneg (by simpa using hw.le)
  have hPM : ∀ t : UnitAddCircle, poissonKernel 0 (z / ρ) (AddCircle.toCircle t) ≤ M :=
    fun t ↦ poissonKernel_le_of_norm_le (hzρ ρ hρ) ha1 t
  have hφc : Continuous (φρ ρ) :=
    continuous_comp_circle φ.differentiableOn_diskFunction
      (abs_lt.2 ⟨by linarith, hρ.2⟩)
  refine (norm_rpow_le_integral_poissonKernel hG.1 (by norm_num)
    (hzρ₀.trans hρ.1) hρ.2).trans ?_
  refine (integral_mul_rpow_le_of_eq_mul hΘ hG.1 h (q := 1 / 2) (s := 3 / 4) (η := η)
    (by norm_num) (by norm_num) hη0 ⟨hρ0, hρ.2⟩ (hB ρ ⟨hρ0.le, hρ.2⟩) hP hP0
    hPM).trans (add_le_add (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.2 (Real.rpow_nonneg hη0.le _))) le_rfl)
  refine (integral_poissonKernel_mul_rpow_le hw hφc).trans (Real.rpow_le_rpow
    (integral_nonneg fun t ↦ mul_nonneg (hP0 t) (sq_nonneg _)) ?_ (by norm_num))
  exact integral_mul_norm_sq_le hP.aestronglyMeasurable hP0 hPM (Lp.memLp _)
    (hφc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hx.1

/-- The Poisson bound and the splitting: the estimate at the heart of Smirnov's theorem. -/
private theorem norm_sq_le_poissonMajorant_of_eq_mul (hΘ : IsInner Θ) {φ : HardySpace}
    {G : ℂ → ℂ} (hG : InHardyBelowOne G)
    (h : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = Θ z * G z) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖G z‖ ^ 2 ≤ φ.poissonMajorant z := by
  have hfin : ‖G z‖ ^ (1 / 2 : ℝ) ≤ φ.poissonMajorant z ^ (1 / 4 : ℝ) := by
    have h1 : ContinuousAt (fun x : ℝ ↦ ((1 - x) ^ (1 / 2 : ℝ))⁻¹
        * ((1 + x) * φ.poissonMajorant z) ^ (1 / 4 : ℝ)) 0 := by
      refine ContinuousAt.mul (ContinuousAt.inv₀ ?_ (by simp)) ?_
      · exact (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num))
      · exact ((continuousAt_const.add continuousAt_id).mul continuousAt_const).rpow_const
          (Or.inr (by norm_num))
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [sub_zero, add_zero, one_mul, Real.one_rpow, inv_one, one_mul] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact norm_rpow_le_of_eq_mul_of_mem_Ioo hΘ hG h hz hx
  have hPM0 : 0 ≤ φ.poissonMajorant z :=
    (sq_nonneg _).trans (φ.norm_sq_diskFunction_le_poissonMajorant hz)
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hfin 4
  rw [← Real.rpow_mul_natCast (norm_nonneg _), ← Real.rpow_mul_natCast hPM0] at h4
  norm_num at h4
  exact h4

/-- If `F` is in `H^q` with constant `C` and `F = Θ G` with `G` in all the spaces `H^s`, `s < 1`,
then `G` is in `H^q` with the same constant. -/
theorem circleAverage_rpow_le_of_eq_mul (hΘ : IsInner Θ) {F G : ℂ → ℂ} (hG : InHardyBelowOne G)
    (hFG : ∀ z ∈ ball (0 : ℂ) 1, F z = Θ z * G z) {q C : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ r ∈ Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖F z‖ ^ q) 0 r ≤ C) :
    ∀ r ∈ Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 r ≤ C := by
  intro r hr
  set s := (1 + q) / 2 with hs
  have hqs : q < s := by rw [hs]; linarith [hq.2]
  have hs1 : s < 1 := by rw [hs]; linarith [hq.2]
  obtain ⟨B, hB⟩ := hG.2 s ⟨hq.1.trans hqs, hs1⟩
  have ha : 0 < 1 - q / s := sub_pos.2 ((div_lt_one (hq.1.trans hqs)).2 hqs)
  have key : ∀ η ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 r ≤ (η ^ q)⁻¹ * C := by
    intro η hη
    have h := (tendsto_splitting_error hΘ hη.2 1 (B ^ (q / s)) ha).const_add ((η ^ q)⁻¹ * C)
    rw [add_zero] at h
    refine ge_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2] with ρ hρ
    have hρ0 : 0 < ρ := hr.1.trans_lt hρ.1
    refine (AnalysisToolkit.monotoneOn_circleAverage_norm_rpow hq.1 hG.1 hr
      ⟨hρ0.le, hρ.2⟩ hρ.1.le).trans ?_
    have h1 := integral_mul_rpow_le_of_eq_mul hΘ hG.1 hFG (q := q) (s := s) (η := η) (ρ := ρ)
      (M := 1) hq.1 hqs hη.1 ⟨hρ0, hρ.2⟩ (hB ρ ⟨hρ0.le, hρ.2⟩) (w := fun _ ↦ 1)
      continuous_const (fun _ ↦ zero_le_one) fun _ ↦ le_rfl
    simp only [one_mul] at h1 ⊢
    rw [← circleAverage_zero_eq_integral (fun z ↦ ‖G z‖ ^ q),
      ← circleAverage_zero_eq_integral (fun z ↦ ‖F z‖ ^ q)] at h1
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hF ρ ⟨hρ0.le, hρ.2⟩)
      (inv_nonneg.2 (Real.rpow_nonneg hη.1.le _))) le_rfl)
  have h : Tendsto (fun η : ℝ ↦ (η ^ q)⁻¹ * C) (𝓝[<] 1) (𝓝 C) := by
    have h1 : ContinuousAt (fun η : ℝ ↦ (η ^ q)⁻¹ * C) 1 :=
      ((continuousAt_id.rpow_const (Or.inr hq.1.le)).inv₀ (by simp)).mul continuousAt_const
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [Real.one_rpow, inv_one, one_mul] at h2
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with η hη
  exact key η hη

/-- **Smirnov's theorem**, in the form that is used here: if `φ ∈ H²` and `φ = Θ G` with `G` in all
the spaces `H^q`, `q < 1`, then `G ∈ H²`. -/
theorem exists_hardySpace_of_eq_mul (hΘ : IsInner Θ) {φ : HardySpace} {G : ℂ → ℂ}
    (hG : InHardyBelowOne G)
    (h : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = Θ z * G z) :
    ∃ g : HardySpace, EqOn g.diskFunction G (ball 0 1) := by
  obtain ⟨g, hg, -⟩ := HardySpace.exists_eqOn_diskFunction_of_harmonic_majorant hG.1
    φ.harmonicOnNhd_poissonMajorant fun z hz ↦
      norm_sq_le_poissonMajorant_of_eq_mul hΘ hG h (mem_ball_zero_iff.1 hz)
  exact ⟨g, hg.symm⟩

/-! ### The subspace of the dual of `C(𝕋)` -/

private theorem inHardyBelowOne_zero : InHardyBelowOne fun _ ↦ 0 := by
  refine ⟨differentiableOn_const _, fun q hq ↦ ⟨0, fun r _ ↦ ?_⟩⟩
  simp only [norm_zero, Real.zero_rpow hq.1.ne', Real.circleAverage_const, le_refl]

private theorem circleIntegrable_norm_rpow {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    {q r : ℝ} (hq : 0 ≤ q) (hr : r ∈ Ico (0 : ℝ) 1) :
    CircleIntegrable (fun z ↦ ‖G z‖ ^ q) 0 r := by
  refine ContinuousOn.circleIntegrable hr.1 ?_
  exact (hG.continuousOn.mono (sphere_subset_closedBall.trans
    (closedBall_subset_ball hr.2))).norm.rpow_const fun _ _ ↦ Or.inr hq

private theorem InHardyBelowOne.add {G H : ℂ → ℂ} (hG : InHardyBelowOne G)
    (hH : InHardyBelowOne H) : InHardyBelowOne fun z ↦ G z + H z := by
  refine ⟨hG.1.add hH.1, fun q hq ↦ ?_⟩
  obtain ⟨C, hC⟩ := hG.2 q hq
  obtain ⟨D, hD⟩ := hH.2 q hq
  refine ⟨C + D, fun r hr ↦ ?_⟩
  have iG := circleIntegrable_norm_rpow hG.1 hq.1.le hr
  have iH := circleIntegrable_norm_rpow hH.1 hq.1.le hr
  refine (Real.circleAverage_mono (circleIntegrable_norm_rpow (hG.1.add hH.1) hq.1.le hr)
    (iG.fun_add iH) fun z _ ↦ ?_).trans ?_
  · exact norm_add_rpow_le_add_norm_rpow hq.1.le hq.2.le _ _
  · rw [Real.circleAverage_fun_add iG iH]
    exact add_le_add (hC r hr) (hD r hr)

private theorem InHardyBelowOne.const_mul {G : ℂ → ℂ} (hG : InHardyBelowOne G) (c : ℂ) :
    InHardyBelowOne fun z ↦ c * G z := by
  refine ⟨hG.1.const_mul c, fun q hq ↦ ?_⟩
  obtain ⟨C, hC⟩ := hG.2 q hq
  refine ⟨‖c‖ ^ q * C, fun r hr ↦ ?_⟩
  have h : (fun z ↦ ‖c * G z‖ ^ q) = fun z ↦ ‖c‖ ^ q • ‖G z‖ ^ q := by
    funext z
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), smul_eq_mul]
  rw [h, Real.circleAverage_fun_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hC r hr) (Real.rpow_nonneg (norm_nonneg _) _)

private theorem inHardyBelowOne_diskFunction (x : HardySpace) :
    InHardyBelowOne x.diskFunction := by
  refine ⟨x.differentiableOn_diskFunction, fun q hq ↦ ⟨1 + ‖x‖ ^ 2, fun r hr ↦ ?_⟩⟩
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [abs_of_nonneg hr.1]; exact hr.2)
  have hh := x.harmonicOnNhd_poissonMajorant.mono hsub
  have hci : CircleIntegrable x.poissonMajorant 0 r := by
    refine ContinuousOn.circleIntegrable hr.1 fun z hz ↦ ?_
    rw [← abs_of_nonneg hr.1] at hz
    exact (hh z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  refine (Real.circleAverage_mono (circleIntegrable_norm_rpow x.differentiableOn_diskFunction
    hq.1.le hr) ((circleIntegrable_const (1 : ℝ) 0 r).fun_add hci) fun z hz ↦ ?_).trans_eq ?_
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hsub (sphere_subset_closedBall hz))
    have h1 : ‖x.diskFunction z‖ ^ q ≤ 1 + ‖x.diskFunction z‖ ^ 2 := by
      rcases le_total ‖x.diskFunction z‖ 1 with h | h
      · exact (Real.rpow_le_one (norm_nonneg _) h hq.1.le).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le h (hq.2.le.trans one_le_two)
    exact h1.trans (add_le_add le_rfl (x.norm_sq_diskFunction_le_poissonMajorant hz1))
  · rw [Real.circleAverage_fun_add (circleIntegrable_const _ _ _) hci,
      Real.circleAverage_const, hh.circleAverage_eq, x.poissonMajorant_zero]

/-- The functionals whose Cauchy transform is `Θ G` with `G` in all the spaces `H^q`, `q < 1`. -/
private def cauchyMultiples (Θ : ℂ → ℂ) : Submodule ℂ (StrongDual ℂ C(UnitAddCircle, ℂ)) where
  carrier := {ν | ∃ G : ℂ → ℂ, InHardyBelowOne G ∧
    ∀ z ∈ ball (0 : ℂ) 1, cauchyTransform ν z = Θ z * G z}
  zero_mem' := by
    refine ⟨_, inHardyBelowOne_zero, fun z hz ↦ ?_⟩
    rw [cauchyTransform_of_norm_lt _ (mem_ball_zero_iff.1 hz)]
    simp
  add_mem' := by
    rintro ν μ ⟨G, hG, h⟩ ⟨H, hH, h'⟩
    refine ⟨_, hG.add hH, fun z hz ↦ ?_⟩
    have hz1 := mem_ball_zero_iff.1 hz
    have e := h z hz
    have e' := h' z hz
    rw [cauchyTransform_of_norm_lt _ hz1] at e e' ⊢
    rw [add_apply, map_add, e, e', mul_add]
  smul_mem' := by
    rintro c ν ⟨G, hG, h⟩
    refine ⟨_, hG.const_mul (conj c), fun z hz ↦ ?_⟩
    have hz1 := mem_ball_zero_iff.1 hz
    have e := h z hz
    rw [cauchyTransform_of_norm_lt _ hz1] at e ⊢
    rw [smul_apply, smul_eq_mul, map_mul, e, mul_left_comm]

/-- A family of holomorphic functions with uniformly bounded means of `|G| ^ (1 / 2)` is locally
bounded. -/
private theorem isLocallyBoundedOn_of_circleAverage_le {ι : Type*} {G : ι → ℂ → ℂ}
    (hG : ∀ i, DifferentiableOn ℂ (G i) (ball 0 1)) {C : ℝ}
    (hC : ∀ i, ∀ r ∈ Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖G i z‖ ^ (1 / 2 : ℝ)) 0 r ≤ C) :
    IsLocallyBoundedOn G (ball 0 1) := by
  rw [isLocallyBoundedOn_def]
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ h ↦ h.elim⟩
  obtain ⟨y, hy, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
  obtain ⟨ρ, hyρ, hρ1⟩ := exists_between (mem_ball_zero_iff.1 (hK hy))
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hyρ
  set a := ‖y‖ / ρ
  have ha1 : a < 1 := (div_lt_one hρ0).2 hyρ
  refine ⟨(((1 - a) ^ 2)⁻¹ * C) ^ 2, fun i z hz ↦ ?_⟩
  have hzy : ‖z‖ ≤ ‖y‖ := hmax hz
  have h1 := norm_rpow_le_of_circleAverage_le (hG i) (by norm_num) (hC i) (hzy.trans_lt hyρ) hρ1
    (div_le_div_of_nonneg_right hzy hρ0.le) ha1
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h1 2
  rwa [← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_ofNat,
    one_div_mul_cancel two_ne_zero, Real.rpow_one] at h2

/-- `cauchyMultiples Θ` is weak-star sequentially closed on the unit ball. -/
private theorem mem_cauchyMultiples_of_tendsto (hΘ : IsInner Θ)
    (ν : ℕ → StrongDual ℂ C(UnitAddCircle, ℂ)) (L : StrongDual ℂ C(UnitAddCircle, ℂ))
    (hν : ∀ n, ν n ∈ cauchyMultiples Θ) (hν1 : ∀ n, ‖ν n‖ ≤ 1)
    (hlim : ∀ x, Tendsto (fun n ↦ ν n x) atTop (𝓝 (L x))) : L ∈ cauchyMultiples Θ := by
  choose G hG hGe using hν
  have hbound : ∀ q ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ r ∈ Ico (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖G n z‖ ^ q) 0 r ≤ C := by
    intro q hq
    obtain ⟨C, hC0, hC⟩ := circleAverage_norm_cauchyTransform_rpow_le hq
    refine ⟨C, hC0, fun n ↦ circleAverage_rpow_le_of_eq_mul hΘ (hG n) (hGe n) hq fun r hr ↦ ?_⟩
    refine (hC (ν n) r hr).trans (mul_le_of_le_one_right hC0 ?_)
    exact Real.rpow_le_one (norm_nonneg (ν n)) (hν1 n) hq.1.le
  have hloc : IsLocallyBoundedOn G (ball 0 1) := by
    obtain ⟨C, -, hC⟩ := hbound (1 / 2) ⟨by norm_num, by norm_num⟩
    exact isLocallyBoundedOn_of_circleAverage_le (fun n ↦ (hG n).1) hC
  obtain ⟨σ, g, hσ, hgd, hg⟩ := montel isOpen_ball (fun n ↦ (hG n).1) hloc
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ G (σ n) z) atTop (𝓝 (g z)) :=
    fun z hz ↦ hg.tendsto_at hz
  refine ⟨g, ⟨hgd, fun q hq ↦ ?_⟩, fun z hz ↦ ?_⟩
  · obtain ⟨C, -, hC⟩ := hbound q hq
    refine ⟨C, fun r hr ↦ ?_⟩
    have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 :=
      sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)
    obtain ⟨D, hD⟩ := isLocallyBoundedOn_def.1 hloc _ hsub (isCompact_sphere _ _)
    have hmem : ∀ t : UnitAddCircle, (r : ℂ) * AddCircle.toCircle t ∈ sphere (0 : ℂ) r :=
      fun t ↦ mem_sphere_zero_iff_norm.2 (norm_ofReal_mul_toCircle hr.1 t)
    have h : Tendsto (fun n ↦ Real.circleAverage (fun z ↦ ‖G (σ n) z‖ ^ q) 0 r) atTop
        (𝓝 (Real.circleAverage (fun z ↦ ‖g z‖ ^ q) 0 r)) := by
      simp only [circleAverage_zero_eq_integral]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ D ^ q) (fun n ↦ ?_)
        (integrable_const _) (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
      · exact (continuous_rpow_comp_circle (hG (σ n)).1 hr.1 hr.2 hq.1.le).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hD (σ n) _ (hmem t)) hq.1.le
      · exact (hpt _ (hsub (hmem t))).norm.rpow_const (Or.inr hq.1.le)
    exact le_of_tendsto' h fun n ↦ hC (σ n) r hr
  · have hz1 := mem_ball_zero_iff.1 hz
    have h1 : Tendsto (fun n ↦ cauchyTransform (ν (σ n)) z) atTop
        (𝓝 (cauchyTransform L z)) := by
      simp only [cauchyTransform_of_norm_lt _ hz1]
      exact (Complex.continuous_conj.tendsto _).comp ((hlim _).comp hσ.tendsto_atTop)
    have h2 : Tendsto (fun n ↦ cauchyTransform (ν (σ n)) z) atTop (𝓝 (Θ z * g z)) :=
      ((hpt z hz).const_mul (Θ z)).congr fun n ↦ (hGe (σ n) z hz).symm
    exact tendsto_nhds_unique h1 h2

/-- The functional `g ↦ ∫ conj ψ g` on the continuous functions. -/
private def pairingCircle (ψ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    StrongDual ℂ C(UnitAddCircle, ℂ) :=
  (innerSL ℂ ψ).comp (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ)

private theorem pairingCircle_apply (ψ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    (g : C(UnitAddCircle, ℂ)) :
    pairingCircle ψ g = ⟪ψ, ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g⟫_ℂ :=
  rfl

/-- The Cauchy transform of the pairing with `ψ ∈ H²` is the function `ψ`. -/
private theorem cauchyTransform_pairingCircle (x : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    cauchyTransform (pairingCircle x) z = x.diskFunction z := by
  rw [cauchyTransform_of_norm_lt _ hz, pairingCircle_apply, inner_conj_symm, L2.inner_def,
    x.diskFunction_eq_integral hz]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    (szegoCircle z hz)] with t ht
  rw [RCLike.inner_apply, ht, szegoCircle_apply, mul_comm, map_inv₀, map_sub, map_one,
    map_mul, Complex.conj_conj]

private theorem inner_fourierLp_toLp (g : C(UnitAddCircle, ℂ)) (n : ℤ) :
    ⟪AddCircle.fourierLp (T := 1) 2 n,
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g⟫_ℂ = AddCircle.fourierCoeff g n := by
  rw [← AddCircle.fourierCoeff_toLp g n, ← AddCircle.fourierBasis_repr,
    HilbertBasis.repr_apply_apply, AddCircle.coe_fourierBasis]

private theorem pairingCircle_fourierLp_mem (Θ : ℂ → ℂ) {n : ℤ} (hn : n < 0) :
    pairingCircle (AddCircle.fourierLp (T := 1) 2 n) ∈ cauchyMultiples Θ := by
  refine ⟨_, inHardyBelowOne_zero, fun z hz ↦ ?_⟩
  have hz1 := mem_ball_zero_iff.1 hz
  have h := (hasSum_szegoCircle z hz1).mapL (pairingCircle (AddCircle.fourierLp (T := 1) 2 n))
  have h0 : ∀ m : ℕ, pairingCircle (AddCircle.fourierLp (T := 1) 2 n)
      (conj z ^ m • AddCircle.fourier m) = 0 := by
    intro m
    have hnm : n ≠ (m : ℤ) := by omega
    have ho := orthonormal_iff_ite.1 (AddCircle.fourierBasis (T := 1)).orthonormal n (m : ℤ)
    rw [ite_eq_right hnm, AddCircle.coe_fourierBasis] at ho
    rw [map_smul, pairingCircle_apply]
    exact smul_eq_zero_of_right _ ho
  simp only [h0] at h
  rw [cauchyTransform_of_norm_lt _ hz1, h.unique hasSum_zero, map_zero, mul_zero]

/-- A set closed under the vector space operations, and with no nonzero vector orthogonal to it,
is dense. -/
private theorem dense_of_forall_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (s : Set E) (h0 : 0 ∈ s)
    (hadd : ∀ f g, f ∈ s → g ∈ s → f + g ∈ s) (hsmul : ∀ (c : ℂ) f, f ∈ s → c • f ∈ s)
    (h : ∀ φ : E, (∀ f ∈ s, ⟪f, φ⟫_ℂ = 0) → φ = 0) : Dense s := by
  let S : Submodule ℂ E :=
    { carrier := s
      zero_mem' := h0
      add_mem' := fun hf hg ↦ hadd _ _ hf hg
      smul_mem' := hsmul }
  change Dense (S : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  exact h

/-- **Aleksandrov's theorem.** The functions of `K_Θ` with a continuous extension to the closed disc
are dense in `K_Θ`. -/
theorem dense_continuous_modelSpace (hΘ : IsInner Θ) :
    Dense {f : modelSpace Θ | ∃ F : ℂ → ℂ, IsContinuousExtension (f : HardySpace) F} := by
  have : CompleteSpace (modelSpace Θ) := by
    unfold modelSpace
    infer_instance
  refine dense_of_forall_inner_eq_zero (E := modelSpace Θ) _
    ⟨fun _ ↦ 0, continuousOn_const, fun z _ ↦ by simp⟩ ?_ ?_ ?_
  · rintro f g ⟨F, hF, hfF⟩ ⟨G, hG, hgG⟩
    refine ⟨fun z ↦ F z + G z, hF.add hG, fun z hz ↦ ?_⟩
    rw [Submodule.coe_add, HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.1 hz),
      hfF hz, hgG hz]
  · rintro c f ⟨F, hF, hfF⟩
    refine ⟨fun z ↦ c * F z, continuousOn_const.mul hF, fun z hz ↦ ?_⟩
    rw [Submodule.coe_smul, HardySpace.diskFunction_smul, hfF hz]
  intro φ hφ
  set ψ : HardySpace := (φ : HardySpace)
  have hmemV : pairingCircle ψ ∈ cauchyMultiples Θ := by
    refine mem_of_forall_seq_closed _ (mem_cauchyMultiples_of_tendsto hΘ) _ fun g hg ↦ ?_
    have hcoeff : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff g n = 0 := fun n hn ↦ by
      rw [← inner_fourierLp_toLp]
      exact hg _ (pairingCircle_fourierLp_mem Θ hn)
    obtain ⟨x, hx, hxF⟩ := exists_hardySpace_continuousExtension g hcoeff
    have hxK : x ∈ modelSpace Θ := by
      rw [mem_modelSpace_iff hΘ]
      intro h
      have hV : pairingCircle (innerMul hΘ h : HardySpace) ∈ cauchyMultiples Θ := by
        refine ⟨_, inHardyBelowOne_diskFunction h, fun z hz ↦ ?_⟩
        rw [cauchyTransform_pairingCircle _ (mem_ball_zero_iff.1 hz)]
        exact diskFunction_innerMul hΘ h hz
      have h0 := hg _ hV
      rw [pairingCircle_apply, ← hx] at h0
      exact h0
    have h0 : ⟪(⟨x, hxK⟩ : modelSpace Θ), φ⟫_ℂ = 0 := hφ _ hxF
    rw [pairingCircle_apply, ← hx]
    exact inner_eq_zero_symm.1 h0
  obtain ⟨G, hG, hGe⟩ := hmemV
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ψ.diskFunction z = Θ z * G z := fun z hz ↦ by
    rw [← cauchyTransform_pairingCircle ψ (mem_ball_zero_iff.1 hz)]
    exact hGe z hz
  obtain ⟨g, hg⟩ := exists_hardySpace_of_eq_mul hΘ hG heq
  have hmem : ψ ∈ innerMultiples Θ :=
    Submodule.subset_span ⟨g, fun z hz ↦ (heq z hz).trans (congrArg (Θ z * ·) (hg hz).symm)⟩
  have h0 : ⟪ψ, ψ⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hmem φ.property
  exact Subtype.ext (inner_self_eq_zero.1 h0)

end ReverseCarleson

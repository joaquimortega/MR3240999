/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Fourier.Hardy.HarmonicMajorant
public import TauCeti.MeasureTheory.Integral.ContinuousMap
public import TauCeti.Analysis.Fourier.Monomial
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Kolmogorov's theorem for Cauchy transforms

The Cauchy transform of a functional on the continuous functions of the circle is in `H^q` for
every `q < 1`.

## Main results

* `cauchyTransform`, `differentiableOn_cauchyTransform`: the Cauchy transform
  `z ↦ conj (ν (k_z))` of a functional `ν`, holomorphic in the disc.
* `circleAverage_norm_cauchyTransform_rpow_le`: **Kolmogorov's theorem**, the means of
  `‖C ν‖ ^ q`, `0 < q < 1`, are bounded by `C_q ‖ν‖ ^ q`.

The proof smooths `ν` by Poisson kernels to a continuous density, splits the density into four
nonnegative ones, and uses that the Cauchy integral `g` of a nonnegative density has positive real
part, so that `‖g‖ ^ q ≤ Re (g ^ q) / cos (q π / 2)`.

The paper (A. Hartmann, X. Massaneda, A. Nicolau and J. Ortega-Cerdà, *Reverse Carleson measures
in Hardy spaces*, MR3240999) quotes Aleksandrov's density theorem; this file is one step of its
proof.

## Implementation notes

SIMPLIFICATION: no limit `R → 1` is needed. For a fixed radius `r` one takes `R = (r + 1) / 2`,
and the mean of `|C ν| ^ q` on `|z| = r` is the mean of `|g| ^ q` on `|z'| = r / R`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

/-- The mean on the circle of radius `r`, as an integral against the Haar measure. -/
theorem circleAverage_zero_eq_integral (f : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage f 0 r
      = ∫ t : UnitAddCircle, f (r * AddCircle.toCircle t) ∂AddCircle.haarAddCircle := by
  rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) f 0 r]
  simp only [add_zero]

/-- The Szegő kernel as a continuous function on the circle. -/
def szegoCircle (w : ℂ) (hw : ‖w‖ < 1) : C(UnitAddCircle, ℂ) where
  toFun t := (1 - conj w * AddCircle.toCircle t)⁻¹
  continuous_toFun := by
    refine (continuous_const.sub (continuous_const.mul
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle))).inv₀ fun t h ↦ ?_
    have h0 : (1 : ℂ) = conj w * AddCircle.toCircle t := sub_eq_zero.1 h
    have h1 := congrArg norm h0
    rw [norm_one, norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one] at h1
    exact hw.ne h1.symm

/-- The values of `szegoCircle`. -/
theorem szegoCircle_apply (w : ℂ) (hw : ‖w‖ < 1) (t : UnitAddCircle) :
    szegoCircle w hw t = (1 - conj w * AddCircle.toCircle t)⁻¹ :=
  (rfl)

/-- The Szegő kernel is the sum of the geometric series of the Fourier monomials. -/
theorem hasSum_szegoCircle (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ conj w ^ n • (AddCircle.fourier n : C(UnitAddCircle, ℂ)))
      (szegoCircle w hw) := by
  have hs : Summable fun n : ℕ ↦ conj w ^ n • (AddCircle.fourier n : C(UnitAddCircle, ℂ)) := by
    refine Summable.of_norm ?_
    simp only [norm_smul, norm_pow, RCLike.norm_conj, AddCircle.fourier_norm, mul_one]
    exact summable_geometric_of_lt_one (norm_nonneg w) hw
  have h : ∑' n : ℕ, conj w ^ n • (AddCircle.fourier n : C(UnitAddCircle, ℂ))
      = szegoCircle w hw := by
    ext t
    have h1 := hs.hasSum.mapL (ContinuousMap.evalCLM ℂ t)
    have h2 := hasSum_geometric_of_norm_lt_one
      (ξ := conj w * (AddCircle.toCircle t : ℂ)) (by simpa using hw)
    rw [szegoCircle_apply]
    refine h1.unique (h2.congr_fun fun n ↦ ?_)
    simp only [ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, mul_pow]
  exact h ▸ hs.hasSum

/-- The Cauchy transform `z ↦ conj (ν (k_z))` of a functional `ν` on the continuous functions of
the circle. If `ν` is the inner product with `φ ∈ H²`, it is the function `φ`. -/
def cauchyTransform (ν : StrongDual ℂ C(UnitAddCircle, ℂ)) (z : ℂ) : ℂ :=
  if hz : ‖z‖ < 1 then conj (ν (szegoCircle z hz)) else 0

/-- The value of the Cauchy transform in the disc. -/
theorem cauchyTransform_of_norm_lt (ν : StrongDual ℂ C(UnitAddCircle, ℂ)) {z : ℂ}
    (hz : ‖z‖ < 1) : cauchyTransform ν z = conj (ν (szegoCircle z hz)) :=
  dite_eq_left hz

/-- The power series of the Cauchy transform. -/
private theorem hasSum_cauchyTransform (ν : StrongDual ℂ C(UnitAddCircle, ℂ)) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n * conj (ν (AddCircle.fourier n))) (cauchyTransform ν z) := by
  rw [cauchyTransform_of_norm_lt ν hz]
  have h := (hasSum_szegoCircle z hz).mapL ν
  refine (Complex.hasSum_conj'.2 h).congr_fun fun n ↦ ?_
  simp

/-- A power series with bounded coefficients is holomorphic in the unit disc. -/
private theorem differentiableOn_of_hasSum_pow {a : ℕ → ℂ} {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M)
    {f : ℂ → ℂ} (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ ↦ z ^ n * a n) (f z)) :
    DifferentiableOn ℂ f (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set ρ := (‖z‖ + 1) / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hzρ : z ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, hρ]; linarith
  have h : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, w ^ n * a n) (ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n ↦ ρ ^ n * M)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_right M)
      (fun n ↦ by fun_prop) isOpen_ball fun n w hw ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _) (ha n)
      (norm_nonneg _) (pow_nonneg hρ0 _)
  refine ((h.congr fun w hw ↦ ?_).differentiableAt
    (isOpen_ball.mem_nhds hzρ)).differentiableWithinAt
  exact (hf w ((mem_ball_zero_iff.1 hw).trans hρ1)).tsum_eq.symm

/-- The Cauchy transform is holomorphic in the disc. -/
theorem differentiableOn_cauchyTransform (ν : StrongDual ℂ C(UnitAddCircle, ℂ)) :
    DifferentiableOn ℂ (cauchyTransform ν) (ball 0 1) := by
  refine differentiableOn_of_hasSum_pow (a := fun n : ℕ ↦ conj (ν (AddCircle.fourier n))) (M := ‖ν‖)
    (fun n ↦ ?_) fun z hz ↦ hasSum_cauchyTransform ν hz
  rw [RCLike.norm_conj]
  simpa only [AddCircle.fourier_norm, mul_one]
    using ν.le_opNorm (AddCircle.fourier n : C(UnitAddCircle, ℂ))

/-- The Cauchy integral of a density on the circle. -/
private def cauchyIntegral (v : UnitAddCircle → ℂ) (z : ℂ) : ℂ :=
  ∫ t, (1 - z * AddCircle.fourier (-1) t)⁻¹ * v t ∂AddCircle.haarAddCircle

private theorem hasSum_cauchyIntegral {v : UnitAddCircle → ℂ}
    (hv : Integrable v AddCircle.haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n * AddCircle.fourierCoeff v n) (cauchyIntegral v z) := by
  refine (hasSum_integral_inv_one_sub_mul_fourier hv hz (-1)).congr_fun fun n ↦ ?_
  rw [mul_neg_one, neg_neg]

private theorem differentiableOn_cauchyIntegral {v : UnitAddCircle → ℂ}
    (hv : Integrable v AddCircle.haarAddCircle) :
    DifferentiableOn ℂ (cauchyIntegral v) (ball 0 1) := by
  refine differentiableOn_of_hasSum_pow (a := fun n : ℕ ↦ AddCircle.fourierCoeff v n)
    (M := ∫ t, ‖v t‖ ∂AddCircle.haarAddCircle) (fun n ↦ ?_) fun z hz ↦
    hasSum_cauchyIntegral hv hz
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  simp only [AddCircle.fourier_apply, norm_smul, Circle.norm_coe, one_mul]

/-- The `q`-th power of the norm is subadditive for `0 ≤ q ≤ 1`. -/
theorem norm_add_rpow_le_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (a b : E) : ‖a + b‖ ^ q ≤ ‖a‖ ^ q + ‖b‖ ^ q :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq0 hq1)

private theorem cos_mul_pi_div_two_pos {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < Real.cos (q * π / 2) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hq.1, Real.pi_pos], by nlinarith [hq.2, Real.pi_pos]⟩

private theorem one_half_le_re_inv_one_sub {ω : ℂ} (hω : ‖ω‖ < 1) : 1 / 2 ≤ ((1 - ω)⁻¹).re := by
  have hne : 1 - ω ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hω
  have hω2 : Complex.normSq ω < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hω two_ne_zero
  rw [Complex.inv_re, le_div_iff₀ (Complex.normSq_pos.2 hne)]
  rw [Complex.normSq_apply] at hω2 ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linarith

/-- The Cauchy integral of a nonnegative density of positive mass has positive real part. -/
private theorem re_cauchyIntegral_ofReal_pos {v : UnitAddCircle → ℝ}
    (hv : Integrable v AddCircle.haarAddCircle) (hv0 : ∀ t, 0 ≤ v t)
    (hpos : 0 < ∫ t, v t ∂AddCircle.haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (cauchyIntegral (fun t ↦ (v t : ℂ)) z).re := by
  have hcont : Continuous fun t : UnitAddCircle ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ :=
    continuous_inv_one_sub_mul_fourier (T := 1) hz (-1)
  have hint : Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v t : ℂ))
      AddCircle.haarAddCircle := hv.ofReal.continuous_mul_of_compactSpace hcont
  have hle : ∀ t, v t / 2 ≤ ((1 - z * AddCircle.fourier (-1) t)⁻¹ * (v t : ℂ)).re := by
    intro t
    have hω : ‖z * AddCircle.fourier (-1) t‖ < 1 := by
      rwa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    rw [Complex.re_mul_ofReal]
    have := mul_le_mul_of_nonneg_right (one_half_le_re_inv_one_sub hω) (hv0 t)
    linarith
  have h := integral_mono (hv.div_const 2) hint.re hle
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at h hre
  rw [integral_div, hre] at h
  exact (half_pos hpos).trans_le h

/-- For `g` holomorphic in the disc with positive real part, the means of `|g| ^ q`, `0 < q < 1`,
are bounded by `Re (g 0 ^ q) / cos (q π / 2)`. -/
private theorem circleAverage_norm_rpow_le_of_re_pos {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 < (g z).re) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖g z‖ ^ q) 0 ρ
      ≤ (g 0 ^ (q : ℂ)).re / Real.cos (q * π / 2) := by
  have hcos := cos_mul_pi_div_two_pos hq
  have hsub : closedBall (0 : ℂ) |ρ| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rwa [abs_of_nonneg hρ0])
  have hpow : DifferentiableOn ℂ (fun z ↦ g z ^ (q : ℂ)) (ball 0 1) :=
    hg.cpow_const fun z hz ↦ Or.inl (hre z hz)
  have hpowc : ContinuousOn (fun z ↦ g z ^ (q : ℂ)) (sphere 0 |ρ|) :=
    hpow.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have hle : ∀ z ∈ sphere (0 : ℂ) |ρ|,
      ‖g z‖ ^ q ≤ (Real.cos (q * π / 2))⁻¹ • (g z ^ (q : ℂ)).re := by
    intro z hz
    have hz1 := hsub (sphere_subset_closedBall hz)
    have harg : |Complex.arg (g z)| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (hre z hz1).le
    have hc : Real.cos (q * π / 2) ≤ Real.cos (Complex.arg (g z) * q) := by
      rw [← Real.cos_abs (Complex.arg (g z) * q), abs_mul, abs_of_pos hq.1]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) hq.1.le) ?_ ?_
      · nlinarith [hq.2, Real.pi_pos]
      · nlinarith [mul_le_mul_of_nonneg_right harg hq.1.le]
    rw [smul_eq_mul, Complex.cpow_ofReal_re, ← div_eq_inv_mul, le_div_iff₀ hcos]
    exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (norm_nonneg _) _)
  have hre_avg : Real.circleAverage (fun z ↦ (g z ^ (q : ℂ)).re) 0 ρ = (g 0 ^ (q : ℂ)).re := by
    have h := Complex.reCLM.circleAverage_comp_comm (f := fun z ↦ g z ^ (q : ℂ)) (c := 0)
      (R := ρ) hpowc.circleIntegrable'
    simp only [Function.comp_def, Complex.reCLM_apply] at h
    rw [h, ((hpow.mono hsub).diffContOnCl_ball subset_rfl).circleAverage]
  have hnc : ContinuousOn (fun z ↦ ‖g z‖ ^ q) (sphere 0 |ρ|) :=
    (hg.continuousOn.mono (sphere_subset_closedBall.trans hsub)).norm.rpow_const
      fun _ _ ↦ Or.inr hq.1.le
  have hrc : ContinuousOn (fun z ↦ (Real.cos (q * π / 2))⁻¹ • (g z ^ (q : ℂ)).re)
      (sphere 0 |ρ|) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hpowc)
  refine (Real.circleAverage_mono hnc.circleIntegrable' hrc.circleIntegrable' hle).trans_eq ?_
  rw [Real.circleAverage_fun_smul, hre_avg, smul_eq_mul, inv_mul_eq_div]

/-- The mean of `|g| ^ q` for the Cauchy integral `g` of a nonnegative density. -/
private theorem circleAverage_cauchyIntegral_ofReal_le {v : UnitAddCircle → ℝ}
    (hv : Continuous v) (hv0 : ∀ t, 0 ≤ v t) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖cauchyIntegral (fun t ↦ (v t : ℂ)) z‖ ^ q) 0 ρ
      ≤ (∫ t, v t ∂AddCircle.haarAddCircle) ^ q / Real.cos (q * π / 2) := by
  set g := cauchyIntegral (fun t ↦ (v t : ℂ)) with hg
  set I := ∫ t, v t ∂AddCircle.haarAddCircle with hI
  have hI0 : 0 ≤ I := integral_nonneg hv0
  have hvi : Integrable v AddCircle.haarAddCircle := hv.integrable_of_compactSpace
  rcases hI0.eq_or_lt with h0 | hpos
  · have hg0 : ∀ z, g z = 0 := fun z ↦ by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg hv0 hvi).1 h0.symm] with t ht
      simp [ht]
    simp [hg0, Real.zero_rpow hq.1.ne', Real.circleAverage_const, ← h0]
  refine (circleAverage_norm_rpow_le_of_re_pos (differentiableOn_cauchyIntegral hvi.ofReal)
    (fun z hz ↦ re_cauchyIntegral_ofReal_pos hvi hv0 hpos (mem_ball_zero_iff.1 hz))
    hq hρ0 hρ1).trans_eq ?_
  have hg0 : g 0 = (I : ℂ) := by
    simp only [hg, cauchyIntegral, zero_mul, sub_zero, inv_one, one_mul, hI]
    exact integral_ofReal
  change (g 0 ^ (q : ℂ)).re / _ = _
  rw [hg0, ← Complex.ofReal_cpow hI0, Complex.ofReal_re]

/-- The Cauchy integral of a density written with four real densities. -/
private theorem cauchyIntegral_eq_sub_add {v₁ v₂ v₃ v₄ : UnitAddCircle → ℝ} (h₁ : Continuous v₁)
    (h₂ : Continuous v₂) (h₃ : Continuous v₃) (h₄ : Continuous v₄) {u : UnitAddCircle → ℂ}
    (hu : ∀ t, u t = v₁ t - v₂ t + Complex.I * (v₃ t - v₄ t)) {z : ℂ} (hz : ‖z‖ < 1) :
    cauchyIntegral u z
      = cauchyIntegral (fun t ↦ (v₁ t : ℂ)) z - cauchyIntegral (fun t ↦ (v₂ t : ℂ)) z
        + Complex.I * (cauchyIntegral (fun t ↦ (v₃ t : ℂ)) z
          - cauchyIntegral (fun t ↦ (v₄ t : ℂ)) z) := by
  have hcont : Continuous fun t : UnitAddCircle ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ :=
    continuous_inv_one_sub_mul_fourier (T := 1) hz (-1)
  have h : ∀ {v : UnitAddCircle → ℝ}, Continuous v →
      Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v t : ℂ))
        AddCircle.haarAddCircle := fun hv ↦
    (hcont.mul (Complex.continuous_ofReal.comp hv)).integrable_of_compactSpace
  have h12 : Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₁ t : ℂ)
      - (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₂ t : ℂ)) AddCircle.haarAddCircle :=
    (h h₁).sub (h h₂)
  have h34 : Integrable (fun t ↦ Complex.I * ((1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₃ t : ℂ)
      - (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₄ t : ℂ))) AddCircle.haarAddCircle :=
    ((h h₃).sub (h h₄)).const_mul _
  simp only [cauchyIntegral]
  rw [← integral_sub (h h₁) (h h₂), ← integral_sub (h h₃) (h h₄), ← integral_const_mul,
    ← integral_add h12 h34]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [hu]
  ring

/-- The mean of `|g| ^ q` for the Cauchy integral `g` of a continuous density. -/
private theorem circleAverage_cauchyIntegral_le {u : UnitAddCircle → ℂ} (hu : Continuous u)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖cauchyIntegral u z‖ ^ q) 0 ρ
      ≤ 4 / Real.cos (q * π / 2) * (∫ t, ‖u t‖ ∂AddCircle.haarAddCircle) ^ q := by
  have hcos := cos_mul_pi_div_two_pos hq
  set v₁ : UnitAddCircle → ℝ := fun t ↦ max (u t).re 0
  set v₂ : UnitAddCircle → ℝ := fun t ↦ max (-(u t).re) 0
  set v₃ : UnitAddCircle → ℝ := fun t ↦ max (u t).im 0
  set v₄ : UnitAddCircle → ℝ := fun t ↦ max (-(u t).im) 0
  have c₁ : Continuous v₁ := (Complex.continuous_re.comp hu).max continuous_const
  have c₂ : Continuous v₂ := (Complex.continuous_re.comp hu).neg.max continuous_const
  have c₃ : Continuous v₃ := (Complex.continuous_im.comp hu).max continuous_const
  have c₄ : Continuous v₄ := (Complex.continuous_im.comp hu).neg.max continuous_const
  set g : (UnitAddCircle → ℝ) → ℂ → ℂ := fun v ↦ cauchyIntegral fun t ↦ (v t : ℂ)
  have hsub : closedBall (0 : ℂ) |ρ| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rwa [abs_of_nonneg hρ0])
  have hci : ∀ {w : UnitAddCircle → ℂ}, Continuous w →
      CircleIntegrable (fun z ↦ ‖cauchyIntegral w z‖ ^ q) 0 ρ := fun hw ↦
    (((differentiableOn_cauchyIntegral hw.integrable_of_compactSpace).continuousOn.mono
      (sphere_subset_closedBall.trans hsub)).norm.rpow_const
        fun _ _ ↦ Or.inr hq.1.le).circleIntegrable'
  have hbound : ∀ {v : UnitAddCircle → ℝ}, Continuous v → (∀ t, 0 ≤ v t) → (∀ t, v t ≤ ‖u t‖) →
      Real.circleAverage (fun z ↦ ‖g v z‖ ^ q) 0 ρ
        ≤ (∫ t, ‖u t‖ ∂AddCircle.haarAddCircle) ^ q / Real.cos (q * π / 2) := by
    intro v hv hv0 hvu
    refine (circleAverage_cauchyIntegral_ofReal_le hv hv0 hq hρ0 hρ1).trans ?_
    gcongr
    · exact integral_nonneg hv0
    · exact hq.1.le
    · exact hv.integrable_of_compactSpace
    · exact hu.integrable_of_compactSpace.norm
    · exact hvu
  have hdec : ∀ z ∈ sphere (0 : ℂ) |ρ|, ‖cauchyIntegral u z‖ ^ q
      ≤ ‖g v₁ z‖ ^ q + ‖g v₂ z‖ ^ q + ‖g v₃ z‖ ^ q + ‖g v₄ z‖ ^ q := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hsub (sphere_subset_closedBall hz))
    have hut : ∀ t, u t = (v₁ t : ℂ) - v₂ t + Complex.I * (v₃ t - v₄ t) := fun t ↦ by
      simp only [v₁, v₂, v₃, v₄, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
      rw [mul_comm, Complex.re_add_im]
    have hadd := norm_add_rpow_le_add_norm_rpow (E := ℂ) hq.1.le hq.2.le
    have hsubq : ∀ x y : ℂ, ‖x - y‖ ^ q ≤ ‖x‖ ^ q + ‖y‖ ^ q := fun x y ↦ by
      simpa only [sub_eq_add_neg, norm_neg] using hadd x (-y)
    have key : cauchyIntegral u z = g v₁ z - g v₂ z + Complex.I * (g v₃ z - g v₄ z) :=
      cauchyIntegral_eq_sub_add c₁ c₂ c₃ c₄ hut hz1
    have h := hadd (g v₁ z - g v₂ z) (Complex.I * (g v₃ z - g v₄ z))
    rw [norm_mul Complex.I, Complex.norm_I, one_mul, ← key] at h
    linarith [hsubq (g v₁ z) (g v₂ z), hsubq (g v₃ z) (g v₄ z)]
  have i₁ := hci (Complex.continuous_ofReal.comp c₁)
  have i₂ := hci (Complex.continuous_ofReal.comp c₂)
  have i₃ := hci (Complex.continuous_ofReal.comp c₃)
  have i₄ := hci (Complex.continuous_ofReal.comp c₄)
  have i₁₂ := i₁.fun_add i₂
  have i₁₃ := i₁₂.fun_add i₃
  refine (Real.circleAverage_mono (hci hu) (i₁₃.fun_add i₄) hdec).trans ?_
  simp only [Function.comp_def] at i₁₃ i₁₂ i₁ i₂ i₃ i₄ ⊢
  rw [Real.circleAverage_fun_add i₁₃ i₄, Real.circleAverage_fun_add i₁₂ i₃,
    Real.circleAverage_fun_add i₁ i₂]
  have b₁ := hbound c₁ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have b₂ := hbound c₂ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have b₃ := hbound c₃ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  have b₄ := hbound c₄ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  refine (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄).trans_eq ?_
  ring

/-- The Poisson integral of a Fourier monomial is the monomial of the disc. -/
private theorem integral_poissonKernel_mul_fourier (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ t, (poissonKernel 0 w (AddCircle.toCircle t) : ℂ) * AddCircle.fourier n t
      ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = w ^ n := by
  rw [← HardySpace.diskFunction_hardyBasis n w,
    (hardyBasis n).diskFunction_eq_integral_poissonKernel hw]
  refine integral_congr_ae ?_
  have h : ((hardyBasis n : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      =ᵐ[AddCircle.haarAddCircle] AddCircle.fourier n := by
    rw [coe_hardyBasis, AddCircle.coe_fourierBasis]
    exact AddCircle.coeFn_fourierLp 2 _
  filter_upwards [h] with t ht
  rw [ht]

private theorem poissonKernel_mul_toCircle_comm (R : ℝ) (s t : UnitAddCircle) :
    poissonKernel 0 (R * AddCircle.toCircle s) (AddCircle.toCircle t)
      = poissonKernel 0 (R * AddCircle.toCircle t) (AddCircle.toCircle s) := by
  have h : ‖(AddCircle.toCircle t : ℂ) - R * AddCircle.toCircle s‖
      = ‖(AddCircle.toCircle s : ℂ) - R * AddCircle.toCircle t‖ := by
    have hs : (AddCircle.toCircle s : ℂ) * conj (AddCircle.toCircle s : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    have ht : (AddCircle.toCircle t : ℂ) * conj (AddCircle.toCircle t : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective ?_)
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    linear_combination (1 - (R : ℂ) ^ 2) * ht - (1 - (R : ℂ) ^ 2) * hs
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one, h]

private theorem norm_ofReal_mul_toCircle_lt_one {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (s : UnitAddCircle) : ‖(R : ℂ) * AddCircle.toCircle s‖ < 1 := by
  rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0]

/-- The Poisson kernels of the points of the circle of radius `R < 1`, as a continuous family of
continuous functions. -/
private def poissonFamily (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) :
    C(UnitAddCircle, C(UnitAddCircle, ℂ)) :=
  ContinuousMap.curry ⟨fun p : UnitAddCircle × UnitAddCircle ↦
      (poissonKernel 0 (R * AddCircle.toCircle p.1) (AddCircle.toCircle p.2) : ℂ), by
    refine Complex.continuous_ofReal.comp ?_
    have : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        (AddCircle.toCircle p.1 : ℂ) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp continuous_fst)
    have : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        (AddCircle.toCircle p.2 : ℂ) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    simp only [poissonKernel_def, sub_zero]
    refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ pow_ne_zero 2 ?_
    refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
    have := norm_ofReal_mul_toCircle_lt_one hR0 hR1 p.1
    rw [← h, Circle.norm_coe] at this
    exact lt_irrefl _ this⟩

private theorem poissonFamily_apply {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (s t : UnitAddCircle) :
    poissonFamily R hR0 hR1 s t
      = (poissonKernel 0 (R * AddCircle.toCircle s) (AddCircle.toCircle t) : ℂ) :=
  rfl

private theorem integrable_smul_poissonFamily {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    {f : UnitAddCircle → ℂ} (hf : Measurable f) (hf1 : ∀ s, ‖f s‖ ≤ 1) :
    Integrable (fun s ↦ f s • poissonFamily R hR0 hR1 s) AddCircle.haarAddCircle :=
  (poissonFamily R hR0 hR1).continuous.integrable_of_compactSpace.bdd_smul 1
    hf.aestronglyMeasurable (ae_of_all _ hf1)

private theorem integral_smul_poissonFamily_apply {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    {f : UnitAddCircle → ℂ} (hf : Measurable f) (hf1 : ∀ s, ‖f s‖ ≤ 1) (t : UnitAddCircle) :
    (∫ s, f s • poissonFamily R hR0 hR1 s ∂AddCircle.haarAddCircle) t
      = ∫ s, f s * poissonFamily R hR0 hR1 s t ∂AddCircle.haarAddCircle :=
  ((ContinuousMap.evalCLM ℂ t).integral_comp_comm
    (integrable_smul_poissonFamily hR0 hR1 hf hf1)).symm

/-- Averaging the Poisson family against a function of modulus at most one gives a function of
modulus at most one. -/
private theorem norm_integral_smul_poissonFamily_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    {f : UnitAddCircle → ℂ} (hf : Measurable f) (hf1 : ∀ s, ‖f s‖ ≤ 1) :
    ‖∫ s, f s • poissonFamily R hR0 hR1 s ∂AddCircle.haarAddCircle‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ ?_
  have ht := norm_ofReal_mul_toCircle_lt_one hR0 hR1 t
  rw [integral_smul_poissonFamily_apply hR0 hR1 hf hf1]
  have hP : Integrable (fun s ↦ poissonKernel 0 (R * AddCircle.toCircle t)
      (AddCircle.toCircle s)) (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
    (continuous_poissonKernel_toCircle ht).integrable_of_compactSpace
  refine (norm_integral_le_of_norm_le hP (ae_of_all _ fun s ↦ ?_)).trans_eq
    (integral_poissonKernel_toCircle ht)
  have h0 : 0 ≤ poissonKernel 0 (R * AddCircle.toCircle t) (AddCircle.toCircle s) :=
    poissonKernel_nonneg (by simpa using ht.le)
  rw [norm_mul, poissonFamily_apply, poissonKernel_mul_toCircle_comm, Complex.norm_real,
    Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left h0 (hf1 s)

/-- The average of the Poisson family against the `n`-th monomial is `R ^ n` times it. -/
private theorem integral_fourier_smul_poissonFamily {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (n : ℕ) :
    ∫ s, AddCircle.fourier n s • poissonFamily R hR0 hR1 s ∂AddCircle.haarAddCircle
      = (R : ℂ) ^ n • (AddCircle.fourier n : C(UnitAddCircle, ℂ)) := by
  ext t
  rw [integral_smul_poissonFamily_apply hR0 hR1
    (AddCircle.fourier n : C(UnitAddCircle, ℂ)).continuous.measurable
    fun s ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe]]
  have h : ∀ s : UnitAddCircle, AddCircle.fourier n s * poissonFamily R hR0 hR1 s t
      = (poissonKernel 0 (R * AddCircle.toCircle t) (AddCircle.toCircle s) : ℂ)
        * AddCircle.fourier n s := fun s ↦ by
    rw [poissonFamily_apply, poissonKernel_mul_toCircle_comm, mul_comm]
  simp only [h]
  rw [integral_poissonKernel_mul_fourier n (norm_ofReal_mul_toCircle_lt_one hR0 hR1 t)]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, AddCircle.fourier_apply,
    natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

/-- **Reduction to densities**: the functional `ν`, smoothed by the Poisson kernels of radius `R`,
is a continuous density of `L¹` norm at most `‖ν‖` with Fourier coefficients
`R ^ n * conj (ν eₙ)`. -/
private theorem exists_continuous_density (ν : StrongDual ℂ C(UnitAddCircle, ℂ)) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ u : UnitAddCircle → ℂ, Continuous u ∧ ∫ s, ‖u s‖ ∂AddCircle.haarAddCircle ≤ ‖ν‖ ∧
      ∀ n : ℕ, AddCircle.fourierCoeff u n = (R : ℂ) ^ n * conj (ν (AddCircle.fourier n)) := by
  set Φ := poissonFamily R hR0 hR1 with hΦ
  set u : UnitAddCircle → ℂ := fun s ↦ conj (ν (Φ s)) with hu
  have huc : Continuous u := Complex.continuous_conj.comp (ν.continuous.comp Φ.continuous)
  have hconj : ∀ f : UnitAddCircle → ℂ, Measurable f → (∀ s, ‖f s‖ ≤ 1) →
      ∫ s, conj (f s) * u s ∂AddCircle.haarAddCircle
        = conj (ν (∫ s, f s • Φ s ∂AddCircle.haarAddCircle)) := by
    intro f hf hf1
    rw [hΦ, ← ν.integral_comp_comm (integrable_smul_poissonFamily hR0 hR1 hf hf1), ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [hu, hΦ, map_smul, smul_eq_mul, map_mul]
  refine ⟨u, huc, ?_, fun n ↦ ?_⟩
  · set χ : UnitAddCircle → ℂ := fun s ↦ u s / (‖u s‖ : ℂ) with hχ
    have hχm : Measurable χ :=
      huc.measurable.div (Complex.continuous_ofReal.comp huc.norm).measurable
    have hχ1 : ∀ s, ‖χ s‖ ≤ 1 := fun s ↦ by
      simp only [hχ, norm_div, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    have hχu : ∀ s, conj (χ s) * u s = (‖u s‖ : ℂ) := fun s ↦ by
      rcases eq_or_ne (u s) 0 with h | h
      · simp [h]
      have hn : (‖u s‖ : ℂ) ≠ 0 := by simpa using h
      simp only [hχ, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hn, mul_one]
    have h1 := hconj χ hχm hχ1
    simp only [hχu, integral_complex_ofReal] at h1
    have h2 := congrArg norm h1
    rw [RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun s ↦ norm_nonneg _)] at h2
    rw [h2]
    exact (ν.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (norm_integral_smul_poissonFamily_le hR0 hR1 hχm hχ1))
  · have h := hconj (AddCircle.fourier n)
      (AddCircle.fourier n : C(UnitAddCircle, ℂ)).continuous.measurable
      fun s ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe]
    simp only [← AddCircle.fourier_neg] at h
    rw [hΦ, integral_fourier_smul_poissonFamily hR0 hR1, map_smul, smul_eq_mul, map_mul, map_pow,
      Complex.conj_ofReal] at h
    exact h

/-- **Kolmogorov's theorem**: the means of `|C ν| ^ q`, `0 < q < 1`, are bounded by
`C_q ‖ν‖ ^ q`. -/
theorem circleAverage_norm_cauchyTransform_rpow_le {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : StrongDual ℂ C(UnitAddCircle, ℂ)), ∀ r ∈ Ico (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖cauchyTransform ν z‖ ^ q) 0 r ≤ C * ‖ν‖ ^ q := by
  have hcos := cos_mul_pi_div_two_pos hq
  refine ⟨4 / Real.cos (q * π / 2), by positivity, fun ν r hr ↦ ?_⟩
  set R := (r + 1) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith [hr.1]
  have hR1 : R < 1 := by rw [hR]; linarith [hr.2]
  have hrR : r < R := by rw [hR]; linarith [hr.2]
  obtain ⟨u, huc, hL1, hcoeff⟩ := exists_continuous_density ν hR0.le hR1
  have heq : ∀ z ∈ sphere (0 : ℂ) |r|,
      ‖cauchyTransform ν z‖ ^ q = ‖cauchyIntegral u ((R⁻¹ : ℝ) • z)‖ ^ q := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr.1] at hz
    have hz1 : ‖z‖ < 1 := hz.trans_lt hr.2
    have hz' : ‖(R⁻¹ : ℝ) • z‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hz, inv_mul_lt_one₀ hR0]
      exact hrR
    have h' : HasSum (fun n : ℕ ↦ z ^ n * conj (ν (AddCircle.fourier n)))
        (cauchyIntegral u ((R⁻¹ : ℝ) • z)) := by
      refine (hasSum_cauchyIntegral huc.integrable_of_compactSpace hz').congr_fun fun n ↦ ?_
      have : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
      rw [hcoeff, Complex.real_smul, mul_pow, Complex.ofReal_inv, inv_pow]
      field_simp
    rw [(hasSum_cauchyTransform ν hz1).unique h']
  have hρ0 : 0 ≤ R⁻¹ * r := mul_nonneg (by positivity) hr.1
  have hρ1 : R⁻¹ * r < 1 := by rwa [inv_mul_lt_one₀ hR0]
  have havg : Real.circleAverage (fun z ↦ ‖cauchyTransform ν z‖ ^ q) 0 r
      = Real.circleAverage (fun z ↦ ‖cauchyIntegral u z‖ ^ q) 0 (R⁻¹ * r) := by
    rw [Real.circleAverage_congr_sphere heq,
      circleAverage_zero_eq_integral, circleAverage_zero_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [havg]
  refine (circleAverage_cauchyIntegral_le huc hq hρ0 hρ1).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ norm_nonneg _) hL1 hq.1.le) (by positivity)

end ReverseCarleson

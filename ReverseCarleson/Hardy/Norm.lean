/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Hardy.Circle
public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import AnalysisToolkit.CirclePolynomials.Arcs
public import AnalysisToolkit.CirclePolynomials.Hardy
public import TauCeti.Analysis.Complex.Poisson.InverseSquare

/-!
# The norm of the Hardy space and of its reproducing kernels

For a function that is continuous on the closed disc, `‖f‖_p` is the `L^p` norm of the boundary
values. The norm of the reproducing kernel `k_w` is comparable with `(1 - |w|) ^ (-1/p')`.

## Implementation notes

* The upper estimate of `‖k_w‖_p` follows from `lintegral_kernel_le`, an estimate on an arbitrary
  arc of length at most `2π`, which is also used for the balayage.
* NOTEBOOK: the paper says that for `p = 2` the function `|K_w(z)| ^ 2` is the Poisson kernel;
  this holds only for `|z| = 1` (`norm_normalizedKernel_two_sq`).
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {p : ℝ} {f : ℂ → ℂ}

/-- For `f` in the disc algebra, `‖f‖_p ^ p` is the mean of `|f| ^ p` on the unit circle. -/
theorem hardyNormPow_eq_circleAverage (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) :
    hardyNormPow p f = ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1) := by
  set A : ℝ → ℝ := Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 with hA
  have hmono : MonotoneOn A (Ico 0 1) :=
    AnalysisToolkit.monotoneOn_circleAverage_norm_rpow hp hf
  have hcont : ContinuousOn A (Icc 0 1) := by
    set q : ℝ → ℝ := fun r ↦ (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) with hq
    have hmem : ∀ r θ, circleMap 0 (q r) θ ∈ closedBall (0 : ℂ) 1 := by
      intro r θ
      have h := (projIcc (0 : ℝ) 1 zero_le_one r).property
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg h.1]
      exact h.2
    have hg : Continuous fun x : ℝ × ℝ ↦ ‖f (circleMap 0 (q x.1) x.2)‖ ^ p := by
      refine Continuous.rpow_const (Continuous.norm ?_) fun _ ↦ Or.inr hp.le
      refine hc.comp_continuous ?_ fun x ↦ hmem x.1 x.2
      have : Continuous q := continuous_subtypeVal.comp continuous_projIcc
      unfold circleMap
      fun_prop
    have hB : Continuous fun r ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        ‖f (circleMap 0 (q r) θ)‖ ^ p :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r θ ↦ ‖f (circleMap 0 (q r) θ)‖ ^ p) hg 0 (2 * π))
    refine hB.continuousOn.congr fun r hr ↦ ?_
    have : q r = r := by simp [hq, projIcc_of_mem zero_le_one hr]
    simp only [this, hA, Real.circleAverage_def, smul_eq_mul]
  have hlim : Tendsto A (𝓝[<] 1) (𝓝 (A 1)) := by
    have h := (hcont 1 (right_mem_Icc.2 zero_le_one)).mono Ico_subset_Icc_self
    rw [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT zero_lt_one] at h
    exact h
  have hle : ∀ r ∈ Ico (0 : ℝ) 1, A r ≤ A 1 := by
    intro r hr
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
    exact hmono hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le
  refine le_antisymm (iSup₂_le fun r hr ↦ ENNReal.ofReal_le_ofReal (hle r hr)) ?_
  refine le_of_tendsto (ENNReal.tendsto_ofReal hlim) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact le_iSup₂ (f := fun r (_ : r ∈ Ico (0 : ℝ) 1) ↦ ENNReal.ofReal (A r)) r
    (Ioo_subset_Ico_self hr)

/-- For `f` in the disc algebra, the integral of `|f| ^ p` for the length is `2π ‖f‖_p ^ p`. -/
theorem lintegral_arcLength (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂arcLength = ENNReal.ofReal (2 * π) * hardyNormPow p f := by
  have hcp := continuous_circlePoint
  have hmem : ∀ θ, circlePoint θ ∈ sphere (0 : ℂ) 1 := fun θ ↦
    mem_sphere_zero_iff_norm.2 (norm_circlePoint θ)
  have hae : ∀ᵐ z ∂arcLength, z ∈ sphere (0 : ℂ) 1 := by
    unfold arcLength
    exact (ae_map_iff hcp.aemeasurable isClosed_sphere.measurableSet).2
      (Eventually.of_forall hmem)
  have hm : AEMeasurable (fun z ↦ ‖f z‖ₑ ^ p) arcLength := by
    have h := ((hc.mono sphere_subset_closedBall).aestronglyMeasurable (μ := arcLength)
      isClosed_sphere.measurableSet).eNorm
    rw [Measure.restrict_eq_self_of_ae_mem hae] at h
    exact h.pow_const p
  have hg : Continuous fun θ ↦ ‖f (circlePoint θ)‖ ^ p :=
    Continuous.rpow_const (hc.comp_continuous hcp fun θ ↦ sphere_subset_closedBall (hmem θ)).norm
      fun _ ↦ Or.inr hp.le
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  rw [hardyNormPow_eq_circleAverage hp hf hc, ← ENNReal.ofReal_mul h2, arcLength,
    lintegral_map' hm hcp.aemeasurable]
  have hint : 2 * π * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1
      = ∫ θ in Ioc 0 (2 * π), ‖f (circlePoint θ)‖ ^ p := by
    rw [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ (by positivity),
      intervalIntegral.integral_of_le h2]
    simp only [circlePoint_eq_circleMap]
  rw [hint, ofReal_integral_eq_lintegral_ofReal
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun θ ↦ by positivity)]
  refine lintegral_congr fun θ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- The functions of the disc algebra are in `H^p`. -/
theorem isHardy_of_continuousOn (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) : IsHardy p f := by
  refine ⟨hf, ?_⟩
  rw [hardyNorm, hardyNormPow_eq_circleAverage hp hf hc]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- The `p`-th power of the norm is `hardyNormPow`. -/
lemma hardyNorm_rpow (hp : 0 < p) (f : ℂ → ℂ) : hardyNorm p f ^ p = hardyNormPow p f := by
  rw [hardyNorm, one_div, ENNReal.rpow_inv_rpow hp.ne']

/-- The reproducing kernel of a point of the disc is holomorphic in the disc. -/
lemma differentiableOn_szegoKernel {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (szegoKernel w) (ball 0 1) := by
  unfold szegoKernel
  exact DifferentiableOn.inv (by fun_prop) fun z hz ↦
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.1 hz).le hw

/-- The reproducing kernel of a point of the disc is continuous on the closed disc. -/
lemma continuousOn_szegoKernel {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (szegoKernel w) (closedBall 0 1) := by
  unfold szegoKernel
  exact ContinuousOn.inv₀ (by fun_prop) fun z hz ↦
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.1 hz) hw

/-- For `0 ≤ ρ`, the point `ρ e^{is}` is at distance at least `1 - ρ` from `1`. -/
private lemma one_sub_le_norm_one_sub_mul_exp {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) :
    1 - ρ ≤ ‖1 - ρ * Complex.exp (s * Complex.I)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (ρ * Complex.exp (s * Complex.I))
  rwa [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
    Real.norm_of_nonneg hρ] at h

/-- For `0 ≤ ρ ≤ 1` and `0 ≤ s ≤ π`, the point `ρ e^{is}` is at distance at least `s / π`
from `1`. -/
private lemma div_pi_le_norm_one_sub_mul_exp {ρ s : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs0 : 0 ≤ s) (hsπ : s ≤ π) : s / π ≤ ‖1 - ρ * Complex.exp (s * Complex.I)‖ := by
  have hj := AnalysisToolkit.two_div_pi_mul_abs_le_norm_circleExp_sub_one (t := s)
    (by rwa [abs_of_nonneg hs0])
  rw [Circle.coe_exp, abs_of_nonneg hs0] at hj
  have ht := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (s * Complex.I))
    (ρ * Complex.exp (s * Complex.I)) 1
  have e1 : ‖Complex.exp (s * Complex.I) - ρ * Complex.exp (s * Complex.I)‖ = 1 - ρ := by
    rw [← one_sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [e1, norm_sub_rev (_ * _) (1 : ℂ)] at ht
  have := one_sub_le_norm_one_sub_mul_exp hρ0 s
  have e2 : 2 / π * s = 2 * (s / π) := by ring
  linarith

/-- The integral of the kernel over the whole circle, for the point `ρ'` with `0 ≤ ρ' ≤ ρ < 1`. -/
private lemma intervalIntegral_kernel_le (hp : 1 < p) {ρ ρ' : ℝ} (hρ'0 : 0 ≤ ρ')
    (hρ'ρ : ρ' ≤ ρ) (hρ1 : ρ < 1) :
    ∫ s in (-π)..π, 1 / ‖1 - ρ' * Complex.exp (s * Complex.I)‖ ^ p ≤
      2 * π * (p / (p - 1)) * (1 - ρ) ^ (1 - p) := by
  set G : ℝ → ℝ := fun s ↦ 1 / ‖1 - ρ' * Complex.exp (s * Complex.I)‖ ^ p with hG
  have hδ : 0 < 1 - ρ := by linarith
  have hlow : ∀ s : ℝ, 1 - ρ ≤ ‖1 - ρ' * Complex.exp (s * Complex.I)‖ := fun s ↦
    le_trans (by linarith) (one_sub_le_norm_one_sub_mul_exp hρ'0 s)
  have hGc : Continuous G := by
    refine continuous_const.div (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr
      (by linarith)) fun s ↦ ?_
    exact (Real.rpow_pos_of_pos (hδ.trans_le (hlow s)) _).ne'
  have hGeven : ∀ s, G (-s) = G s := by
    intro s
    have : (1 : ℂ) - ρ' * Complex.exp ((-s : ℝ) * Complex.I)
        = conj (1 - ρ' * Complex.exp (s * Complex.I)) := by
      rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
    simp only [hG]
    rw [this, Complex.norm_conj]
  have hhalf : ∫ s in (-π)..π, G s = 2 * ∫ s in (0 : ℝ)..π, G s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _), two_mul]
    congr 1
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) G
    simp only [hGeven, neg_zero] at h
    exact h.symm
  set c := π * (1 - ρ) with hc
  have hc0 : 0 < c := by positivity
  have hcπ : c ≤ π := mul_le_of_le_one_right Real.pi_pos.le (by linarith)
  have h1 : ∫ s in (0 : ℝ)..c, G s ≤ π * (1 - ρ) ^ (1 - p) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hc0.le
      (hGc.intervalIntegrable 0 c)
      (intervalIntegrable_const (c := 1 / (1 - ρ) ^ p)) fun s _ ↦
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hδ _)
          (Real.rpow_le_rpow hδ.le (hlow s) (by linarith))
    refine h.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.rpow_sub hδ,
      Real.rpow_one, hc]
    ring
  have h2 : ∫ s in c..π, G s ≤ π * (1 - ρ) ^ (1 - p) / (p - 1) := by
    have h0 : (0 : ℝ) ∉ uIcc c π := by
      rw [uIcc_of_le hcπ]; exact fun h ↦ absurd h.1 (not_le.2 hc0)
    have hbound : ∀ s ∈ Icc c π, G s ≤ π ^ p * s ^ (-p) := by
      intro s hs
      have hs0 : 0 < s := hc0.trans_le hs.1
      have h := one_div_le_one_div_of_le (Real.rpow_pos_of_pos (div_pos hs0 Real.pi_pos) p)
        (Real.rpow_le_rpow (div_pos hs0 Real.pi_pos).le
          (div_pi_le_norm_one_sub_mul_exp hρ'0 (by linarith) hs0.le hs.2)
          (by linarith : 0 ≤ p))
      refine h.trans_eq ?_
      rw [Real.div_rpow hs0.le Real.pi_pos.le, one_div_div, Real.rpow_neg hs0.le,
        div_eq_mul_inv]
    have h := intervalIntegral.integral_mono_on (μ := volume) hcπ (hGc.intervalIntegrable c π)
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul (π ^ p)) hbound
    refine h.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have e : π ^ p * c ^ (-p + 1) = π * (1 - ρ) ^ (1 - p) := by
      rw [hc, neg_add_eq_sub, Real.mul_rpow Real.pi_pos.le hδ.le, ← mul_assoc,
        ← Real.rpow_add Real.pi_pos, add_sub_cancel, Real.rpow_one]
    have : 0 < p - 1 := by linarith
    rw [← e, show -p + 1 = -(p - 1) by ring, div_neg, ← neg_div, neg_sub, mul_div_assoc']
    gcongr
    exact sub_le_self _ (by positivity)
  rw [hhalf, ← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)]
  have hp1 : p - 1 ≠ 0 := by linarith
  have e : 2 * π * (p / (p - 1)) * (1 - ρ) ^ (1 - p)
      = 2 * (π * (1 - ρ) ^ (1 - p) + π * (1 - ρ) ^ (1 - p) / (p - 1)) := by
    field_simp
    ring
  rw [e]
  linarith

/-- The basic estimate for the integral of the kernel on an arc, for `|z| ≤ 1` and a point of
modulus `ρ < 1`. -/
theorem lintegral_kernel_le (hp : 1 < p) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) {a b : ℝ} (hab : b ≤ a + 2 * π) :
    ∫⁻ θ in Ioo a b, ENNReal.ofReal (1 / ‖1 - conj (ρ * circlePoint θ) * z‖ ^ p) ≤
      ENNReal.ofReal (2 * π * (p / (p - 1)) * (1 - ρ) ^ (1 - p)) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  set α := Complex.arg z with hα
  set ρ' := ρ * ‖z‖ with hρ'
  have hρ'0 : 0 ≤ ρ' := mul_nonneg hρ0 (norm_nonneg z)
  have hρ'ρ : ρ' ≤ ρ := mul_le_of_le_one_right hρ0 hz
  set G : ℝ → ℝ := fun s ↦ 1 / ‖1 - ρ' * Complex.exp (s * Complex.I)‖ ^ p with hG
  have hGθ : ∀ θ, 1 / ‖1 - conj (ρ * circlePoint θ) * z‖ ^ p = G (α - θ) := by
    intro θ
    have : conj (ρ * circlePoint θ) * z = ρ' * Complex.exp ((α - θ : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [circlePoint, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, hρ', hα, Complex.ofReal_sub, sub_mul,
        sub_eq_add_neg (_ * Complex.I), Complex.exp_add, Complex.ofReal_mul, mul_neg]
      ring
    rw [this]
  have hGc : Continuous G := by
    refine continuous_const.div (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr
      (by linarith)) fun s ↦ ?_
    have : 0 < 1 - ρ' := by linarith
    exact (Real.rpow_pos_of_pos (this.trans_le (one_sub_le_norm_one_sub_mul_exp hρ'0 s)) _).ne'
  have hG0 : ∀ s, 0 ≤ G s := fun s ↦ by positivity
  have hGper : Function.Periodic G (2 * π) := by
    intro s
    simp only [hG, Complex.ofReal_add, add_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hmain : ∫ s in (-π)..π, G s ≤ 2 * π * (p / (p - 1)) * (1 - ρ) ^ (1 - p) :=
    intervalIntegral_kernel_le hp hρ'0 hρ'ρ hρ1
  have hGa : Continuous fun θ ↦ G (α - θ) := hGc.comp (by fun_prop)
  simp only [hGθ]
  calc ∫⁻ θ in Ioo a b, ENNReal.ofReal (G (α - θ))
      ≤ ∫⁻ θ in Ioc a (a + 2 * π), ENNReal.ofReal (G (α - θ)) :=
        lintegral_mono_set fun θ hθ ↦ ⟨hθ.1, hθ.2.le.trans hab⟩
    _ = ENNReal.ofReal (∫ θ in Ioc a (a + 2 * π), G (α - θ)) :=
        (ofReal_integral_eq_lintegral_ofReal
          (hGa.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun θ ↦ hG0 _)).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hmain)
      rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_comp_sub_left, show α - a = α - (a + 2 * π) + 2 * π by ring,
        hGper.intervalIntegral_add_eq _ (-π), show -π + 2 * π = π by ring]

/-- The upper estimate of the norm of the reproducing kernel. -/
theorem hardyNormPow_szegoKernel_le (hp : 1 < p) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hardyNormPow p (szegoKernel w) ≤ ENNReal.ofReal (p / (p - 1) * (1 - ‖w‖) ^ (1 - p)) := by
  have hρ : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  refine iSup₂_le fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
  have hz : ‖(r : ℂ) * Complex.exp (w.arg * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
    exact hr.2.le
  have h := lintegral_kernel_le hp (ρ := ‖w‖) ⟨norm_nonneg w, hρ⟩ hz (a := 0) (b := 2 * π)
    (by rw [zero_add])
  set g : ℝ → ℝ := fun θ ↦ ‖szegoKernel w (circleMap 0 r θ)‖ ^ p with hg
  have hgθ : ∀ θ, 1 / ‖1 - conj (‖w‖ * circlePoint θ) *
      ((r : ℂ) * Complex.exp (w.arg * Complex.I))‖ ^ p = g θ := by
    intro θ
    have e : ‖1 - conj (‖w‖ * circlePoint θ) * ((r : ℂ) * Complex.exp (w.arg * Complex.I))‖
        = ‖1 - conj w * circleMap 0 r θ‖ := by
      rw [← Complex.norm_conj (1 - conj w * circleMap 0 r θ)]
      congr 1
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      simp only [circlePoint, circleMap_zero, map_sub, map_one, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg]
      ring
    simp only [hg, szegoKernel]
    rw [e, norm_inv, Real.inv_rpow (norm_nonneg _), one_div]
  simp only [hgθ] at h
  have hgc : Continuous g := by
    have hmem : ∀ θ, circleMap 0 r θ ∈ closedBall (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1]
      exact hr.2.le
    exact ((continuousOn_szegoKernel hρ).comp_continuous (continuous_circleMap 0 r)
      hmem).norm.rpow_const fun _ ↦ Or.inr (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal (hgc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (Eventually.of_forall fun θ ↦ by positivity), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity)] at h
  have hp1 : 0 < p - 1 := by linarith
  have hδ : 0 < 1 - ‖w‖ := by linarith
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

/-- The lower estimate of the norm of the reproducing kernel. -/
theorem le_hardyNormPow_szegoKernel (hp : 1 < p) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal ((2 ^ p * π)⁻¹ * (1 - ‖w‖) ^ (1 - p)) ≤ hardyNormPow p (szegoKernel w) := by
  have hρ : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hf := differentiableOn_szegoKernel hρ
  have hc := continuousOn_szegoKernel hρ
  have hp0 : 0 < p := by linarith
  rw [hardyNormPow_eq_circleAverage hp0 hf hc]
  refine ENNReal.ofReal_le_ofReal ?_
  set g : ℝ → ℝ := fun θ ↦ ‖szegoKernel w (circleMap 0 1 θ)‖ ^ p with hg
  have hmem : ∀ θ, circleMap 0 1 θ ∈ closedBall (0 : ℂ) 1 := fun θ ↦
    sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)
  have hgc : Continuous g :=
    Continuous.rpow_const (hc.comp_continuous (continuous_circleMap 0 1) hmem).norm
      fun _ ↦ Or.inr hp0.le
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ ↦ by positivity
  set δ := 1 - ‖w‖ with hδdef
  have hδ : 0 < δ := by linarith
  have hδπ : δ ≤ π := by linarith [norm_nonneg w, Real.pi_gt_three]
  set β := w.arg with hβ
  have hlow : ∀ θ ∈ Icc (β - δ) (β + δ), ((2 * δ) ^ p)⁻¹ ≤ g θ := by
    intro θ hθ
    set s := θ - β with hs
    have hsδ : |s| ≤ δ := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have e : 1 - conj w * circleMap 0 1 θ = 1 - ‖w‖ * Complex.exp (Complex.I * s) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [circleMap_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_one, one_mul, mul_assoc,
        ← Complex.exp_add, hs, hβ, Complex.ofReal_sub]
      ring_nf
    have hle : ‖1 - conj w * circleMap 0 1 θ‖ ≤ 2 * δ := by
      rw [e]
      have h1 : (1 : ℂ) - ‖w‖ * Complex.exp (Complex.I * s)
          = (δ : ℂ) - ‖w‖ * (Complex.exp (Complex.I * s) - 1) := by
        push_cast [hδdef]; ring
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hδ.le,
        Real.norm_of_nonneg (norm_nonneg w), two_mul]
      gcongr
      refine (mul_le_of_le_one_left (norm_nonneg _) hρ.le).trans ?_
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s)).trans hsδ
    have hpos : 0 < ‖1 - conj w * circleMap 0 1 θ‖ :=
      norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.1 (hmem θ)) hρ
    simp only [hg, szegoKernel]
    rw [norm_inv, Real.inv_rpow (norm_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
      (Real.rpow_le_rpow hpos.le hle hp0.le)
  have hper : Function.Periodic g (2 * π) := fun θ ↦ by
    simp only [hg, (periodic_circleMap (0 : ℂ) 1) θ]
  have hshift : ∫ θ in (0 : ℝ)..2 * π, g θ = ∫ θ in (β - π)..(β + π), g θ := by
    have h := hper.intervalIntegral_add_eq 0 (β - π)
    rwa [zero_add, show β - π + 2 * π = β + π by ring] at h
  have hsmall : 2 * δ * ((2 * δ) ^ p)⁻¹ ≤ ∫ θ in (β - π)..(β + π), g θ := by
    refine le_trans ?_ (intervalIntegral.integral_mono_interval (μ := volume) (c := β - π)
      (a := β - δ) (b := β + δ) (d := β + π) (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall hg0) (hgc.intervalIntegrable _ _))
    have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : β - δ ≤ β + δ)
      (intervalIntegrable_const (c := ((2 * δ) ^ p)⁻¹)) (hgc.intervalIntegrable _ _) hlow
    rwa [intervalIntegral.integral_const, smul_eq_mul,
      show β + δ - (β - δ) = 2 * δ by ring] at h
  have e : (2 ^ p * π)⁻¹ * δ ^ (1 - p) = (2 * π)⁻¹ * (2 * δ * ((2 * δ) ^ p)⁻¹) := by
    rw [Real.mul_rpow two_pos.le hδ.le, Real.rpow_sub hδ, Real.rpow_one]
    field_simp
  rw [Real.circleAverage_def, smul_eq_mul, e, hshift]
  exact mul_le_mul_of_nonneg_left hsmall (by positivity)

/-- **The norm of the reproducing kernel**: `‖k_w‖_p ≃ (1 - |w|) ^ (-1/p')`, `1/p + 1/p' = 1`. -/
theorem hardyNorm_szegoKernel (hp : 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (c * (1 - ‖w‖) ^ (-(1 - 1 / p))) ≤ hardyNorm p (szegoKernel w) ∧
      hardyNorm p (szegoKernel w) ≤ ENNReal.ofReal (C * (1 - ‖w‖) ^ (-(1 - 1 / p))) := by
  refine ⟨(2 ^ p * π)⁻¹ ^ (1 / p), (p / (p - 1)) ^ (1 / p), by positivity, fun w hw ↦ ?_⟩
  have hρ : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hδ : 0 < 1 - ‖w‖ := by linarith
  have : 0 < p := by linarith
  have : 0 < p - 1 := by linarith
  have key : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (c ^ (1 / p) * (1 - ‖w‖) ^ (-(1 - 1 / p)))
      = ENNReal.ofReal (c * (1 - ‖w‖) ^ (1 - p)) ^ (1 / p) := by
    intro c hc
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hc (by positivity), ← Real.rpow_mul hδ.le,
      show (1 - p) * (1 / p) = -(1 - 1 / p) by field_simp; ring]
  rw [hardyNorm, key _ (by positivity), key _ (by positivity)]
  exact ⟨ENNReal.rpow_le_rpow (le_hardyNormPow_szegoKernel hp hw) (by positivity),
    ENNReal.rpow_le_rpow (hardyNormPow_szegoKernel_le hp hw) (by positivity)⟩

/-- For `p = 2` and `|z| = 1`, `|K_w(z)| ^ 2` is the Poisson kernel. -/
theorem norm_normalizedKernel_two_sq {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : ‖z‖ = 1) :
    ‖normalizedKernel 2 w z‖ ^ 2 = poissonKernel 0 w z := by
  have hρ : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hf := differentiableOn_szegoKernel hρ
  have hc := continuousOn_szegoKernel hρ
  have hdist : ∀ y : ℂ, ‖y‖ = 1 → ‖1 - conj w * y‖ = ‖y - w‖ := fun y hy ↦ by
    rw [Complex.norm_one_sub_conj_mul_comm, Complex.norm_one_sub_conj_mul hy, norm_sub_rev]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hN : hardyNormPow 2 (szegoKernel w) = ENNReal.ofReal (1 - ‖w‖ ^ 2)⁻¹ := by
    rw [hardyNormPow_eq_circleAverage two_pos hf hc]
    have hw' : w ∈ ball (0 : ℂ) |1| := by rwa [abs_one]
    have h := TauCeti.circleAverage_inv_norm_sub_sq_of_mem_ball hw'
    rw [sub_zero, one_pow] at h
    rw [← h]
    congr 1
    refine Real.circleAverage_congr_sphere fun y hy ↦ ?_
    rw [abs_one, mem_sphere_zero_iff_norm] at hy
    simp only [szegoKernel, Real.rpow_two, norm_inv, hdist y hy, inv_pow]
  have hn : (hardyNorm 2 (szegoKernel w)).toReal ^ 2 = (1 - ‖w‖ ^ 2)⁻¹ := by
    rw [hardyNorm, hN, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  rw [normalizedKernel, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hn,
    szegoKernel, norm_inv, hdist z hz, poissonKernel_def]
  simp only [sub_zero, hz, one_pow]
  rw [inv_pow, div_inv_eq_mul, inv_mul_eq_div]

end ReverseCarleson

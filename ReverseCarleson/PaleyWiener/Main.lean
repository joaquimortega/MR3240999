/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.PaleyWiener.Kadets

/-!
# The reproducing kernel thesis fails in the Paley–Wiener space

The Remark of Section 2.

## Implementation notes

* CORRECTION (NOTEBOOK: a mistake of the paper). The paper bounds `∑_{n ≠ 0} |sinc (π (x_n - w))|²`
  from below, near the real axis, by the term of the point nearest to `w`. For `w = -1/8` the
  nearest points `x_{-1} = -9/8` and `x_1 = 7/8` are zeros of the kernel. Two consecutive points
  are used instead.
* NOTEBOOK. The Kadets–Ingham theorem is not needed for the failure of the reverse inequality:
  `sin (π (z - 1/8) / 2) sin (π (z - 7/8) / 2) / (z - 1/8)` is in `PW_π` and vanishes on the
  points of the measure. The proof here follows the paper and uses the interpolation of
  `Kadets`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

/-- The kernel of the example is the kernel of Tau Ceti for `t = π`, at the conjugate point. -/
private theorem pwKernel_eq (w : ℂ) : pwKernel w = paleyWienerKernel π (conj w) := by
  funext z
  by_cases h : z = w
  · subst h
    have := paleyWienerKernel_conj_self π (conj z)
    rw [Complex.conj_conj] at this
    rw [this, pwKernel, ite_eq_left rfl, div_self (by exact_mod_cast Real.pi_ne_zero)]
  · rw [paleyWienerKernel_eq π (by simpa using h), pwKernel, ite_eq_right h, Complex.conj_conj]

private theorem lineNormSq_pwKernel_eq_integral (w : ℂ) :
    lineNormSq (pwKernel w)
      = ENNReal.ofReal (∫ x : ℝ, ‖paleyWienerKernel π (conj w) x‖ ^ 2) := by
  have hL := memLp_paleyWienerKernel Real.pi_pos.le (conj w)
  have hint : Integrable (fun x : ℝ ↦ ‖paleyWienerKernel π (conj w) x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
  have he (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  unfold lineNormSq
  rw [pwKernel_eq]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]

/-- The integral with respect to the measure of the example is the sum over the points. -/
private theorem lintegral_pwMeasure (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂pwMeasure = ∑' n : {n : ℤ // n ≠ 0}, g (pwPoint n) := by
  simp only [pwMeasure, lintegral_sum_measure, lintegral_dirac]

/-- The elementary two-sided estimate of `x / sinh x`. -/
private theorem div_sinh_bounds {x : ℝ} (hx : 0 < x) :
    1 / 2 * ((1 + x) * Real.exp (-x)) ≤ x / Real.sinh x ∧
      x / Real.sinh x ≤ (1 + 2 * x) * Real.exp (-x) := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he2 : Real.exp (-x) = Real.exp x * Real.exp (-2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 - 2 * x ≤ Real.exp (-2 * x) := by
    have := Real.add_one_le_exp (-2 * x); linarith
  have h3 : Real.exp (-2 * x) * (1 + 2 * x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x))
      (Real.exp_pos (-2 * x)).le
    rwa [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, add_comm, ← neg_mul] at h
  have hsinh := Real.sinh_eq x
  have hp := Real.exp_pos x
  have hq := Real.exp_pos (-x)
  have hA : Real.sinh x ≤ x * Real.exp x := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]
  have hB : Real.sinh x ≤ Real.exp x / 2 := by linarith
  have hC : x * Real.exp x ≤ (1 + 2 * x) * Real.sinh x := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hp.le]
  constructor
  · rw [le_div_iff₀ hs]
    have h4 : (1 + x) * Real.sinh x ≤ 2 * (x * Real.exp x) := by
      nlinarith [mul_le_mul_of_nonneg_left hB hx.le]
    nlinarith [mul_le_mul_of_nonneg_left h4 hq.le]
  · rw [div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hC hq.le]

/-- Two consecutive points of the example cannot be both close to zeros of `sin (π (· - w))`. -/
private theorem quarter_le_norm_sin_sq_add (v : ℂ) {d : ℝ} (hd : d = 3 / 4 ∨ d = 5 / 4) :
    1 / 4 ≤ ‖Complex.sin v‖ ^ 2 + ‖Complex.sin (v + π * d)‖ ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have habs : |Real.cos (π * d)| = √2 / 2 ∧ |Real.sin (π * d)| = √2 / 2 := by
    have h0 : (0 : ℝ) ≤ √2 / 2 := by positivity
    rcases hd with rfl | rfl
    · rw [show π * (3 / 4) = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub, abs_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four, abs_of_nonneg h0]
      exact ⟨rfl, rfl⟩
    · rw [show π * (5 / 4) = π / 4 + π by ring, Real.cos_add_pi, Real.sin_add_pi, abs_neg,
        abs_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, abs_of_nonneg h0]
      exact ⟨rfl, rfl⟩
  set a := ‖Complex.sin v‖
  set b := ‖Complex.sin (v + π * d)‖
  have hcos : ‖Complex.cos v‖ ≤ √2 * b + a := by
    have h : Complex.cos v * (Real.sin (π * d) : ℂ)
        = Complex.sin (v + π * d) - Complex.sin v * (Real.cos (π * d) : ℂ) := by
      rw [Complex.sin_add, Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_mul]
      ring
    have h' := norm_sub_le (Complex.sin (v + π * d))
      (Complex.sin v * (Real.cos (π * d) : ℂ))
    rw [← h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, habs.1, habs.2] at h'
    change ‖Complex.cos v‖ * (√2 / 2) ≤ b + a * (√2 / 2) at h'
    have h'' := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg 2)
    have e : √2 * (√2 / 2) = 1 := by linear_combination h2 / 2
    linear_combination h'' + (a - ‖Complex.cos v‖) * e
  have h1 : (1 : ℝ) ≤ a ^ 2 + ‖Complex.cos v‖ ^ 2 := by
    have h := norm_add_le (Complex.sin v ^ 2) (Complex.cos v ^ 2)
    rwa [Complex.sin_sq_add_cos_sq, norm_one, norm_pow, norm_pow] at h
  have h3 : ‖Complex.cos v‖ ^ 2 ≤ (√2 * b + a) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcos 2
  nlinarith [sq_nonneg (a - √2 * b)]

/-- `|sin z| ≥ |sinh (Im z)|`. -/
private theorem sinh_sq_le_norm_sin_sq (z : ℂ) : Real.sinh z.im ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
  have h : Complex.sin z = (Real.sin z.re * Real.cosh z.im : ℝ)
      + (Real.cos z.re * Real.sinh z.im : ℝ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add_mul_I]
    push_cast
    ring
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, mul_pow, Real.cosh_sq,
    Real.cos_sq']
  nlinarith [sq_nonneg (Real.sin z.re)]

/-- A lower bound of the kernel at a point at distance at most `R` of `w`. -/
private theorem norm_sin_sq_div_le {w z : ℂ} {R : ℝ} (hR : ‖z - w‖ ≤ R) :
    ‖Complex.sin (π * (z - w))‖ ^ 2 / (π * R) ^ 2 ≤ ‖pwKernel w z‖ ^ 2 := by
  by_cases h : z = w
  · subst h
    simp [pwKernel]
  have h0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [pwKernel, ite_eq_right h, norm_div, div_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  gcongr

/-- The points of the example are within `1/8` of the integers. -/
private theorem abs_pwPoint_sub_le (n : ℤ) : |pwPoint n - n| ≤ 1 / 8 := by
  unfold pwPoint
  split_ifs
  · rw [add_sub_cancel_left, abs_of_nonneg (by norm_num)]
  · rw [show (n : ℝ) - 1 / 8 - n = -(1 / 8) by ring, abs_neg, abs_of_nonneg (by norm_num)]

private theorem norm_pwPoint_sub_le (n : ℤ) (w : ℂ) :
    ‖(pwPoint n : ℂ) - w‖ ≤ |(n : ℝ) - w.re| + 1 / 8 + |w.im| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    abs_neg]
  have h := abs_sub_le (pwPoint n) n w.re
  linarith [abs_pwPoint_sub_le n]

/-- Near the real axis two consecutive points give a lower bound of the sum. -/
private theorem exists_finset_of_abs_im_le {w : ℂ} (hw : |w.im| ≤ 1) :
    ∃ F : Finset ℤ, 0 ∉ F ∧
      1 / (4 * (π * 6) ^ 2) ≤ ∑ n ∈ F, ‖pwKernel w (pwPoint n)‖ ^ 2 := by
  obtain ⟨m, hm0, hm1, hr, hr'⟩ : ∃ m : ℤ, m ≠ 0 ∧ m + 1 ≠ 0 ∧ |(m : ℝ) - w.re| ≤ 3 ∧
      |((m + 1 : ℤ) : ℝ) - w.re| ≤ 4 := by
    have h1 := Int.floor_le w.re
    have h2 := Int.lt_floor_add_one w.re
    by_cases h : ⌊w.re⌋ = -1 ∨ ⌊w.re⌋ = 0
    · have hl : (-1 : ℝ) ≤ ⌊w.re⌋ := by
        exact_mod_cast (show -1 ≤ ⌊w.re⌋ by omega)
      have hu : (⌊w.re⌋ : ℝ) ≤ 0 := by
        exact_mod_cast (show ⌊w.re⌋ ≤ 0 by omega)
      refine ⟨1, one_ne_zero, by norm_num, abs_le.2 ?_, abs_le.2 ?_⟩ <;> push_cast <;>
        constructor <;> linarith
    · refine ⟨⌊w.re⌋, by omega, by omega, abs_le.2 ?_, abs_le.2 ?_⟩ <;> push_cast <;>
        constructor <;> linarith
  refine ⟨{m, m + 1}, by simp [hm0.symm, hm1.symm], ?_⟩
  rw [Finset.sum_pair (by omega)]
  have hd : pwPoint (m + 1) - pwPoint m = 3 / 4 ∨ pwPoint (m + 1) - pwPoint m = 5 / 4 := by
    by_cases h : Even m
    · left
      rw [pwPoint, pwPoint, ite_eq_left h, ite_eq_right (by simpa [Int.even_add_one] using h)]
      push_cast; ring
    · right
      rw [pwPoint, pwPoint, ite_eq_right h, ite_eq_left (by simpa [Int.even_add_one] using h)]
      push_cast; ring
  have h6 : ‖(pwPoint m : ℂ) - w‖ ≤ 6 := (norm_pwPoint_sub_le m w).trans (by linarith)
  have h6' : ‖(pwPoint (m + 1) : ℂ) - w‖ ≤ 6 :=
    (norm_pwPoint_sub_le (m + 1) w).trans (by linarith)
  refine le_trans ?_ (add_le_add (norm_sin_sq_div_le h6) (norm_sin_sq_div_le h6'))
  rw [← add_div, ← div_div]
  gcongr
  have h := quarter_le_norm_sin_sq_add (π * ((pwPoint m : ℂ) - w)) hd
  have e : (π : ℂ) * ((pwPoint m : ℂ) - w) + π * ((pwPoint (m + 1) - pwPoint m : ℝ) : ℂ)
      = π * ((pwPoint (m + 1) : ℂ) - w) := by push_cast; ring
  rwa [e] at h

/-- Far from the real axis about `|Im w|` points give a lower bound of the sum. -/
private theorem exists_finset_of_one_le_abs_im {w : ℂ} (hw : 1 ≤ |w.im|) :
    ∃ F : Finset ℤ, 0 ∉ F ∧ Real.exp (2 * π * |w.im|) / (512 * π ^ 2 * |w.im|)
      ≤ ∑ n ∈ F, ‖pwKernel w (pwPoint n)‖ ^ 2 := by
  set η := |w.im| with hη
  set K := ⌊η⌋₊
  have hKη : (K : ℝ) ≤ η := Nat.floor_le (abs_nonneg _)
  have hηK : η / 2 ≤ K := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.le_floor (by simpa using hw)
    have h2 : η < K + 1 := Nat.lt_floor_add_one η
    linarith
  set F := (Finset.Icc (⌊w.re⌋ + 1) (⌊w.re⌋ + K + 1)).erase 0
  refine ⟨F, Finset.notMem_erase _ _, ?_⟩
  have hcard : K ≤ F.card := by
    refine le_trans ?_ Finset.pred_card_le_card_erase
    rw [Int.card_Icc]
    omega
  have hterm : ∀ n ∈ F, Real.exp (2 * π * η) / 16 / (π * (4 * η)) ^ 2
      ≤ ‖pwKernel w (pwPoint n)‖ ^ 2 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 (Finset.mem_of_mem_erase hn)
    have h1 := Int.floor_le w.re
    have h2 := Int.lt_floor_add_one w.re
    have hn1' : (⌊w.re⌋ : ℝ) + 1 ≤ n := by exact_mod_cast hn1
    have hn2' : (n : ℝ) ≤ ⌊w.re⌋ + K + 1 := by exact_mod_cast hn2
    have hnu : |(n : ℝ) - w.re| ≤ η + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : ‖(pwPoint n : ℂ) - w‖ ≤ 4 * η :=
      (norm_pwPoint_sub_le n w).trans (by rw [← hη]; linarith)
    refine le_trans ?_ (norm_sin_sq_div_le h4)
    gcongr
    refine le_trans ?_ (sinh_sq_le_norm_sin_sq _)
    have him : (π * ((pwPoint n : ℂ) - w)).im = -(π * w.im) := by simp
    have habs : Real.sinh (π * ((pwPoint n : ℂ) - w)).im ^ 2 = Real.sinh (π * η) ^ 2 := by
      rw [him, Real.sinh_neg, neg_sq, hη]
      rcases abs_cases w.im with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      rw [mul_neg, Real.sinh_neg, neg_sq]
    rw [habs]
    have hπη : 1 ≤ π * η := by nlinarith [Real.pi_gt_three]
    have h5 : Real.exp (π * η) / 4 ≤ Real.sinh (π * η) := by
      have hb : Real.exp (-(π * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have ha : 2 ≤ Real.exp (π * η) := by
        have := Real.add_one_le_exp (π * η); linarith
      rw [Real.sinh_eq]; linarith
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    rwa [div_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, ← mul_assoc,
      show (4 : ℝ) ^ 2 = 16 by norm_num] at h6
  have h := Finset.card_nsmul_le_sum F _ _ hterm
  rw [nsmul_eq_mul] at h
  refine le_trans ?_ h
  have : 0 < η := lt_of_lt_of_le one_pos hw
  have hF' : η / 2 ≤ (F.card : ℝ) := hηK.trans (by exact_mod_cast hcard)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hF' (by positivity))
  field_simp
  ring

/-- The norm of the kernel: `‖sinc (π (· - w))‖² = sinh (2π Im w) / (2π Im w)`. -/
theorem lineNormSq_pwKernel {w : ℂ} (hw : w.im ≠ 0) :
    lineNormSq (pwKernel w) = ENNReal.ofReal (Real.sinh (2 * π * w.im) / (2 * π * w.im)) := by
  have hw' : (conj w).im ≠ 0 := by simpa using hw
  rw [lineNormSq_pwKernel_eq_integral,
    integral_norm_paleyWienerKernel_sq_eq_sinh Real.pi_pos.le hw', Complex.conj_im,
    mul_neg, Real.sinh_neg, neg_div_neg_eq]

/-- For a real point the kernel has norm one. -/
theorem lineNormSq_pwKernel_ofReal (x : ℝ) : lineNormSq (pwKernel x) = 1 := by
  rw [lineNormSq_pwKernel_eq_integral, Complex.conj_ofReal,
    integral_norm_paleyWienerKernel_ofReal_sq Real.pi_pos.le, div_self Real.pi_ne_zero,
    ENNReal.ofReal_one]

/-- The constant of the normalized kernel: `c_w ^ 2 ≃ (1 + |Im w|) e^{-2π |Im w|}`. -/
theorem pwKernel_normalization :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : ℂ,
      c * ((1 + |w.im|) * Real.exp (-2 * π * |w.im|)) ≤ (lineNormSq (pwKernel w)).toReal⁻¹ ∧
      (lineNormSq (pwKernel w)).toReal⁻¹ ≤ C * ((1 + |w.im|) * Real.exp (-2 * π * |w.im|)) := by
  refine ⟨1 / 2, 4 * π, one_half_pos, fun w ↦ ?_⟩
  by_cases hw : w.im = 0
  · have h : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw])
    have h1 : lineNormSq (pwKernel w) = 1 := by
      rw [← h]; exact lineNormSq_pwKernel_ofReal _
    rw [h1, hw]
    simp only [abs_zero, add_zero, mul_zero, Real.exp_zero, mul_one, ENNReal.toReal_one, inv_one]
    constructor
    · norm_num
    · linarith [Real.pi_gt_three]
  set x := 2 * π * |w.im| with hx
  have hx0 : 0 < x := mul_pos Real.two_pi_pos (abs_pos.2 hw)
  have hval : (lineNormSq (pwKernel w)).toReal⁻¹ = x / Real.sinh x := by
    have h : Real.sinh (2 * π * w.im) / (2 * π * w.im) = Real.sinh x / x := by
      rcases abs_cases w.im with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hx, h]
      · rw [hx, h, mul_neg, Real.sinh_neg, neg_div_neg_eq]
    rw [lineNormSq_pwKernel hw, h, ENNReal.toReal_ofReal
      (div_nonneg (Real.sinh_pos_iff.2 hx0).le hx0.le), inv_div]
  have he : -2 * π * |w.im| = -x := by rw [hx]; ring
  rw [hval, he]
  obtain ⟨h1, h2⟩ := div_sinh_bounds hx0
  have hη := abs_nonneg w.im
  have hπ := Real.pi_gt_three
  have hA : 1 + |w.im| ≤ 1 + x := by rw [hx]; nlinarith
  have hB : 1 + 2 * x ≤ 4 * π * (1 + |w.im|) := by rw [hx]; nlinarith
  refine ⟨le_trans ?_ h1, h2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)
      one_half_pos.le
  · exact (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)

/-- The kernels are in the Paley–Wiener space and reproduce its values. -/
theorem pwKernel_reproducing (w : ℂ) :
    pwKernel (conj w) ∈ AnalysisToolkit.paleyWienerLp π 2 ∧
      ∀ f ∈ AnalysisToolkit.paleyWienerLp π 2,
        ∫ x : ℝ, f x * conj (pwKernel (conj w) x) = f w := by
  rw [pwKernel_eq, Complex.conj_conj]
  have hk : paleyWienerKernel π w ∈ AnalysisToolkit.paleyWienerLp π 2 := by
    rw [show paleyWienerKernel π w = _ from funext (paleyWienerKernel_def π w)]
    exact AnalysisToolkit.paleyWienerFunction_mem_paleyWienerLp Real.pi_pos.le
      (memLp_paleyWienerKernel_density π w)
  refine ⟨hk, fun f hf ↦ ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).1 hf
  exact (paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel Real.pi_pos.le hφ w).symm

/-- The measure of the example is a Carleson measure for `PW_π`. -/
theorem pwMeasure_carleson :
    ∃ C : ℝ, ∀ f ∈ AnalysisToolkit.paleyWienerLp π 2,
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂pwMeasure ≤ ENNReal.ofReal C * lineNormSq f := by
  obtain ⟨c, C, -, h⟩ := isSamplingPW_pwPointZero
  refine ⟨C, fun f hf ↦ le_trans ?_ (h f hf).2⟩
  rw [lintegral_pwMeasure]
  refine le_of_eq_of_le (tsum_congr fun n ↦ ?_)
    (tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun n ↦ ‖f (pwPointZero n)‖ₑ ^ 2)
  rw [pwPointZero_of_ne n.property]

/-- The measure of the example does not satisfy the reverse inequality. -/
theorem pwMeasure_not_reverse :
    ¬ ∃ C : ℝ, ∀ f ∈ AnalysisToolkit.paleyWienerLp π 2,
      lineNormSq f ≤ ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ 2 ∂pwMeasure := by
  rintro ⟨C, h⟩
  obtain ⟨f, hf, h0, hfv⟩ := exists_vanishing_pwPointZero 0
  have h1 : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂pwMeasure = 0 := by
    rw [lintegral_pwMeasure]
    refine tsum_eq_zero_iff.2 fun n ↦ ?_
    have h2 := hfv n n.property
    rw [pwPointZero_of_ne n.property] at h2
    simp [h2]
  have h3 := h f hf
  rw [h1, mul_zero, nonpos_iff_eq_zero] at h3
  exact h0 h3

/-- The measure of the example satisfies the reverse inequality for the normalized reproducing
kernels. -/
theorem pwMeasure_reverse_kernel :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ,
      ENNReal.ofReal δ ≤ ∫⁻ z, ‖pwNormalizedKernel w z‖ₑ ^ 2 ∂pwMeasure := by
  obtain ⟨c, C, hc, hn⟩ := pwKernel_normalization
  set δ₁ := c * Real.exp (-2 * π) * (1 / (4 * (π * 6) ^ 2))
  set δ₂ := c / (512 * π ^ 2) with hδ₂
  refine ⟨min δ₁ δ₂, lt_min (by positivity) (by positivity), fun w ↦ ?_⟩
  set N := (lineNormSq (pwKernel w)).toReal with hN
  have hN0 : 0 ≤ N⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hlow : c * ((1 + |w.im|) * Real.exp (-2 * π * |w.im|)) ≤ N⁻¹ := (hn w).1
  obtain ⟨F, hF0, hF⟩ : ∃ F : Finset ℤ, 0 ∉ F ∧
      min δ₁ δ₂ ≤ N⁻¹ * ∑ n ∈ F, ‖pwKernel w (pwPoint n)‖ ^ 2 := by
    rcases le_total |w.im| 1 with hw | hw
    · obtain ⟨F, hF0, hF⟩ := exists_finset_of_abs_im_le hw
      refine ⟨F, hF0, (min_le_left _ _).trans (mul_le_mul ?_ hF (by positivity) hN0)⟩
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hlow
      refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le
        (le_add_of_nonneg_right (abs_nonneg _)))
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.pi_pos]
    · obtain ⟨F, hF0, hF⟩ := exists_finset_of_one_le_abs_im hw
      refine ⟨F, hF0, (min_le_right _ _).trans ?_⟩
      have : 0 < |w.im| := lt_of_lt_of_le one_pos hw
      have h1 : c * (|w.im| * Real.exp (-2 * π * |w.im|)) ≤ N⁻¹ := by
        refine le_trans ?_ hlow
        gcongr
        linarith
      refine le_trans (le_of_eq ?_) (mul_le_mul h1 hF (by positivity) hN0)
      rw [hδ₂, neg_mul, neg_mul, Real.exp_neg]
      field_simp
  have hterm (z : ℂ) : ‖pwNormalizedKernel w z‖ₑ ^ 2
      = ENNReal.ofReal (N⁻¹ * ‖pwKernel w z‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), pwNormalizedKernel, ← hN, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt ENNReal.toReal_nonneg, div_eq_inv_mul]
  rw [lintegral_pwMeasure]
  refine le_trans ?_ (sum_le_tsum (F.subtype (· ≠ 0)))
  rw [Finset.sum_subtype_of_mem (fun n : ℤ ↦ ‖pwNormalizedKernel w (pwPoint n)‖ₑ ^ 2)
    (fun n hn ↦ ne_of_mem_of_not_mem hn hF0)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hN0 (sq_nonneg _)), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal hF

end ReverseCarleson

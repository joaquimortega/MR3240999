/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Hardy.Norm
public import AnalysisToolkit.Complex.Polar

/-!
# The balayage argument

The estimates of the functions `φ_h` (`balayage`) and the implication (2) ⟹ (3) of Theorem 2.1.

## Implementation notes

* The paper states the uniform bound of `φ_h` only on the closed arc; it is needed, and proved here,
  in the whole closed disc, where `μ` lives (NOTEBOOK).
* The proof of the paper gives `μ (closure I) ≳ |I|`; for arcs that are not closed,
  `exists_le_window` applies it to the closed arc with the same centre and half the length
  (NOTEBOOK).
* `exists_le_window` uses the upper limit of `φ_h` (reverse Fatou) instead of dominated convergence,
  so the existence of `lim φ_h` on the closed arc is not needed.
* SIMPLIFICATION: in `le_balayage` the set of angles `|θ - θ₀| ≤ t` inside the arc has length at
  least `t` (not only `t / 2`), which gives the constant `2 ^ (-p - 1)`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {p : ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]

/-! ### Polar coordinates on the windows -/

private lemma norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

private lemma norm_ofReal_mul_circlePoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * circlePoint θ‖ = r := by
  rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_of_nonneg hr]

/-- An arc is a Borel set. -/
private lemma measurableSet_of_arc {I : Set ℂ} {a b : ℝ}
    (h₁ : circlePoint '' Ioo a b ⊆ I) (h₂ : I ⊆ circlePoint '' Icc a b) : MeasurableSet I := by
  set F : Set ℂ := {circlePoint a, circlePoint b} with hF
  set K := circlePoint '' Icc a b with hK
  have hI : I = K \ F ∪ I ∩ F := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset ?_ inter_subset_left)
    · by_cases hzF : z ∈ F
      · exact Or.inr ⟨hz, hzF⟩
      · exact Or.inl ⟨h₂ hz, hzF⟩
    · rintro z ⟨⟨θ, hθ, rfl⟩, hzF⟩
      refine h₁ ⟨θ, ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩, rfl⟩
      · rintro rfl
        exact hzF (Or.inl rfl)
      · rintro rfl
        exact hzF (Or.inr rfl)
  rw [hI]
  have hKm : MeasurableSet K := (isCompact_Icc.image continuous_circlePoint).measurableSet
  have hFf : F.Finite := by simp [hF]
  exact (hKm.diff hFf.measurableSet).union (hFf.subset inter_subset_right).measurableSet

private lemma measurableSet_window {I : Set ℂ} (hI : MeasurableSet I) (h : ℝ) :
    MeasurableSet (window I h) := by
  have hm : Measurable fun z : ℂ ↦ z / (‖z‖ : ℂ) := by fun_prop
  exact (measurableSet_le measurable_const measurable_norm).inter
    ((measurableSet_le measurable_norm measurable_const).inter (hm hI))

/-- The angular integral of a `2π`-periodic function restricted to an arc. -/
private lemma setLIntegral_circle_arc {I : Set ℂ} {a b : ℝ} (hb : b ≤ a + 2 * π)
    (h₁ : circlePoint '' Ioo a b ⊆ I) (h₂ : I ⊆ circlePoint '' Icc a b)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ θ in Ioc 0 (2 * π), I.indicator g (circlePoint θ) =
      ∫⁻ θ in Ioo a b, g (circlePoint θ) := by
  have hper : Function.Periodic (fun θ ↦ I.indicator g (circlePoint θ)) (2 * π) := by
    intro θ
    have : circlePoint (θ + 2 * π) = circlePoint θ := by
      unfold circlePoint
      push_cast
      rw [add_mul]
      exact Complex.exp_periodic _
    simp only [this]
  have key := (isAddFundamentalDomain_Ioc Real.two_pi_pos 0).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos a)
    (fun θ ↦ I.indicator g (circlePoint θ)) hper.map_vadd_zmultiples
  rw [zero_add] at key
  rw [key, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ θ : ℝ, θ ≠ b ∧ θ ≠ a + 2 * π := by
    filter_upwards [Measure.ae_ne volume b, Measure.ae_ne volume (a + 2 * π)] with θ h h'
    exact ⟨h, h'⟩
  filter_upwards [hne] with θ hθ
  by_cases h : θ ∈ Ioo a b
  · have h' : θ ∈ Ioc a (a + 2 * π) := ⟨h.1, h.2.le.trans hb⟩
    rw [indicator_of_mem h', indicator_of_mem h, indicator_of_mem (h₁ (mem_image_of_mem _ h))]
  rw [indicator_of_notMem h]
  by_cases h' : θ ∈ Ioc a (a + 2 * π)
  swap
  · rw [indicator_of_notMem h']
  rw [indicator_of_mem h', indicator_of_notMem]
  intro hmem
  obtain ⟨θ', hθ', he⟩ := h₂ hmem
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hn' : θ' = θ + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hbθ : b < θ := by
    rcases lt_trichotomy b θ with h3 | h3 | h3
    · exact h3
    · exact absurd h3.symm hθ.1
    · exact absurd ⟨h'.1, h3⟩ h
  have hθ2 : θ < a + 2 * π := h'.2.lt_of_ne hθ.2
  have h2 := Real.two_pi_pos
  have hn0 : (n : ℝ) < 0 := by
    have : (n : ℝ) * (2 * π) < 0 := by linarith [hθ'.2]
    exact neg_of_mul_neg_left this h2.le
  have hn1 : (-1 : ℝ) < n := by
    have : (-1 : ℝ) * (2 * π) < n * (2 * π) := by linarith [hθ'.1]
    exact lt_of_mul_lt_mul_right this h2.le
  have e0 : n < 0 := by exact_mod_cast hn0
  have e1 : -1 < n := by exact_mod_cast hn1
  lia

/-- Integration in polar coordinates on a window. -/
private lemma setLIntegral_window {I : Set ℂ} {a b h : ℝ} (hb : b ≤ a + 2 * π)
    (h₁ : circlePoint '' Ioo a b ⊆ I) (h₂ : I ⊆ circlePoint '' Icc a b) (hh : h ≤ 1)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in window I h, g w = ∫⁻ r in Ioo (1 - h) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo a b, g (r * circlePoint θ) := by
  have hW := measurableSet_window (measurableSet_of_arc h₁ h₂) h
  rw [← lintegral_indicator hW,
    AnalysisToolkit.lintegral_eq_lintegral_circleMap 0 (hg.indicator hW),
    setLIntegral_congr Ioo_ae_eq_Icc, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr0
  by_cases hr : 0 < r
  swap
  · have : r ∉ Icc (1 - h) 1 := fun hm ↦ hr (lt_of_le_of_ne (by linarith [hm.1]) hr0.symm)
    rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), indicator_of_notMem this]
  rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
  have hmap (θ : ℝ) : circleMap 0 r θ = r * circlePoint θ := by
    simp [circleMap, circlePoint]
  have hdiv (θ : ℝ) : (r : ℂ) * circlePoint θ / (‖(r : ℂ) * circlePoint θ‖ : ℂ) =
      circlePoint θ := by
    rw [norm_ofReal_mul_circlePoint hr.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hmem (θ : ℝ) : (r : ℂ) * circlePoint θ ∈ window I h ↔
      r ∈ Icc (1 - h) 1 ∧ circlePoint θ ∈ I := by
    simp only [window, mem_ofPred_eq, hdiv]
    simp only [norm_ofReal_mul_circlePoint hr.le, mem_Icc, and_assoc]
  by_cases hrI : r ∈ Icc (1 - h) 1
  · rw [indicator_of_mem hrI]
    congr 1
    rw [← setLIntegral_circle_arc hb h₁ h₂ fun ζ ↦ g (r * ζ)]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : circlePoint θ ∈ I
    · rw [hmap, indicator_of_mem ((hmem θ).2 ⟨hrI, hθ⟩), indicator_of_mem hθ]
    · rw [hmap, indicator_of_notMem (mt (fun hm ↦ ((hmem θ).1 hm).2) hθ),
        indicator_of_notMem hθ]
  · have : ∀ θ, (window I h).indicator g (circleMap 0 r θ) = 0 := fun θ ↦ by
      rw [hmap, indicator_of_notMem (mt (fun hm ↦ ((hmem θ).1 hm).1) hrI)]
    simp [indicator_of_notMem hrI, this]

/-- The radial factor of the area of a window. -/
private lemma le_setLIntegral_radius {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    ENNReal.ofReal (h / 2) ≤ ∫⁻ r in Ioo (1 - h) 1, ENNReal.ofReal r := by
  have hint : IntegrableOn (fun r : ℝ ↦ r) (Ioo (1 - h) 1) :=
    (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  swap
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact le_trans (by linarith : (0 : ℝ) ≤ 1 - h) hr.1.le
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    integral_id]
  nlinarith

/-- The lower bound `ℓh / 2` for the area of a window. -/
private lemma le_volume_window {I : Set ℂ} {a b h : ℝ} (hb : b ≤ a + 2 * π)
    (h₁ : circlePoint '' Ioo a b ⊆ I) (h₂ : I ⊆ circlePoint '' Icc a b) (h0 : 0 < h)
    (h1 : h ≤ 1) : ENNReal.ofReal (h / 2) * ENNReal.ofReal (b - a) ≤ volume (window I h) := by
  rw [← setLIntegral_one, setLIntegral_window hb h₁ h₂ h1 measurable_const]
  simp only [setLIntegral_one, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact le_setLIntegral_radius h0 h1

/-- The upper bound `ℓh` for the area of a window. -/
private lemma volume_window_le {I : Set ℂ} {a b h : ℝ} (hb : b ≤ a + 2 * π)
    (h₁ : circlePoint '' Ioo a b ⊆ I) (h₂ : I ⊆ circlePoint '' Icc a b) (h1 : h ≤ 1) :
    volume (window I h) ≤ ENNReal.ofReal (b - a) * ENNReal.ofReal h := by
  rw [← setLIntegral_one, setLIntegral_window hb h₁ h₂ h1 measurable_const]
  simp only [setLIntegral_one, Real.volume_Ioo]
  calc ∫⁻ r in Ioo (1 - h) 1, ENNReal.ofReal r * ENNReal.ofReal (b - a)
      ≤ ∫⁻ _ in Ioo (1 - h) 1, ENNReal.ofReal (b - a) :=
        setLIntegral_mono measurable_const fun r hr ↦
          mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hr.2.le)
    _ = ENNReal.ofReal (b - a) * ENNReal.ofReal h := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_sub_cancel]

/-! ### The norm of the reproducing kernel -/

/-- The norm of a reproducing kernel of a point of the disc is positive and finite. -/
theorem hardyNorm_szegoKernel_pos_lt_top (hp : 1 < p) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < hardyNorm p (szegoKernel w) ∧ hardyNorm p (szegoKernel w) < ∞ := by
  have hw' : 0 < 1 - ‖w‖ := by
    rw [mem_ball_zero_iff] at hw
    linarith
  have h0 : 0 < hardyNormPow p (szegoKernel w) := by
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 ?_) (le_hardyNormPow_szegoKernel hp hw)
    have := Real.rpow_pos_of_pos hw' (1 - p)
    positivity
  have h1 : hardyNormPow p (szegoKernel w) < ∞ :=
    (hardyNormPow_szegoKernel_le hp hw).trans_lt ENNReal.ofReal_lt_top
  have hp' : 0 ≤ 1 / p := by positivity
  exact ⟨ENNReal.rpow_pos h0 h1.ne, ENNReal.rpow_lt_top_of_nonneg hp' h1.ne⟩

/-- The pointwise estimate of the normalized kernel by the integrand of the balayage. -/
private lemma enorm_normalizedKernel_rpow_le (hp : 1 < p) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (z : ℂ) :
    ‖normalizedKernel p w z‖ₑ ^ p ≤ ENNReal.ofReal (2 ^ p * π) *
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * z‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hr : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hr' : 0 < 1 - ‖w‖ := by linarith
  set N := (hardyNorm p (szegoKernel w)).toReal with hN
  have hN0 : 0 < N := ENNReal.toReal_pos (hardyNorm_szegoKernel_pos_lt_top hp hw).1.ne'
    (hardyNorm_szegoKernel_pos_lt_top hp hw).2.ne
  have hNp : (2 ^ p * π)⁻¹ * (1 - ‖w‖) ^ (1 - p) ≤ N ^ p := by
    have h1 : hardyNormPow p (szegoKernel w) ≠ ∞ :=
      ((hardyNormPow_szegoKernel_le hp hw).trans_lt ENNReal.ofReal_lt_top).ne
    have : N ^ p = (hardyNormPow p (szegoKernel w)).toReal := by
      rw [hN, hardyNorm, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [this]
    exact (ENNReal.ofReal_le_iff_le_toReal h1).1 (le_hardyNormPow_szegoKernel hp hw)
  set X := ‖1 - conj w * z‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have hK : ‖normalizedKernel p w z‖ = X⁻¹ / N := by
    rw [normalizedKernel, norm_div, szegoKernel, norm_inv, ← hN, ← hX,
      Complex.norm_of_nonneg hN0.le]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hK, Real.div_rpow (inv_nonneg.2 hX0) hN0.le, Real.inv_rpow hX0]
  have hpow : (1 - ‖w‖) ^ (1 - p) = ((1 - ‖w‖) ^ (p - 1))⁻¹ := by
    rw [← Real.rpow_neg hr'.le, neg_sub]
  have hAB : (1 - ‖w‖) ^ (p - 1) ≤ (1 - ‖w‖ ^ 2) ^ (p - 1) :=
    Real.rpow_le_rpow hr'.le (by nlinarith [norm_nonneg w]) (by linarith)
  have hinv : (N ^ p)⁻¹ ≤ 2 ^ p * π * (1 - ‖w‖) ^ (p - 1) := by
    have h2 : 0 < (2 ^ p * π)⁻¹ * (1 - ‖w‖) ^ (1 - p) := by
      have := Real.rpow_pos_of_pos hr' (1 - p)
      positivity
    have := inv_anti₀ h2 hNp
    rwa [mul_inv, inv_inv, hpow, inv_inv] at this
  have hXp : 0 ≤ (X ^ p)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hX0 _)
  calc (X ^ p)⁻¹ / N ^ p = (X ^ p)⁻¹ * (N ^ p)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (X ^ p)⁻¹ * (2 ^ p * π * (1 - ‖w‖ ^ 2) ^ (p - 1)) := by
      refine mul_le_mul_of_nonneg_left (hinv.trans ?_) hXp
      exact mul_le_mul_of_nonneg_left hAB (by positivity)
    _ = 2 ^ p * π * ((1 - ‖w‖ ^ 2) ^ (p - 1) / X ^ p) := by ring

/-! ### The functions `φ_h` -/

private lemma measurable_balayage_integrand (p : ℝ) :
    Measurable fun x : ℂ × ℂ ↦
      ENNReal.ofReal ((1 - ‖x.1‖ ^ 2) ^ (p - 1) / ‖1 - conj x.1 * x.2‖ ^ p) := by
  have : Measurable fun x : ℂ × ℂ ↦ conj x.1 :=
    (Complex.continuous_conj.comp continuous_fst).measurable
  fun_prop

private lemma measurable_balayage_integrand_left (p : ℝ) (z : ℂ) :
    Measurable fun w : ℂ ↦
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * z‖ ^ p) := by
  have : Measurable fun w : ℂ ↦ conj w := Complex.continuous_conj.measurable
  fun_prop

private lemma measurable_balayage (p : ℝ) (I : Set ℂ) (h : ℝ) :
    Measurable (balayage p I h) :=
  ((measurable_balayage_integrand p).lintegral_prod_left'
    (μ := volume.restrict (window I h))).const_mul _

/-- The functions `φ_h` are bounded on the closed disc, uniformly in `h` and in the arc. -/
theorem balayage_le (hp : 1 < p) :
    ∃ C : ℝ, ∀ I ℓ, IsArc I ℓ → ∀ h ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1,
      balayage p I h z ≤ ENNReal.ofReal C := by
  refine ⟨2 ^ (p - 1) * (2 * π * (p / (p - 1))), fun I ℓ hI h hh z hz ↦ ?_⟩
  obtain ⟨a, b, -, hb, -, h₁, h₂⟩ := hI
  rw [mem_closedBall_zero_iff] at hz
  have hp1 : 0 < p - 1 := by linarith
  set B := 2 ^ (p - 1) * (2 * π * (p / (p - 1))) with hB
  have hm := measurable_balayage_integrand_left p z
  have key : ∫⁻ w in window I h,
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * z‖ ^ p) ≤
        ENNReal.ofReal h * ENNReal.ofReal B := by
    rw [setLIntegral_window hb h₁ h₂ hh.2.le hm]
    have hbound : ∀ r ∈ Ioo (1 - h) 1, ENNReal.ofReal r * ∫⁻ θ in Ioo a b,
        ENNReal.ofReal ((1 - ‖(r : ℂ) * circlePoint θ‖ ^ 2) ^ (p - 1) /
          ‖1 - conj ((r : ℂ) * circlePoint θ) * z‖ ^ p) ≤ ENNReal.ofReal B := by
      intro r hr
      have hr0 : 0 ≤ r := by linarith [hr.1, hh.2]
      have hr1 : 0 < 1 - r := by linarith [hr.2]
      have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
      have hsq : (1 - r ^ 2) ^ (p - 1) ≤ 2 ^ (p - 1) * (1 - r) ^ (p - 1) := by
        rw [← Real.mul_rpow zero_le_two hr1.le]
        exact Real.rpow_le_rpow hr2 (by nlinarith) hp1.le
      have heq : ∀ θ, ENNReal.ofReal ((1 - ‖(r : ℂ) * circlePoint θ‖ ^ 2) ^ (p - 1) /
          ‖1 - conj ((r : ℂ) * circlePoint θ) * z‖ ^ p) =
          ENNReal.ofReal ((1 - r ^ 2) ^ (p - 1)) *
            ENNReal.ofReal (1 / ‖1 - conj ((r : ℂ) * circlePoint θ) * z‖ ^ p) := by
        intro θ
        rw [norm_ofReal_mul_circlePoint hr0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr2 _),
          mul_one_div]
      rw [lintegral_congr heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hr.2.le)).trans ?_
      refine (mul_le_mul' le_rfl (lintegral_kernel_le hp ⟨hr0, hr.2⟩ hz hb)).trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr2 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcancel : (1 - r) ^ (p - 1) * (1 - r) ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hr1, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      have hC : 0 ≤ 2 * π * (p / (p - 1)) := by positivity
      calc (1 - r ^ 2) ^ (p - 1) * (2 * π * (p / (p - 1)) * (1 - r) ^ (1 - p))
          ≤ 2 ^ (p - 1) * (1 - r) ^ (p - 1) *
              (2 * π * (p / (p - 1)) * (1 - r) ^ (1 - p)) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg hC (Real.rpow_nonneg hr1.le _))
        _ = B * ((1 - r) ^ (p - 1) * (1 - r) ^ (1 - p)) := by
            rw [hB]
            ring
        _ = B := by rw [hcancel, mul_one]
    refine (setLIntegral_mono measurable_const hbound).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioo, sub_sub_cancel, mul_comm]
  unfold balayage
  refine (mul_le_mul' le_rfl key).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hh.1).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- The functions `φ_h` tend to zero at the points of the closed disc outside the closed arc. -/
theorem tendsto_balayage_zero (hp : 1 < p) {I : Set ℂ} {ℓ : ℝ} (hI : IsArc I ℓ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hzI : z ∉ closure I) :
    Tendsto (fun h ↦ balayage p I h z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, b, hab, hb, -, h₁, h₂⟩ := hI
  rw [mem_closedBall_zero_iff] at hz
  have hp1 : 0 < p - 1 := by linarith
  have hsub : closure I ⊆ circlePoint '' Icc a b :=
    closure_minimal h₂ (isCompact_Icc.image continuous_circlePoint).isClosed
  have hK : IsCompact (closure I) :=
    (isCompact_Icc.image continuous_circlePoint).of_isClosed_subset isClosed_closure hsub
  have hne : (closure I).Nonempty :=
    (((nonempty_Ioo.2 hab).image circlePoint).mono h₁).closure
  have hcont : Continuous fun ζ : ℂ ↦ ‖1 - conj ζ * z‖ := by fun_prop
  obtain ⟨ζ₀, hζ₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < ‖1 - conj ζ₀ * z‖ := by
    refine norm_pos_iff.2 fun h0 ↦ hzI ?_
    obtain ⟨θ, -, hθ⟩ := hsub hζ₀
    have hn : ‖ζ₀‖ = 1 := by rw [← hθ, norm_circlePoint]
    have hmul : ζ₀ * conj ζ₀ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      simp
    have hz' : z = ζ₀ := by
      linear_combination (-ζ₀) * h0 - z * hmul
    exact hz' ▸ hζ₀
  set δ := ‖1 - conj ζ₀ * z‖ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set g : ℝ → ℝ≥0∞ := fun h ↦ ENNReal.ofReal ((2 * h) ^ (p - 1) / δ ^ p * (b - a)) with hg
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ (2 * h) ^ (p - 1) / δ ^ p * (b - a) :=
      (((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hp1.le).div_const
        _).mul_const _
    have := ENNReal.tendsto_ofReal ((hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    simpa [Real.zero_rpow hp1.ne'] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg0
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ0 one_pos)] with h hh
  have h0 : 0 < h := hh.1
  have hhδ : h < δ := hh.2.trans_le (min_le_left _ _)
  have hh1 : h < 1 := hh.2.trans_le (min_le_right _ _)
  have hpt : ∀ w ∈ window I h,
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * z‖ ^ p) ≤
        ENNReal.ofReal ((2 * h) ^ (p - 1) / δ ^ p) := by
    rintro w ⟨hw1, hw2, hwI⟩
    have hw0 : 0 < ‖w‖ := by linarith
    set ζ := w / (‖w‖ : ℂ) with hζ
    have hwζ : w = (‖w‖ : ℂ) * ζ := by
      rw [hζ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hw0.ne')]
    have hζn : ‖ζ‖ = 1 := by
      rw [hζ, norm_div, Complex.norm_of_nonneg hw0.le, div_self hw0.ne']
    have hdist : ‖ζ - w‖ ≤ h := by
      have : ζ - w = ((1 - ‖w‖ : ℝ) : ℂ) * ζ := by
        conv_lhs => arg 2; rw [hwζ]
        push_cast
        ring
      rw [this, norm_mul, hζn, mul_one, Complex.norm_of_nonneg (by linarith)]
      linarith
    have h2δ : 2 * δ ≤ ‖1 - conj ζ * z‖ := by
      have : ‖1 - conj ζ₀ * z‖ ≤ ‖1 - conj ζ * z‖ := hmin (subset_closure hwI)
      linarith
    have hlow : δ ≤ ‖1 - conj w * z‖ := by
      have htri := norm_sub_norm_le (1 - conj ζ * z) (1 - conj w * z)
      have he : (1 - conj ζ * z) - (1 - conj w * z) = -(conj (ζ - w) * z) := by
        rw [map_sub]
        ring
      rw [he, norm_neg, norm_mul, Complex.norm_conj] at htri
      have : ‖ζ - w‖ * ‖z‖ ≤ h := (mul_le_of_le_one_right (norm_nonneg _) hz).trans hdist
      linarith
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith
    refine div_le_div₀ (Real.rpow_nonneg (by linarith) _) ?_ (Real.rpow_pos_of_pos hδ0 _)
      (Real.rpow_le_rpow hδ0.le hlow (by linarith))
    exact Real.rpow_le_rpow hsq (by nlinarith) hp1.le
  unfold balayage
  have hbound : ∫⁻ w in window I h,
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * z‖ ^ p) ≤
        ENNReal.ofReal ((2 * h) ^ (p - 1) / δ ^ p) * volume (window I h) :=
    (setLIntegral_mono measurable_const hpt).trans_eq (setLIntegral_const _ _)
  refine (mul_le_mul' le_rfl (hbound.trans
    (mul_le_mul' le_rfl (volume_window_le hb h₁ h₂ hh1.le)))).trans_eq ?_
  have hA : 0 ≤ (2 * h) ^ (p - 1) / δ ^ p :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hδ0.le _)
  have hcancel : (ENNReal.ofReal h)⁻¹ * ENNReal.ofReal h = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top
  rw [hg]
  dsimp only
  rw [ENNReal.ofReal_mul hA]
  calc _ = ((ENNReal.ofReal h)⁻¹ * ENNReal.ofReal h) *
        (ENNReal.ofReal ((2 * h) ^ (p - 1) / δ ^ p) * ENNReal.ofReal (b - a)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- The functions `φ_h` are bounded below on the closed arc. -/
theorem le_balayage (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ I ℓ, IsArc I ℓ → ∀ h, 0 < h → h ≤ ℓ → h ≤ 1 → ∀ z ∈ closure I,
      ENNReal.ofReal c ≤ balayage p I h z := by
  refine ⟨(2 ^ (p + 1))⁻¹, by positivity, fun I ℓ hI h h0 hℓ h1 z hz ↦ ?_⟩
  obtain ⟨a, b, -, hb, hba, h₁, h₂⟩ := hI
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨θ₀, hθ₀, rfl⟩ :=
    closure_minimal h₂ (isCompact_Icc.image continuous_circlePoint).isClosed hz
  have hm := measurable_balayage_integrand_left p (circlePoint θ₀)
  have key : ENNReal.ofReal (h / 2) * ENNReal.ofReal ((2 ^ p)⁻¹) ≤ ∫⁻ w in window I h,
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * circlePoint θ₀‖ ^ p) := by
    rw [setLIntegral_window hb h₁ h₂ h1 hm]
    refine (mul_le_mul' (le_setLIntegral_radius h0 h1) le_rfl).trans ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine mul_le_mul' le_rfl ?_
    have hr0 : 0 ≤ r := by linarith [hr.1]
    set t := 1 - r with ht
    have ht0 : 0 < t := by linarith [hr.2]
    have htℓ : t ≤ b - a := by linarith [hr.1]
    set J := Ioo (max a (θ₀ - t)) (min b (θ₀ + t)) with hJ
    have hJsub : J ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hlen : t ≤ min b (θ₀ + t) - max a (θ₀ - t) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      refine max_le (le_sub_iff_add_le.2 (le_min ?_ ?_)) (le_sub_iff_add_le.2 (le_min ?_ ?_))
      all_goals linarith [hθ₀.1, hθ₀.2]
    have hpt : ∀ θ ∈ J, ENNReal.ofReal ((2 ^ p)⁻¹ / t) ≤
        ENNReal.ofReal ((1 - ‖(r : ℂ) * circlePoint θ‖ ^ 2) ^ (p - 1) /
          ‖1 - conj ((r : ℂ) * circlePoint θ) * circlePoint θ₀‖ ^ p) := by
      intro θ hθ
      have hθθ : |θ₀ - θ| ≤ t := by
        rw [abs_le]
        constructor
        · linarith [hθ.2.trans_le (min_le_right _ _)]
        · linarith [(le_max_right _ _).trans_lt hθ.1]
      have hprod : conj ((r : ℂ) * circlePoint θ) * circlePoint θ₀ =
          r * circlePoint (θ₀ - θ) := by
        rw [map_mul, Complex.conj_ofReal, mul_assoc]
        congr 1
        simp only [circlePoint, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        congr 1
        push_cast
        ring
      have hup : ‖1 - conj ((r : ℂ) * circlePoint θ) * circlePoint θ₀‖ ≤ 2 * t := by
        have he : 1 - (r : ℂ) * circlePoint (θ₀ - θ) =
            -(circlePoint (θ₀ - θ) - 1) + (t : ℂ) * circlePoint (θ₀ - θ) := by
          rw [ht]
          push_cast
          ring
        rw [hprod, he]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_ofReal_mul_circlePoint ht0.le, two_mul]
        refine add_le_add ?_ le_rfl
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ₀ - θ)
        rw [mul_comm, Real.norm_eq_abs] at this
        exact this.trans hθθ
      have hlow : 0 < ‖1 - conj ((r : ℂ) * circlePoint θ) * circlePoint θ₀‖ := by
        refine norm_pos_iff.2 fun h' ↦ ?_
        rw [hprod, sub_eq_zero] at h'
        have := congrArg norm h'
        rw [norm_one, norm_ofReal_mul_circlePoint hr0] at this
        linarith [hr.2]
      rw [norm_ofReal_mul_circlePoint hr0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : t ≤ 1 - r ^ 2 := by nlinarith [hr.2]
      have heq : (2 ^ p)⁻¹ / t = t ^ (p - 1) / (2 * t) ^ p := by
        rw [Real.mul_rpow zero_le_two ht0.le, Real.rpow_sub_one ht0.ne']
        have := (Real.rpow_pos_of_pos ht0 p).ne'
        field_simp
      rw [heq]
      exact div_le_div₀ (Real.rpow_nonneg (ht0.le.trans hsq) _)
        (Real.rpow_le_rpow ht0.le hsq hp1.le) (Real.rpow_pos_of_pos hlow _)
        (Real.rpow_le_rpow hlow.le hup hp0.le)
    calc ENNReal.ofReal ((2 ^ p)⁻¹)
        = ENNReal.ofReal ((2 ^ p)⁻¹ / t) * ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ ht0.ne']
      _ ≤ ENNReal.ofReal ((2 ^ p)⁻¹ / t) * volume J := by
          rw [hJ, Real.volume_Ioo]
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = ∫⁻ _ in J, ENNReal.ofReal ((2 ^ p)⁻¹ / t) := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hpt
      _ ≤ _ := lintegral_mono_set hJsub
  unfold balayage
  refine le_trans ?_ (mul_le_mul' le_rfl key)
  have hcancel : (ENNReal.ofReal h)⁻¹ * ENNReal.ofReal h = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top
  have heq : ENNReal.ofReal (h / 2) * ENNReal.ofReal ((2 ^ p)⁻¹) =
      ENNReal.ofReal h * ENNReal.ofReal ((2 ^ (p + 1))⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h0.le,
      Real.rpow_add_one two_ne_zero, mul_inv]
    congr 1
    ring
  rw [heq, ← mul_assoc, hcancel, one_mul]

/-- **The inequality (2.1)**: the lower bound for the kernels, integrated over a window. -/
theorem le_lintegral_balayage (hp : 1 < p) {C : ℝ} (hC : 0 < C)
    (h : ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal C ≤ ∫⁻ z, ‖normalizedKernel p w z‖ₑ ^ p ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ I ℓ, IsArc I ℓ → ∀ h ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c * ℓ) ≤ ∫⁻ z, balayage p I h z ∂μ := by
  refine ⟨C / (2 ^ (p + 1) * π), by positivity, fun I ℓ hI t ht ↦ ?_⟩
  obtain ⟨a, b, -, hb, hba, h₁, h₂⟩ := hI
  have hW := measurableSet_window (measurableSet_of_arc h₁ h₂) t
  set f : ℂ → ℂ → ℝ≥0∞ := fun w z ↦
    ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * z‖ ^ p)
  have hfm : Measurable (Function.uncurry f) := measurable_balayage_integrand p
  set A := ENNReal.ofReal (2 ^ p * π) with hA
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht.1).ne'
  have hφ (z : ℂ) : ∫⁻ w in window I t, f w z = ENNReal.ofReal t * balayage p I t z := by
    rw [balayage, ← mul_assoc, ENNReal.mul_inv_cancel ht0 ENNReal.ofReal_ne_top, one_mul]
  have key : ENNReal.ofReal C * volume (window I t) ≤
      A * (ENNReal.ofReal t * ∫⁻ z, balayage p I t z ∂μ) := by
    calc ENNReal.ofReal C * volume (window I t)
        = ∫⁻ _ in window I t, ENNReal.ofReal C := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in window I t, A * ∫⁻ z, f w z ∂μ := by
          refine lintegral_mono_ae ?_
          have hsph : ∀ᵐ w : ℂ, w ∉ sphere (0 : ℂ) 1 :=
            measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 1)
          filter_upwards [ae_restrict_mem hW, ae_restrict_of_ae hsph] with w hw hw'
          have hwb : w ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]
            exact hw.2.1.lt_of_ne fun he ↦ hw' (mem_sphere_zero_iff_norm.2 he)
          refine (h w hwb).trans ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun z ↦ enorm_normalizedKernel_rpow_le hp hwb z
      _ = A * ∫⁻ z, ∫⁻ w in window I t, f w z ∂volume ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hfm.aemeasurable]
      _ = A * (ENNReal.ofReal t * ∫⁻ z, balayage p I t z ∂μ) := by
          rw [lintegral_congr hφ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have harea := le_volume_window hb h₁ h₂ ht.1 ht.2.le
  rw [hba] at harea
  have hfin := (mul_le_mul' le_rfl harea).trans key
  have hsplit : ENNReal.ofReal C * (ENNReal.ofReal (t / 2) * ENNReal.ofReal ℓ) =
      (A * ENNReal.ofReal t) * ENNReal.ofReal (C / (2 ^ (p + 1) * π) * ℓ) := by
    have ht' := ht.1.le
    rw [hA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_add_one two_ne_zero]
    congr 1
    field_simp
  rw [hsplit, ← mul_assoc A] at hfin
  have hA0 : A * ENNReal.ofReal t ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' ht0
  exact (ENNReal.mul_le_mul_iff_right hA0
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 hfin

/-- **Theorem 2.1, (2) ⟹ (3).** -/
theorem exists_le_window (hp : 1 < p) (hμ : μ (closedBall 0 1)ᶜ = 0) {C : ℝ} (hC : 0 < C)
    (h : ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal C ≤ ∫⁻ z, ‖normalizedKernel p w z‖ₑ ^ p ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ I ℓ, IsArc I ℓ → ENNReal.ofReal (c * ℓ) ≤ μ (window I ℓ) := by
  obtain ⟨c, hc, hlow⟩ := le_lintegral_balayage (μ := μ) hp hC h
  obtain ⟨B, hB⟩ := balayage_le hp
  set B' := max B 1
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨c / (2 * B'), by positivity, fun I ℓ hI ↦ ?_⟩
  obtain ⟨a, b, hab, hb, hba, h₁, -⟩ := hI
  set J := circlePoint '' Icc (a + ℓ / 4) (b - ℓ / 4)
  have hℓ : 0 < ℓ := by linarith
  have hJarc : IsArc J (ℓ / 2) :=
    ⟨a + ℓ / 4, b - ℓ / 4, by linarith, by linarith, by linarith,
      image_mono Ioo_subset_Icc_self, Subset.rfl⟩
  have hJI : J ⊆ I :=
    (image_mono (Icc_subset_Ioo (by linarith) (by linarith))).trans h₁
  have hJclosed : IsClosed J := (isCompact_Icc.image continuous_circlePoint).isClosed
  have hJwin : J ⊆ window I ℓ := by
    intro z hz
    have hzI := hJI hz
    obtain ⟨θ, -, rfl⟩ := hz
    refine ⟨?_, (norm_circlePoint θ).le, ?_⟩
    · rw [norm_circlePoint]
      linarith
    · rwa [norm_circlePoint, Complex.ofReal_one, div_one]
  set u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) with hu
  have humem (n : ℕ) : u n ∈ Ioo (0 : ℝ) 1 := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨by positivity, ?_⟩
    rw [hu]
    dsimp only
    rw [div_lt_one (by positivity)]
    linarith
  have hu0 : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (humem n).1⟩
    exact Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hae : ∀ᵐ z ∂μ, z ∈ closedBall (0 : ℂ) 1 := mem_ae_iff.2 hμ
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, balayage p J (u n) z ≤ ENNReal.ofReal B' := by
    filter_upwards [hae] with z hz
    exact (hB J _ hJarc _ (humem n) z hz).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have h1 : ENNReal.ofReal (c * (ℓ / 2)) ≤
      limsup (fun n ↦ ∫⁻ z, balayage p J (u n) z ∂μ) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ hlow J _ hJarc _ (humem n))
  have h2 : limsup (fun n ↦ ∫⁻ z, balayage p J (u n) z ∂μ) atTop ≤
      ∫⁻ z, limsup (fun n ↦ balayage p J (u n) z) atTop ∂μ := by
    refine limsup_lintegral_le (fun _ ↦ ENNReal.ofReal B')
      (fun n ↦ measurable_balayage p J (u n)) hbound ?_
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h3 : ∫⁻ z, limsup (fun n ↦ balayage p J (u n) z) atTop ∂μ ≤
      ENNReal.ofReal B' * μ J := by
    rw [← lintegral_indicator_const hJclosed.measurableSet]
    refine lintegral_mono_ae ?_
    filter_upwards [hae, ae_all_iff.2 hbound] with z hz hzb
    by_cases hzJ : z ∈ J
    · rw [indicator_of_mem hzJ]
      exact limsup_le_of_le (h := Eventually.of_forall hzb)
    · have hz' : z ∉ closure J := by rwa [hJclosed.closure_eq]
      have := (tendsto_balayage_zero hp hJarc hz hz').comp hu0
      exact this.limsup_eq.le.trans zero_le
  have h4 := (h1.trans (h2.trans h3)).trans (mul_le_mul' le_rfl (measure_mono hJwin))
  have hsplit : ENNReal.ofReal (c * (ℓ / 2)) =
      ENNReal.ofReal B' * ENNReal.ofReal (c / (2 * B') * ℓ) := by
    rw [← ENNReal.ofReal_mul hB'0.le]
    congr 1
    field_simp
  rw [hsplit] at h4
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hB'0).ne'
    ENNReal.ofReal_ne_top).1 h4

end ReverseCarleson

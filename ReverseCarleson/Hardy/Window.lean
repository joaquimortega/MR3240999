/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Carleson windows and the restriction of the measure to the circle

The implication (3) ⟹ (4) of Theorem 2.1, and the analogous fact for Carleson measures that the
introduction mentions.

## Implementation notes

* The paper uses outer regularity and the fact that every open `O ⊇ I` contains a window of `I`,
  which is false if the arc `I` is not closed (NOTEBOOK). For the closed arcs continuity of the
  measure from above gives the bound directly (CORRECTION).
* `restrict_sphere_le_of_carleson` compares the two measures on the small discs centred on the
  circle and concludes with the Besicovitch-Vitali family; no sign condition on `C` is needed.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {C : ℝ}

private lemma continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint; fun_prop

private lemma norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma periodic_circlePoint : Function.Periodic circlePoint (2 * π) := fun θ ↦ by
  simp only [circlePoint, Complex.ofReal_add, add_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma injOn_circlePoint (a : ℝ) : InjOn circlePoint (Ico a (a + 2 * π)) := by
  intro s hs t ht h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h' : s = t + n * (2 * π) := by simpa using congrArg Complex.im hn
  have h1 : (n : ℝ) < 1 := by
    by_contra hc
    nlinarith [Real.pi_pos, hs.2, ht.1, not_lt.1 hc]
  have h2 : (-1 : ℝ) < n := by
    by_contra hc
    nlinarith [Real.pi_pos, hs.1, ht.2, not_lt.1 hc]
  have h3 : n < 1 := by exact_mod_cast h1
  have h4 : -1 < n := by exact_mod_cast h2
  have h5 : n = 0 := by omega
  simpa [h5] using h'

private lemma isFiniteMeasure_arcLength : IsFiniteMeasure arcLength := by
  unfold arcLength; infer_instance

attribute [local instance] isFiniteMeasure_arcLength

private lemma arcLength_compl_sphere : arcLength (sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [arcLength, Measure.map_apply continuous_circlePoint.measurable
    isClosed_sphere.measurableSet.compl]
  have : circlePoint ⁻¹' (sphere (0 : ℂ) 1)ᶜ = ∅ :=
    eq_empty_of_forall_notMem fun θ h ↦ h (mem_sphere_zero_iff_norm.2 (norm_circlePoint θ))
  rw [this, measure_empty]

/-- The length of a closed arc that is not the whole circle. -/
private lemma arcLength_closedArc {a b : ℝ} (hb : b < a + 2 * π) :
    arcLength (circlePoint '' Icc a b) = ENNReal.ofReal (b - a) := by
  have hm : MeasurableSet (circlePoint '' Icc a b) :=
    (isCompact_Icc.image continuous_circlePoint).measurableSet
  have hshift : ∫⁻ θ in Ioc 0 (2 * π), (circlePoint '' Icc a b).indicator 1 (circlePoint θ) =
      ∫⁻ θ in Ioc a (a + 2 * π), (circlePoint '' Icc a b).indicator (1 : ℂ → ℝ≥0∞)
        (circlePoint θ) := by
    have h0 := isAddFundamentalDomain_Ioc Real.two_pi_pos 0
    have ha := isAddFundamentalDomain_Ioc Real.two_pi_pos a
    rw [zero_add] at h0
    refine h0.setLIntegral_eq ha
      (fun θ ↦ (circlePoint '' Icc a b).indicator (1 : ℂ → ℝ≥0∞) (circlePoint θ)) fun g x ↦ ?_
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.property
    have : circlePoint (g +ᵥ x) = circlePoint x := by
      rw [AddSubgroup.vadd_def, vadd_eq_add, ← hn, add_comm]
      exact periodic_circlePoint.zsmul n x
    simp only [this]
  have hpre : (circlePoint ⁻¹' (circlePoint '' Icc a b) ∩ Ico a (a + 2 * π) : Set ℝ)
      = Icc a b := by
    refine Subset.antisymm (fun θ ⟨⟨t, ht, e⟩, hθ⟩ ↦ ?_) fun θ hθ ↦
      ⟨mem_image_of_mem _ hθ, hθ.1, hθ.2.trans_lt hb⟩
    rwa [← injOn_circlePoint a ⟨ht.1, ht.2.trans_lt hb⟩ hθ e]
  have hm' : MeasurableSet (circlePoint ⁻¹' (circlePoint '' Icc a b)) :=
    continuous_circlePoint.measurable hm
  have hind : ∀ θ, (circlePoint '' Icc a b).indicator (1 : ℂ → ℝ≥0∞) (circlePoint θ)
      = (circlePoint ⁻¹' (circlePoint '' Icc a b)).indicator 1 θ := fun θ ↦ rfl
  simp only [hind] at hshift
  rw [lintegral_indicator_one hm', lintegral_indicator_one hm',
    ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (a := a) (b := a + 2 * π))] at hshift
  rw [arcLength, Measure.map_apply continuous_circlePoint.measurable hm,
    hshift, Measure.restrict_apply hm', hpre,
    Real.volume_Icc]

/-- The part of the circle in a small disc centred on it is a closed arc. -/
private lemma closedBall_inter_sphere (θ : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    closedBall (circlePoint θ) r ∩ sphere (0 : ℂ) 1 =
      circlePoint '' Icc (θ - 2 * Real.arcsin (r / 2)) (θ + 2 * Real.arcsin (r / 2)) := by
  have hdist : ∀ u : ℝ, dist (circlePoint (θ + u)) (circlePoint θ) = 2 * |Real.sin (u / 2)| := by
    intro u
    have e : circlePoint (θ + u) - circlePoint θ
        = circlePoint θ * (Complex.exp (Complex.I * u) - 1) := by
      simp only [circlePoint, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm Complex.I]
      ring
    rw [dist_eq_norm, e, norm_mul, norm_circlePoint, one_mul,
      Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two, Real.norm_eq_abs]
  have hkey : ∀ u : ℝ, |u| ≤ π →
      (2 * |Real.sin (u / 2)| ≤ r ↔ |u| ≤ 2 * Real.arcsin (r / 2)) := by
    intro u hu
    have h0 := abs_nonneg (u / 2)
    have h2 : |u / 2| = |u| / 2 := by rw [abs_div, abs_two]
    have hs : |Real.sin (u / 2)| = Real.sin |u / 2| := by
      have hnn : 0 ≤ Real.sin |u / 2| :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
      rcases abs_choice (u / 2) with e | e
      · rw [e] at hnn ⊢; exact abs_of_nonneg hnn
      · rw [e, Real.sin_neg] at hnn ⊢; exact abs_of_nonpos (by linarith)
    have h := Real.le_arcsin_iff_sin_le (x := |u / 2|) (y := r / 2)
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [hs]
    constructor
    · intro h'
      have := h.2 (by linarith)
      linarith
    · intro h'
      have := h.1 (by linarith)
      linarith
  have hδπ : 2 * Real.arcsin (r / 2) < π := by
    have := Real.arcsin_lt_pi_div_two.2 (show r / 2 < 1 by linarith [hr.2])
    linarith
  ext z
  constructor
  · rintro ⟨hz, hz1⟩
    rw [mem_sphere_zero_iff_norm] at hz1
    set u := Complex.arg (z / circlePoint θ) with hu
    have hzu : circlePoint (θ + u) = z := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (z / circlePoint θ)
      rw [norm_div, hz1, norm_circlePoint, div_one, Complex.ofReal_one, one_mul, ← hu] at h1
      have h2 : circlePoint (θ + u) = circlePoint θ * Complex.exp (u * Complex.I) := by
        simp only [circlePoint, Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [h2, h1, mul_div_cancel₀]
      exact norm_ne_zero_iff.1 (by rw [norm_circlePoint]; exact one_ne_zero)
    have hu' : |u| ≤ 2 * Real.arcsin (r / 2) := by
      refine (hkey u (Complex.abs_arg_le_pi _)).1 ?_
      rw [← hdist, hzu]
      exact hz
    obtain ⟨h1, h2⟩ := abs_le.1 hu'
    exact ⟨θ + u, ⟨by linarith, by linarith⟩, hzu⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, mem_sphere_zero_iff_norm.2 (norm_circlePoint t)⟩
    have hu : |t - θ| ≤ 2 * Real.arcsin (r / 2) :=
      abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := (hkey (t - θ) (hu.trans hδπ.le)).2 hu
    rwa [← hdist, add_sub_cancel] at this

/-- A lower bound for the Carleson windows gives the same lower bound for the measure of the closed
arcs of the circle. -/
theorem le_measure_closedArc
    (h : ∀ I ℓ, IsArc I ℓ → ENNReal.ofReal (C * ℓ) ≤ μ (window I ℓ)) {a b : ℝ} (hab : a < b)
    (hb : b ≤ a + 2 * π) :
    ENNReal.ofReal (C * (b - a)) ≤ μ (circlePoint '' Icc a b) := by
  set J : Set ℂ := circlePoint '' Icc a b
  set ℓ := b - a
  have hℓ0 : 0 < ℓ := by linarith
  have hwin : ∀ n : ℕ, ENNReal.ofReal (C * ℓ) ≤ μ (window J (ℓ / (n + 1))) := by
    intro n
    set d := ℓ / (n + 1) with hd
    have hd0 : 0 < d := by positivity
    have hNd : ((n : ℝ) + 1) * d = ℓ := by rw [hd]; field_simp
    set I : ℕ → Set ℂ := fun k ↦ circlePoint '' Ioo (a + k * d) (a + (k + 1) * d)
    have hsub : ∀ k < n + 1, Ioo (a + k * d) (a + (k + 1) * d) ⊆ Ioo a b := by
      intro k hk
      have h1 : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hk
      have h2 := mul_le_mul_of_nonneg_right h1 hd0.le
      have h3 : 0 ≤ (k : ℝ) * d := by positivity
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    have harc : ∀ k < n + 1, IsArc (I k) d := by
      intro k _
      have h1 : d ≤ ℓ := div_le_self hℓ0.le (by simp)
      exact ⟨a + k * d, a + (k + 1) * d, by linarith, by linarith, by ring, Subset.rfl,
        image_mono Ioo_subset_Icc_self⟩
    have hmeas : ∀ k < n + 1, MeasurableSet (window (I k) d) := by
      intro k hk
      have hIm : MeasurableSet (I k) := by
        refine measurableSet_Ioo.image_of_continuousOn_injOn continuous_circlePoint.continuousOn
          ((injOn_circlePoint a).mono fun t ht ↦ ?_)
        have := hsub k hk ht
        exact ⟨this.1.le, this.2.trans_le hb⟩
      have hg : Measurable fun z : ℂ ↦ z / (‖z‖ : ℂ) := by fun_prop
      exact (measurableSet_le measurable_const measurable_norm).inter
        ((measurableSet_le measurable_norm measurable_const).inter (hg hIm))
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range (n + 1)) fun k ↦ window (I k) d := by
      intro k hk j hj hkj
      rw [Finset.coe_range, mem_Iio] at hk hj
      refine disjoint_left.2 fun z hzk hzj ↦ hkj ?_
      obtain ⟨s, hs, es⟩ := hzk.2.2
      obtain ⟨t, ht, et⟩ := hzj.2.2
      have hs' := hsub k hk hs
      have ht' := hsub j hj ht
      have hst : s = t := injOn_circlePoint a ⟨hs'.1.le, hs'.2.trans_le hb⟩
        ⟨ht'.1.le, ht'.2.trans_le hb⟩ (es.trans et.symm)
      subst hst
      have h1 : (k : ℝ) < j + 1 :=
        lt_of_mul_lt_mul_right (by linarith [hs.1, ht.2]) hd0.le
      have h2 : (j : ℝ) < k + 1 :=
        lt_of_mul_lt_mul_right (by linarith [hs.2, ht.1]) hd0.le
      have h3 : k < j + 1 := by exact_mod_cast h1
      have h4 : j < k + 1 := by exact_mod_cast h2
      omega
    have hunion : (⋃ k ∈ Finset.range (n + 1), window (I k) d) ⊆ window J d := by
      refine iUnion₂_subset fun k hk z hz ↦ ⟨hz.1, hz.2.1, ?_⟩
      exact image_mono ((hsub k (Finset.mem_range.1 hk)).trans Ioo_subset_Icc_self) hz.2.2
    calc ENNReal.ofReal (C * ℓ)
        = ∑ _k ∈ Finset.range (n + 1), ENNReal.ofReal (C * d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hNd]
          push_cast
          ring_nf
      _ ≤ ∑ k ∈ Finset.range (n + 1), μ (window (I k) d) :=
          Finset.sum_le_sum fun k hk ↦ h _ _ (harc k (Finset.mem_range.1 hk))
      _ = μ (⋃ k ∈ Finset.range (n + 1), window (I k) d) :=
          (measure_biUnion_finset hdisj fun k hk ↦ hmeas k (Finset.mem_range.1 hk)).symm
      _ ≤ μ (window J d) := measure_mono hunion
  have hJm : MeasurableSet J := (isCompact_Icc.image continuous_circlePoint).measurableSet
  have hg : Measurable fun z : ℂ ↦ z / (‖z‖ : ℂ) := by fun_prop
  have hWm : ∀ d, MeasurableSet (window J d) := fun d ↦
    (measurableSet_le measurable_const measurable_norm).inter
      ((measurableSet_le measurable_norm measurable_const).inter (hg hJm))
  have hanti : Antitone fun n : ℕ ↦ window J (ℓ / (n + 1)) := by
    intro m n hmn z hz
    refine ⟨le_trans ?_ hz.1, hz.2⟩
    have : ℓ / (n + 1) ≤ ℓ / (m + 1) := by gcongr
    linarith
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n : ℕ ↦ (hWm (ℓ / (n + 1))).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  refine (ge_of_tendsto' hlim hwin).trans (measure_mono fun z hz ↦ ?_)
  rw [mem_iInter] at hz
  have h1 : 1 ≤ ‖z‖ := by
    have ht : Tendsto (fun n : ℕ ↦ 1 - ℓ / (n + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ℓ
      simpa only [mul_one_div, mul_zero] using this
    rw [sub_zero] at ht
    exact le_of_tendsto' ht fun n ↦ (hz n).1
  have h2 : ‖z‖ = 1 := le_antisymm (hz 0).2.1 h1
  have h3 := (hz 0).2.2
  rwa [h2, Complex.ofReal_one, div_one] at h3

/-- **Theorem 2.1, (3) ⟹ (4)**, with the same constant. -/
theorem le_rnDeriv_of_le_window
    (h : ∀ I ℓ, IsArc I ℓ → ENNReal.ofReal (C * ℓ) ≤ μ (window I ℓ)) :
    ∀ᵐ z ∂arcLength, ENNReal.ofReal C ≤ (μ.restrict (sphere 0 1)).rnDeriv arcLength z := by
  have hsph : ∀ᵐ x ∂arcLength, x ∈ sphere (0 : ℂ) 1 := arcLength_compl_sphere
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (μ.restrict (sphere 0 1)) arcLength, hsph]
    with x hx hx1
  obtain ⟨θ, rfl⟩ : ∃ θ, circlePoint θ = x := by
    refine ⟨x.arg, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I x
    rwa [mem_sphere_zero_iff_norm.1 hx1, Complex.ofReal_one, one_mul] at this
  refine ge_of_tendsto hx ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  set δ := 2 * Real.arcsin (r / 2)
  have hδ0 : 0 < δ := by
    have := Real.arcsin_pos.2 (show 0 < r / 2 by linarith [hr.1])
    linarith
  have hδπ : δ < π := by
    have := Real.arcsin_lt_pi_div_two.2 (show r / 2 < 1 by linarith [hr.2])
    linarith
  have hab : θ - δ < θ + δ := by linarith
  have hb : θ + δ < θ - δ + 2 * π := by linarith
  have harc : arcLength (closedBall (circlePoint θ) r) = ENNReal.ofReal (θ + δ - (θ - δ)) := by
    rw [← measure_inter_conull arcLength_compl_sphere, closedBall_inter_sphere θ hr,
      arcLength_closedArc hb]
  have hν : μ.restrict (sphere 0 1) (closedBall (circlePoint θ) r)
      = μ (circlePoint '' Icc (θ - δ) (θ + δ)) := by
    rw [Measure.restrict_apply measurableSet_closedBall, closedBall_inter_sphere θ hr]
  have hpos : 0 < θ + δ - (θ - δ) := by linarith
  rw [harc, hν, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' hpos.le]
  exact le_measure_closedArc h hab hb.le

/-- A measure carried by the circle is dominated by any finite measure that dominates it on the
small discs centred on the circle. -/
private lemma le_of_closedBall_le (ν m : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure m]
    (h : ∀ x ∈ sphere (0 : ℂ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, ν (closedBall x r) ≤ m (closedBall x r))
    (hν : ν (sphere 0 1)ᶜ = 0) : ν ≤ m := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  calc ν s = ν (s ∩ sphere 0 1) := (measure_inter_conull hν).symm
    _ ≤ m (s ∩ sphere 0 1) := by
        refine (Besicovitch.vitaliFamily ν).measure_le_of_frequently_le m .rfl _ fun x hx ↦ ?_
        refine (Besicovitch.tendsto_filterAt ν x).frequently (Eventually.frequently ?_)
        filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr using h x hx.2 r hr
    _ ≤ m s := measure_mono inter_subset_left

/-- If `μ` satisfies the Carleson condition in the closed disc, then its restriction to the circle
is absolutely continuous, with bounded density. -/
theorem restrict_sphere_le_of_carleson
    (h : ∀ I ℓ, IsArc I ℓ → μ (window I ℓ) ≤ ENNReal.ofReal (C * ℓ)) :
    μ.restrict (sphere 0 1) ≤ ENNReal.ofReal C • arcLength := by
  have harc : ∀ a b : ℝ, a < b → b < a + 2 * π →
      μ (circlePoint '' Icc a b) ≤ ENNReal.ofReal (C * (b - a)) := by
    intro a b hab hb
    have hlim : Tendsto (fun ε ↦ ENNReal.ofReal (C * (b - a + 2 * ε))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (C * (b - a)))) := by
      refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have hc : Continuous fun ε : ℝ ↦ C * (b - a + 2 * ε) := by fun_prop
      simpa using hc.tendsto 0
    refine ge_of_tendsto hlim ?_
    have hε0 : 0 < (a + 2 * π - b) / 2 := by linarith
    filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
    have hI : IsArc (circlePoint '' Ioo (a - ε) (b + ε)) (b - a + 2 * ε) :=
      ⟨a - ε, b + ε, by linarith [hε.1], by linarith [hε.2], by ring, Subset.rfl,
        image_mono Ioo_subset_Icc_self⟩
    refine (measure_mono ?_).trans (h _ _ hI)
    rintro z ⟨t, ht, rfl⟩
    refine ⟨?_, (norm_circlePoint t).le, ?_⟩
    · rw [norm_circlePoint]; linarith [hε.1]
    · rw [norm_circlePoint, Complex.ofReal_one, div_one]
      exact mem_image_of_mem _ ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩
  have : IsFiniteMeasure (ENNReal.ofReal C • arcLength) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine le_of_closedBall_le _ _ (fun x hx r hr ↦ ?_) ?_
  swap
  · rw [Measure.restrict_apply isClosed_sphere.measurableSet.compl, compl_inter_self,
      measure_empty]
  obtain ⟨θ, rfl⟩ : ∃ θ, circlePoint θ = x := by
    refine ⟨x.arg, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I x
    rwa [mem_sphere_zero_iff_norm.1 hx, Complex.ofReal_one, one_mul] at this
  set δ := 2 * Real.arcsin (r / 2)
  have hδ0 : 0 < δ := by
    have := Real.arcsin_pos.2 (show 0 < r / 2 by linarith [hr.1])
    linarith
  have hδπ : δ < π := by
    have := Real.arcsin_lt_pi_div_two.2 (show r / 2 < 1 by linarith [hr.2])
    linarith
  have hab : θ - δ < θ + δ := by linarith
  have hb : θ + δ < θ - δ + 2 * π := by linarith
  have hpos : 0 ≤ θ + δ - (θ - δ) := by linarith
  rw [Measure.restrict_apply measurableSet_closedBall, closedBall_inter_sphere θ hr,
    smul_apply, smul_eq_mul, ← measure_inter_conull arcLength_compl_sphere,
    closedBall_inter_sphere θ hr, arcLength_closedArc hb, ← ENNReal.ofReal_mul' hpos]
  exact harc _ _ hab hb

end ReverseCarleson

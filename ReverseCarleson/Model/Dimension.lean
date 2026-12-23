/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Inner
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# The dimension of the model space

For an inner function `Θ`, the model space `K_Θ` has finite dimension `n` if and only if `Θ` is a
Blaschke product of degree `n` (the description of finite dimensional model spaces used in Section 3
of Hartmann, Massaneda, Nicolau and Ortega-Cerdà, MR3240999).

Both directions go by induction on `n`, with one step: if `Θ = b_a Θ₁` with `b_a` a Blaschke factor,
then `K_Θ = K_{Θ₁} + ℂ Θ₁ k_a`, where `k_a` is the kernel of `H²` at `a`
(`finrank_modelSpace_blaschke_mul`). If `dim K_Θ` is finite and positive, an eigenvector of the
backward shift is a multiple of some `k_a` with `Θ a = 0`, so `b_a` can be divided out.

## Implementation notes

* SIMPLIFICATION: the bound `‖μ‖ < 1` for the eigenvalue of the backward shift follows from
  `norm_sq_eq_add_backwardShift`, without the growth estimate at the boundary.
* On `modelSpace Θ` instance resolution does not identify the additive structure of the submodule
  with the one of the normed group, so `exists_eigenvector` is stated for an abstract space.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- At almost every point (in fact everywhere) the radial limit of a function which is continuous
on the closed disc and unimodular on the circle has modulus `1`. -/
private theorem tendsto_norm_radial {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (h1 : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ = 1) (t : UnitAddCircle) :
    Tendsto (fun r : ℝ ↦ ‖F (r * AddCircle.toCircle t)‖) (𝓝[<] 1) (𝓝 1) := by
  set e : ℂ := (AddCircle.toCircle t : ℂ)
  have hen : ‖e‖ = 1 := Circle.norm_coe _
  have hr : Tendsto (fun r : ℝ ↦ (r : ℂ) * e) (𝓝[<] 1) (𝓝[closedBall 0 1] e) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ ↦ (r : ℂ) * e := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      simpa [hen, abs_of_pos hr.1] using hr.2.le
  have := ((hF e (by simp [hen])).tendsto.comp hr).norm
  rwa [h1 e hen] at this

private theorem isInner_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) : IsInner (blaschkeFactor a) := by
  have han := analyticOnNhd_blaschkeFactor a
  refine ⟨(han.mono ball_subset_closedBall).differentiableOn, fun z hz ↦ ?_,
    Eventually.of_forall fun t ↦ ?_⟩
  · exact norm_blaschkeFactor_le_one ha.le (mem_ball_zero_iff.1 hz).le
  · exact tendsto_norm_radial han.continuousOn
      (fun z hz ↦ norm_blaschkeFactor_eq_one ha.le hz) t

private theorem IsInner.mul {Θ₁ Θ₂ : ℂ → ℂ} (h₁ : IsInner Θ₁) (h₂ : IsInner Θ₂) :
    IsInner fun z ↦ Θ₁ z * Θ₂ z := by
  refine ⟨h₁.differentiableOn.mul h₂.differentiableOn, fun z hz ↦ ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (h₁.norm_le_one z hz) (h₂.norm_le_one z hz) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  · filter_upwards [h₁.tendsto_norm, h₂.tendsto_norm] with t ht₁ ht₂
    simpa using ht₁.mul ht₂

private theorem IsInner.congr {Θ₁ Θ₂ : ℂ → ℂ} (h₁ : IsInner Θ₁) (h : EqOn Θ₂ Θ₁ (ball 0 1)) :
    IsInner Θ₂ := by
  refine ⟨h₁.differentiableOn.congr h, fun z hz ↦ h hz ▸ h₁.norm_le_one z hz, ?_⟩
  filter_upwards [h₁.tendsto_norm] with t ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  rw [h (by simpa [abs_of_pos hr.1] using hr.2)]

/-- A finite Blaschke product is an inner function. -/
theorem IsFiniteBlaschke.isInner {n : ℕ} (h : IsFiniteBlaschke Θ n) : IsInner Θ := by
  obtain ⟨c, a, hc, ha, he⟩ := h
  set F : ℂ → ℂ := fun z ↦ c * ∏ i, blaschkeFactor (a i) z with hF
  have han : AnalyticOnNhd ℂ F (closedBall 0 1) := fun z hz ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦
      analyticOnNhd_blaschkeFactor (a i) z hz)
  have hFi : IsInner F := by
    refine ⟨(han.mono ball_subset_closedBall).differentiableOn, fun z hz ↦ ?_,
      Eventually.of_forall fun t ↦ tendsto_norm_radial han.continuousOn (fun z hz ↦ ?_) t⟩
    · rw [hF]
      simp only [norm_mul, hc, one_mul, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        norm_blaschkeFactor_le_one (ha i).le (mem_ball_zero_iff.1 hz).le
    · simp only [hF, norm_mul, hc, one_mul, norm_prod]
      exact Finset.prod_eq_one fun i _ ↦ norm_blaschkeFactor_eq_one (ha i).le hz
  refine hFi.congr fun z hz ↦ ?_
  rw [he hz]
  simp only [hF, blaschkeFactor_of_norm_lt_one (ha _)]

/-- A zero `a` of an inner function in the disc can be divided out: `Θ = b_a Θ₁`, where
`b_a(z) = (z - a) / (1 - conj a z)` and `Θ₁` is inner. -/
theorem IsInner.exists_eq_blaschke_mul (hΘ : IsInner Θ) {a : ℂ} (ha : ‖a‖ < 1) (h0 : Θ a = 0) :
    ∃ Θ₁ : ℂ → ℂ, IsInner Θ₁ ∧
      ∀ z ∈ ball (0 : ℂ) 1, Θ z = (z - a) / (1 - conj a * z) * Θ₁ z := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hmaps {b : ℂ} (hb : ‖b‖ < 1) : MapsTo (blaschkeFactor b) (ball 0 1) (ball 0 1) :=
    fun z hz ↦ mem_ball_zero_iff.2 (norm_blaschkeFactor_lt_one hb (mem_ball_zero_iff.1 hz))
  set F : ℂ → ℂ := fun w ↦ Θ (blaschkeFactor (-a) w) with hF
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    hΘ.differentiableOn.comp (isInner_blaschkeFactor ha').differentiableOn (hmaps ha')
  have hF0 : F 0 = 0 := by
    rw [hF]
    simp only [blaschkeFactor_of_norm_lt_one ha', sub_neg_eq_add, zero_add, mul_zero, sub_zero,
      div_one, h0]
  set Θ₁ : ℂ → ℂ := fun z ↦ dslope F 0 (blaschkeFactor a z) with hΘ₁
  have heq : ∀ z ∈ ball (0 : ℂ) 1, Θ z = blaschkeFactor a z * Θ₁ z := by
    intro z hz
    have h1 := sub_smul_dslope F 0 (blaschkeFactor a z)
    rw [sub_zero, hF0, sub_zero, smul_eq_mul] at h1
    rw [hΘ₁, h1, hF]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hne : 1 - conj a * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha
    have haa : 1 - conj a * a ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
    have hinv : blaschkeFactor (-a) (blaschkeFactor a z) = z := by
      rw [blaschkeFactor_of_norm_lt_one ha', blaschkeFactor_of_norm_lt_one ha, map_neg]
      have h2 : 1 - -conj a * ((z - a) / (1 - conj a * z)) =
          (1 - conj a * a) / (1 - conj a * z) := by
        field_simp
        ring
      have h3 : (z - a) / (1 - conj a * z) - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
        rw [sub_neg_eq_add, div_add' _ _ _ hne]
        ring
      rw [h2, h3, div_div_div_cancel_right₀ hne, mul_div_cancel_right₀ _ haa]
    simp only [hinv]
  refine ⟨Θ₁, ⟨?_, fun z hz ↦ ?_, ?_⟩, fun z hz ↦ ?_⟩
  · exact ((Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hFd).comp
      (isInner_blaschkeFactor ha).differentiableOn (hmaps ha)
  · have hmap : MapsTo F (ball 0 1) (closedBall (F 0) 1) := fun w hw ↦ by
      rw [hF0, mem_closedBall_zero_iff]
      exact hΘ.norm_le_one _ (hmaps ha' hw)
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hFd hmap (hmaps ha hz)
  · filter_upwards [hΘ.tendsto_norm, (isInner_blaschkeFactor ha).tendsto_norm] with t ht hb
    have := ht.div hb one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
      hb.eventually_ne one_ne_zero] with r hr hr0
    rw [Pi.div_apply, heq _ (by simpa [abs_of_pos hr.1] using hr.2), norm_mul,
      mul_div_cancel_left₀ _ hr0]
  · rw [heq z hz, blaschkeFactor_of_norm_lt_one ha]

/-- `f - Θ Θ* f` belongs to `K_Θ`, where `Θ*` is the adjoint of the multiplication by `Θ`. -/
private theorem sub_innerMul_adjoint_mem (hΘ : IsInner Θ) (f : HardySpace) :
    f - innerMul hΘ ((innerMul hΘ).toContinuousLinearMap.adjoint f) ∈ modelSpace Θ := by
  refine (mem_modelSpace_iff hΘ).2 fun u ↦ ?_
  rw [inner_sub_right, LinearIsometry.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
  exact sub_self _

/-- The model space of a Blaschke factor is the line through the kernel of `H²` at its zero. -/
private theorem eq_smul_reproducingKernel_of_mem {a : ℂ} (ha : ‖a‖ < 1) {g : HardySpace}
    (hg : g ∈ modelSpace (blaschkeFactor a)) :
    g = ((1 - conj a * a) * g.diskFunction a) •
      HardySpace.reproducingKernel ⟨a, mem_ball_zero_iff.2 ha⟩ := by
  have hb := isInner_blaschkeFactor ha
  set ka := HardySpace.reproducingKernel ⟨a, mem_ball_zero_iff.2 ha⟩ with hka
  refine eq_of_eqOn_diskFunction fun w hw ↦ ?_
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  obtain ⟨k, hk, hr⟩ := exists_isModelKernel hb hw
  have hkka : (k : HardySpace) = ((1 - conj a * a) / (1 - a * conj w)) • ka := by
    refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [hk hz, HardySpace.diskFunction_smul, hka,
      HardySpace.diskFunction_reproducingKernel _ hz1]
    have h1 : 1 - a * conj w ≠ 0 := by
      have h := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le ha
      simpa using (map_ne_zero (starRingEnd ℂ)).2 h
    have h2 : 1 - conj a * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha
    have h3 : 1 - conj w * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le hw1
    have h4 : 1 - conj w * a ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le hw1
    simp only [modelKernel, blaschkeFactor_of_norm_lt_one ha, map_div₀, map_sub, map_one,
      map_mul, Complex.conj_conj]
    field_simp [h1]
    ring
  have h1 := hr ⟨g, hg⟩
  change ⟪(k : HardySpace), g⟫_ℂ = g.diskFunction w at h1
  rw [hkka, inner_smul_left (𝕜 := ℂ) (E := HardySpace), hka,
    HardySpace.inner_reproducingKernel] at h1
  rw [HardySpace.diskFunction_smul, hka, HardySpace.diskFunction_reproducingKernel _ hw1, ← h1]
  simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_conj]
  ring

/-- A Blaschke factor adds one to the dimension of the model space. -/
theorem finrank_modelSpace_blaschke_mul {Θ₁ : ℂ → ℂ} (hΘ₁ : IsInner Θ₁) {a : ℂ} (ha : ‖a‖ < 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Θ z = (z - a) / (1 - conj a * z) * Θ₁ z) :
    (FiniteDimensional ℂ (modelSpace Θ) ↔ FiniteDimensional ℂ (modelSpace Θ₁)) ∧
      (FiniteDimensional ℂ (modelSpace Θ₁) →
        Module.finrank ℂ (modelSpace Θ) = Module.finrank ℂ (modelSpace Θ₁) + 1) := by
  have haB : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hb := isInner_blaschkeFactor ha
  have h' : EqOn Θ (fun z ↦ blaschkeFactor a z * Θ₁ z) (ball 0 1) := fun z hz ↦ by
    simp only [blaschkeFactor_of_norm_lt_one ha, h z hz]
  have hΘ : IsInner Θ := (hb.mul hΘ₁).congr h'
  set T₁ := innerMul hΘ₁ with hT₁
  set ka := HardySpace.reproducingKernel ⟨a, haB⟩ with hka
  have hT (g : HardySpace) : innerMul hΘ g = T₁ (innerMul hb g) := by
    refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
    rw [diskFunction_innerMul hΘ g hz, hT₁, diskFunction_innerMul hΘ₁ _ hz]
    simp only [diskFunction_innerMul hb g hz, h' hz]
    ring
  have hle : modelSpace Θ₁ ≤ modelSpace Θ := fun f hf ↦ by
    rw [mem_modelSpace_iff hΘ]
    intro g
    rw [hT]
    exact (mem_modelSpace_iff hΘ₁).1 hf _
  -- `v = Θ₁ k_a` is the new direction
  set v := T₁ ka with hv
  have hvK : v ∈ modelSpace Θ := by
    rw [mem_modelSpace_iff hΘ]
    intro g
    rw [hT, hv, LinearIsometry.inner_map_map, ← inner_conj_symm (innerMul hb g) ka, hka,
      HardySpace.inner_reproducingKernel]
    simp only
    rw [diskFunction_innerMul hb g haB]
    simp [blaschkeFactor_of_norm_lt_one ha]
  have hv0 : v ≠ 0 := by
    rw [hv, Ne, ← norm_eq_zero, LinearIsometry.norm_map, norm_eq_zero]
    exact HardySpace.reproducingKernel_ne_zero _
  have hsup : modelSpace Θ = modelSpace Θ₁ ⊔ Submodule.span ℂ {v} := by
    refine le_antisymm (fun f hf ↦ ?_) (sup_le hle ?_)
    · set g := T₁.toContinuousLinearMap.adjoint f
      have hp : f - T₁ g ∈ modelSpace Θ₁ := sub_innerMul_adjoint_mem hΘ₁ f
      have hgK : g ∈ modelSpace (blaschkeFactor a) := by
        rw [mem_modelSpace_iff hb]
        intro u
        have h1 := (mem_modelSpace_iff hΘ).1 (sub_mem hf (hle hp)) u
        rwa [sub_sub_cancel, hT, LinearIsometry.inner_map_map] at h1
      refine Submodule.mem_sup.2 ⟨_, hp, T₁ g, ?_, sub_add_cancel _ _⟩
      refine Submodule.mem_span_singleton.2 ⟨(1 - conj a * a) * g.diskFunction a, ?_⟩
      rw [hv, ← map_smul, hka, ← eq_smul_reproducingKernel_of_mem ha hgK]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hvK
  have hinf : modelSpace Θ₁ ⊓ Submodule.span ℂ {v} = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx.2
    have h1 : ⟪v, c • v⟫_ℂ = 0 := (mem_modelSpace_iff hΘ₁).1 hx.1 ka
    rw [inner_smul_right (𝕜 := ℂ) (E := HardySpace)] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2, zero_smul]
    · exact absurd (inner_self_eq_zero.1 h2) hv0
  have hfin (_ : FiniteDimensional ℂ (modelSpace Θ₁)) :
      FiniteDimensional ℂ (modelSpace Θ) := by
    rw [hsup]
    infer_instance
  refine ⟨⟨fun _ ↦ Submodule.finiteDimensional_of_le hle, hfin⟩, fun _ ↦ ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (modelSpace Θ₁) (Submodule.span ℂ {v})
  rw [hinf, finrank_bot, add_zero, ← hsup, finrank_span_singleton hv0] at h1
  exact h1

/-- The model space of a Blaschke product of degree `n` has dimension `n`. -/
theorem IsFiniteBlaschke.finrank_modelSpace {n : ℕ} (h : IsFiniteBlaschke Θ n) :
    FiniteDimensional ℂ (modelSpace Θ) ∧ Module.finrank ℂ (modelSpace Θ) = n := by
  induction n generalizing Θ with
  | zero =>
    have hΘ := h.isInner
    obtain ⟨c, a, hc, -, he⟩ := h
    have hbot : modelSpace Θ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
      have h1 : innerMul hΘ (conj c • f) = f := by
        refine eq_of_eqOn_diskFunction fun z hz ↦ ?_
        rw [diskFunction_innerMul hΘ _ hz]
        simp only [HardySpace.diskFunction_smul, he hz, Finset.univ_eq_empty, Finset.prod_empty,
          mul_one]
        rw [← mul_assoc, Complex.mul_conj', hc]
        simp
      have h2 := (mem_modelSpace_iff hΘ).1 hf (conj c • f)
      rw [h1] at h2
      exact inner_self_eq_zero.1 h2
    rw [hbot]
    exact ⟨inferInstance, finrank_bot _ _⟩
  | succ n ih =>
    obtain ⟨c, a, hc, ha, he⟩ := h
    set Θ₁ : ℂ → ℂ := fun z ↦ c * ∏ i : Fin n, (z - a i.succ) / (1 - conj (a i.succ) * z)
      with hΘ₁
    have h1 : IsFiniteBlaschke Θ₁ n :=
      ⟨c, fun i ↦ a i.succ, hc, fun i ↦ ha _, fun _ _ ↦ rfl⟩
    have h2 : ∀ z ∈ ball (0 : ℂ) 1, Θ z = (z - a 0) / (1 - conj (a 0) * z) * Θ₁ z := by
      intro z hz
      rw [he hz]
      simp only [hΘ₁, Fin.prod_univ_succ]
      ring
    obtain ⟨hfin, hrank⟩ := ih h1
    obtain ⟨hiff, hadd⟩ := finrank_modelSpace_blaschke_mul h1.isInner (ha 0) h2
    exact ⟨hiff.2 hfin, by rw [hadd hfin, hrank]⟩

/-- Stated for an arbitrary space: on `modelSpace Θ` the two additive structures are not found
to agree by instance resolution. -/
private theorem exists_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (S : V →ₗ[ℂ] V) :
    ∃ (μ : ℂ) (f : V), f ≠ 0 ∧ S f = μ • f := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue S
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact ⟨μ, x, hx.2, hx.apply_eq_smul⟩

/-- An inner function with trivial model space is a unimodular constant. -/
private theorem exists_eqOn_const_of_modelSpace_eq_bot (hΘ : IsInner Θ)
    (hbot : modelSpace Θ = ⊥) : ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn Θ (Function.const ℂ c) (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  set k0 := HardySpace.reproducingKernel ⟨0, h0⟩ with hk0
  set g := (innerMul hΘ).toContinuousLinearMap.adjoint k0
  have hp : k0 - innerMul hΘ g ∈ modelSpace Θ := sub_innerMul_adjoint_mem hΘ k0
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hp
  have hk1 : ‖k0‖ = 1 := by
    rw [hk0, HardySpace.norm_reproducingKernel]
    simp
  have hgn : ‖g‖ = 1 := by rw [← (innerMul hΘ).norm_map, ← hp, hk1]
  have h1 : 1 = Θ 0 * g.diskFunction 0 := by
    have h2 : k0.diskFunction 0 = 1 := by
      rw [hk0, HardySpace.diskFunction_reproducingKernel _ (by simp)]
      simp
    rw [← h2, hp, diskFunction_innerMul hΘ g h0]
  have hg0 : ‖g.diskFunction 0‖ ≤ 1 := by
    have := g.norm_diskFunction_le (w := 0) (by simp)
    simpa [hgn] using this
  have hΘ0 : ‖Θ 0‖ = 1 := by
    refine le_antisymm (hΘ.norm_le_one 0 h0) ?_
    calc (1 : ℝ) = ‖Θ 0‖ * ‖g.diskFunction 0‖ := by rw [← norm_mul, ← h1, norm_one]
      _ ≤ ‖Θ 0‖ := mul_le_of_le_one_right (norm_nonneg _) hg0
  refine ⟨Θ 0, hΘ0, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hΘ.differentiableOn h0 fun z hz ↦ ?_⟩
  simpa only [mem_ofPred_eq, Function.comp_apply, hΘ0] using hΘ.norm_le_one z hz

/-- A non-zero eigenvector of the backward shift has an eigenvalue `μ` with `|μ| < 1`, and it is a
multiple of the kernel of `H²` at `conj μ`. -/
private theorem norm_lt_one_of_backwardShift_eq_smul {F : HardySpace} (hF0 : F ≠ 0) {μ : ℂ}
    (hSF : backwardShift F = μ • F) :
    ∃ hμ : ‖μ‖ < 1, F.diskFunction 0 ≠ 0 ∧ F = F.diskFunction 0 •
      HardySpace.reproducingKernel
        ⟨conj μ, mem_ball_zero_iff.2 ((Complex.norm_conj μ).trans_lt hμ)⟩ := by
  have heq (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      F.diskFunction z * (1 - μ * z) = F.diskFunction 0 := by
    have h1 := diskFunction_eq_add_backwardShift F hz
    rw [hSF, HardySpace.diskFunction_smul] at h1
    linear_combination h1
  have hne (hμ1 : ‖μ‖ ≤ 1) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 1 - μ * z ≠ 0 := by
    have h := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (z := μ) (w := conj z)
      hμ1 (by simpa using hz)
    rwa [Complex.conj_conj, mul_comm] at h
  have hF00 (hμ1 : ‖μ‖ ≤ 1) : F.diskFunction 0 ≠ 0 := by
    intro h0
    refine hF0 (F.eqOn_diskFunction_zero_iff.1 fun z hz ↦ ?_)
    have := heq z hz
    rw [h0] at this
    exact (mul_eq_zero.1 this).resolve_right (hne hμ1 z hz)
  have hμ1 : ‖μ‖ < 1 := by
    have h1 := norm_sq_eq_add_backwardShift F
    rw [hSF, norm_smul, mul_pow] at h1
    have hpos : 0 < ‖F‖ ^ 2 := by positivity
    have h2 : ‖μ‖ ^ 2 ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hpos
      nlinarith [sq_nonneg ‖F.diskFunction 0‖]
    have h3 : ‖μ‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 h2
    refine lt_of_le_of_ne h3 fun h4 ↦ hF00 h3 ?_
    rw [h4, one_pow, one_mul, right_eq_add] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  refine ⟨hμ1, hF00 hμ1.le, eq_of_eqOn_diskFunction fun z hz ↦ ?_⟩
  rw [HardySpace.diskFunction_smul,
    HardySpace.diskFunction_reproducingKernel _ (mem_ball_zero_iff.1 hz)]
  simp only [Complex.conj_conj]
  rw [← heq z hz, mul_inv_cancel_right₀ (hne hμ1.le z hz)]

/-- An inner function whose model space has finite positive dimension has a zero in the disc. -/
private theorem exists_zero_of_finiteDimensional (hΘ : IsInner Θ)
    [FiniteDimensional ℂ (modelSpace Θ)] [Nontrivial (modelSpace Θ)] :
    ∃ a : ℂ, ‖a‖ < 1 ∧ Θ a = 0 := by
  set S : modelSpace Θ →ₗ[ℂ] modelSpace Θ := backwardShift.toLinearMap.restrict
    fun f hf ↦ backwardShift_mem_modelSpace hΘ hf
  obtain ⟨μ, f, hf0, hfS⟩ : ∃ (μ : ℂ) (f : modelSpace Θ), f ≠ 0 ∧ S f = μ • f :=
    @exists_eigenvector (modelSpace Θ) (Submodule.addCommGroup _) (modelSpace Θ).module _ _ S
  have hF0 : (f : HardySpace) ≠ 0 := by simpa using hf0
  have hSF : backwardShift (f : HardySpace) = μ • (f : HardySpace) := congrArg Subtype.val hfS
  obtain ⟨hμ, h00, hFka⟩ := norm_lt_one_of_backwardShift_eq_smul hF0 hSF
  have ha : ‖conj μ‖ < 1 := (Complex.norm_conj μ).trans_lt hμ
  have haB : conj μ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  set ka := HardySpace.reproducingKernel ⟨conj μ, haB⟩ with hka
  have hkaK : ka ∈ modelSpace Θ := (Submodule.smul_mem_iff _ h00).1 (hFka ▸ f.property)
  refine ⟨conj μ, ha, ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  set k0 := HardySpace.reproducingKernel ⟨0, h0⟩ with hk0
  have h1 := (mem_modelSpace_iff hΘ).1 hkaK k0
  rw [← inner_conj_symm (innerMul hΘ k0) ka, hka, HardySpace.inner_reproducingKernel,
    map_eq_zero] at h1
  simp only at h1
  rw [diskFunction_innerMul hΘ k0 haB] at h1
  simpa [hk0, HardySpace.diskFunction_reproducingKernel _ ha] using h1

/-- If the model space has finite dimension, the inner function is a finite Blaschke product. -/
theorem isFiniteBlaschke_of_finiteDimensional (hΘ : IsInner Θ)
    [FiniteDimensional ℂ (modelSpace Θ)] :
    IsFiniteBlaschke Θ (Module.finrank ℂ (modelSpace Θ)) := by
  generalize hn : Module.finrank ℂ (modelSpace Θ) = n
  induction n generalizing Θ with
  | zero =>
    obtain ⟨c, hc, he⟩ :=
      exists_eqOn_const_of_modelSpace_eq_bot hΘ (Submodule.finrank_eq_zero.1 hn)
    exact ⟨c, Fin.elim0, hc, fun i ↦ i.elim0, fun z hz ↦ by simpa using he hz⟩
  | succ n ih =>
    have : Nontrivial (modelSpace Θ) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨a, ha, hΘa⟩ := exists_zero_of_finiteDimensional hΘ
    obtain ⟨Θ₁, hΘ₁, he⟩ := hΘ.exists_eq_blaschke_mul ha hΘa
    obtain ⟨hiff, hadd⟩ := finrank_modelSpace_blaschke_mul hΘ₁ ha he
    have hfin : FiniteDimensional ℂ (modelSpace Θ₁) := hiff.1 inferInstance
    have hrank : Module.finrank ℂ (modelSpace Θ₁) = n := by
      have := hadd hfin
      omega
    obtain ⟨c, b, hc, hb, hbe⟩ := ih hΘ₁ hrank
    refine ⟨c, Fin.cons a b, hc, Fin.cases (by simpa using ha) (by simpa using hb),
      fun z hz ↦ ?_⟩
    rw [he z hz, hbe hz]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

end ReverseCarleson

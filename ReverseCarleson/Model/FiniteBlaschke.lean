/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Dimension
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# Finite Blaschke products and the measure `δ₀`

If `Θ` is a finite Blaschke product of degree at least two, the reproducing kernel thesis fails for
the measure `δ₀`. In degree one it holds for every measure.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

private theorem one_sub_prod_le {ι : Type*} (t : Finset ι) (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i ≤ 1) : 1 - ∏ i ∈ t, x i ≤ ∑ i ∈ t, (1 - x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : ∏ i ∈ t, x i ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ h0 j) fun j _ ↦ h1 j
    nlinarith [h0 i, h1 i]

/-- One minus the squared modulus of a Blaschke factor, divided by `1 - |w|²`, is bounded. -/
private theorem one_sub_norm_sq_factor_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 - ‖(w - a) / (1 - conj a * w)‖ ^ 2 ≤ (1 + ‖a‖) / (1 - ‖a‖) * (1 - ‖w‖ ^ 2) := by
  have ha1 : 0 < 1 - ‖a‖ := sub_pos.2 ha
  have hw0 : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hw.le)
  have hd : 1 - ‖a‖ ≤ ‖1 - conj a * w‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, Complex.norm_conj]
    exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) hw.le) _
  have hd0 : 0 < ‖1 - conj a * w‖ := ha1.trans_le hd
  have hid : Complex.normSq (1 - conj a * w) - Complex.normSq (w - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  simp only [Complex.normSq_eq_norm_sq] at hid
  have he : 1 - ‖(w - a) / (1 - conj a * w)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - conj a * w‖ ^ 2 := by
    rw [norm_div, div_pow, ← hid, sub_div, div_self (pow_ne_zero 2 hd0.ne')]
  have h2 : (1 + ‖a‖) / (1 - ‖a‖) * (1 - ‖w‖ ^ 2) =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 - ‖a‖) ^ 2 := by
    field_simp
    ring
  rw [he, h2]
  refine div_le_div_of_nonneg_left (mul_nonneg ?_ hw0) (pow_pos ha1 2)
    (pow_le_pow_left₀ ha1.le hd 2)
  exact sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) ha.le)

/-- A finite Blaschke product of positive degree has modulus less than one at the origin. -/
private theorem norm_apply_zero_lt_one {n : ℕ} (hn : 1 ≤ n) (hΘ : IsFiniteBlaschke Θ n) :
    ‖Θ 0‖ < 1 := by
  obtain ⟨c, a, hc, ha, he⟩ := hΘ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [he (show (0 : ℂ) ∈ ball (0 : ℂ) 1 by simp)]
  simp only [mul_zero, sub_zero, div_one, zero_sub, norm_mul, hc, one_mul, norm_prod, norm_neg,
    Fin.prod_univ_succ]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (ha _).le)).trans_lt (ha 0)

/-- Stated for an arbitrary space: on `modelSpace Θ` the two additive structures are not found
to agree by instance resolution. -/
private theorem exists_ne_zero_map_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] ℂ) (h : 2 ≤ Module.finrank ℂ V) :
    ∃ f : V, f ≠ 0 ∧ L f = 0 := by
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; omega)
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hker
  exact ⟨f, hf0, hf⟩

/-- For a finite Blaschke product of degree at least two and `μ = δ₀`: `μ` is a Carleson measure for
`K_Θ`, the reverse inequality holds for the reproducing kernels, and it fails in `K_Θ`.
Here `‖f‖_{L²(δ₀)} = |f(0)|`. -/
theorem finiteBlaschke_dirac {n : ℕ} (hn : 2 ≤ n) (hΘ : IsFiniteBlaschke Θ n) :
    (∀ f : modelSpace Θ, ‖(f : HardySpace).diskFunction 0‖ ≤ ‖f‖) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k →
        C * ‖k‖ ≤ ‖(k : HardySpace).diskFunction 0‖) ∧
      ∃ f : modelSpace Θ, f ≠ 0 ∧ (f : HardySpace).diskFunction 0 = 0 := by
  have hinner := hΘ.isInner
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hΘ0 := norm_apply_zero_lt_one (one_le_two.trans hn) hΘ
  obtain ⟨hfin, hrank⟩ := hΘ.finrank_modelSpace
  refine ⟨fun f ↦ ?_, ?_, ?_⟩
  · simpa using (f : HardySpace).norm_diskFunction_le (w := 0) (by simp)
  · obtain ⟨c, a, hc, ha, he⟩ := hΘ
    set M : ℝ := ∑ i, (1 + ‖a i‖) / (1 - ‖a i‖) with hM
    have hd : 0 < √M + 1 := by positivity
    refine ⟨(1 - ‖Θ 0‖) / (√M + 1), div_pos (sub_pos.2 hΘ0) hd, fun w hw k hk ↦ ?_⟩
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hwpos : 0 < 1 - ‖w‖ ^ 2 := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hw1 two_ne_zero)
    have hkM : ‖k‖ ^ 2 ≤ M := by
      rw [hk.norm_sq hinner hw, div_le_iff₀ hwpos, he hw]
      simp only [norm_mul, hc, one_mul, norm_prod, ← Finset.prod_pow]
      rw [hM, Finset.sum_mul]
      refine (one_sub_prod_le _ _ (fun i ↦ sq_nonneg _) fun i ↦ ?_).trans
        (Finset.sum_le_sum fun i _ ↦ one_sub_norm_sq_factor_le (ha i) hw1)
      refine pow_le_one₀ (norm_nonneg _) ?_
      rw [← blaschkeFactor_of_norm_lt_one (ha i)]
      exact norm_blaschkeFactor_le_one (ha i).le hw1.le
    have hk0 : 1 - ‖Θ 0‖ ≤ ‖(k : HardySpace).diskFunction 0‖ := by
      rw [hk h0, modelKernel]
      simp only [mul_zero, sub_zero, div_one]
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_one, norm_mul, Complex.norm_conj]
      exact sub_le_sub_left
        (mul_le_of_le_one_left (norm_nonneg _) (hinner.norm_le_one w hw)) _
    refine le_trans ?_ hk0
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    refine mul_le_mul_of_nonneg_left ?_ (sub_pos.2 hΘ0).le
    exact (Real.le_sqrt_of_sq_le hkM).trans (le_add_of_nonneg_right zero_le_one)
  · set L : modelSpace Θ →ₗ[ℂ] ℂ :=
      (HardySpace.diskEvaluation ⟨0, h0⟩).toLinearMap ∘ₗ (modelSpace Θ).subtype with hL
    obtain ⟨f, hf0, hf⟩ : ∃ f : modelSpace Θ, f ≠ 0 ∧ L f = 0 :=
      @exists_ne_zero_map_eq_zero (modelSpace Θ) (Submodule.addCommGroup _) (modelSpace Θ).module
        _ L (hn.trans_eq hrank.symm)
    refine ⟨f, hf0, ?_⟩
    simpa [hL, HardySpace.diskEvaluation_apply] using hf

/-- In degree one the reproducing kernel thesis holds: an inequality `C ‖k‖ ≤ N k`, for a seminorm
`N` and all the reproducing kernels, holds for all the functions of `K_Θ`. -/
theorem reverse_of_degree_one (hΘ : IsFiniteBlaschke Θ 1) (N : Seminorm ℂ (modelSpace Θ)) {C : ℝ}
    (h : ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k → C * ‖k‖ ≤ N k)
    (f : modelSpace Θ) : C * ‖f‖ ≤ N f := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hinner := hΘ.isInner
  obtain ⟨-, hrank⟩ := hΘ.finrank_modelSpace
  obtain ⟨k, hk, -⟩ := exists_isModelKernel hinner h0
  have hk0 : k ≠ 0 := by
    intro hk0
    have h1 := hk.norm_sq hinner h0
    have h2 : ‖Θ 0‖ ^ 2 < 1 :=
      pow_lt_one₀ (norm_nonneg _) (norm_apply_zero_lt_one le_rfl hΘ) two_ne_zero
    have h3 : ‖k‖ = 0 := by
      rw [hk0]
      change ‖(0 : HardySpace)‖ = 0
      exact norm_zero
    rw [h3, norm_zero] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one] at h1
    linarith
  obtain ⟨t, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' k hk0).1 hrank f
  have ht : ‖t • k‖ = ‖t‖ * ‖k‖ := by
    change ‖t • (k : HardySpace)‖ = ‖t‖ * ‖(k : HardySpace)‖
    exact norm_smul _ _
  rw [ht, map_smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h 0 h0 k hk) (norm_nonneg _)

end ReverseCarleson

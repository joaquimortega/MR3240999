/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import AnalysisToolkit.PaleyWiener.Lattice

/-!
# The perturbed integers are a minimal sampling sequence

The points `pwPointZero n` (the points `n ± 1/8` of the example, with `0` added) form a complete
interpolating sequence for the Paley–Wiener space `PW_π`; in particular they are sampling, and they
stop being sampling when any one of them is removed. This is the case of the Kadets–Ingham theorem
used in the Remark of Section 2 of Hartmann, Massaneda, Nicolau and Ortega-Cerdà, *Reverse Carleson
measures in Hardy spaces* (MR3240999).

It is proved by perturbing the orthonormal basis of exponentials: the sampling operator differs
from the unitary one by an operator of norm at most `e^{π/8} - 1 < 1`.

## Implementation notes

* The series `A - U = ∑_{k ≥ 1} D^k U M^k / k!` is not summed as a series of operators. Each value
  `(A - U)φ(n)` is dominated by the `n`-th entry of one vector of `ℓ²(ℤ)` of norm at most `κ ‖φ‖`
  (the sum of the vectors `8^{-k} |U M^k φ| / k!`).
* The interpolation on the integers is the toolkit's `exists_hilbertBasis_paleyWienerFunction`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

/-- The points of the example are within `1/8` of the integers. -/
theorem abs_pwPoint_sub_le (n : ℤ) : |pwPoint n - n| ≤ 1 / 8 := by
  unfold pwPoint
  split_ifs
  · rw [add_sub_cancel_left, abs_of_nonneg (by norm_num)]
  · rw [show (n : ℝ) - 1 / 8 - n = -(1 / 8) by ring, abs_neg, abs_of_nonneg (by norm_num)]

private theorem enorm_sq_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For `f` in `L²` of the real line, `lineNormSq f` is the integral of `|f|²`. -/
theorem lineNormSq_eq_ofReal_integral {f : ℂ → ℂ} (hf : MemLp (fun x : ℝ ↦ f x) 2) :
    lineNormSq f = ENNReal.ofReal (∫ x : ℝ, ‖f x‖ ^ 2) := by
  have hint : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  unfold lineNormSq
  simp_rw [enorm_sq_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]

/-- The sequence of the example with the point `0` added. -/
def pwPointZero (n : ℤ) : ℝ := if n = 0 then 0 else pwPoint n

/-- The points of `S ∪ {0}` are within `1/8` of the integers. -/
private theorem abs_pwPointZero_sub_le (n : ℤ) : |pwPointZero n - n| ≤ 1 / 8 := by
  unfold pwPointZero
  split_ifs with h
  · simp [h]
  · exact abs_pwPoint_sub_le n

/-- The constant of the perturbation. -/
private def kappa : ℝ := Real.exp (π / 8) - 1

private theorem kappa_nonneg : 0 ≤ kappa :=
  sub_nonneg.2 (Real.one_le_exp (by positivity))

private theorem kappa_lt_one : kappa < 1 := by
  have h : π / 8 < Real.log 2 := by
    linarith [Real.pi_lt_four, Real.log_two_gt_d9]
  have := Real.exp_lt_exp.2 h
  rw [Real.exp_log two_pos] at this
  unfold kappa
  linarith

private theorem hasSum_kappa :
    HasSum (fun k : ℕ ↦ (π / 8) ^ (k + 1) / (k + 1).factorial) kappa := by
  have h : HasSum (fun k : ℕ ↦ (π / 8) ^ k / k.factorial) (Real.exp (π / 8)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (π / 8)
  have h' := (hasSum_nat_add_iff' 1).2 h
  simpa [kappa] using h'

/-- The space `L²(-π, π)` of the densities. -/
private abbrev Dens : Type := Lp ℂ 2 (volume.restrict (Ioc (-π) π))

private theorem memLp_pow_mul (φ : Dens) (k : ℕ) :
    MemLp (fun s : ℝ ↦ (Complex.I * s) ^ k * φ s) 2 (volume.restrict (Ioc (-π) π)) := by
  refine (Lp.memLp φ).of_le_mul (c := π ^ k)
    ((by fun_prop : Continuous fun s : ℝ ↦ (Complex.I * s) ^ k).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable φ)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact abs_le.2 ⟨hs.1.le, hs.2⟩

private theorem intervalIntegrable_dens (φ : Dens) : IntervalIntegrable φ volume (-π) π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self Real.pi_pos.le)]
  exact (Lp.memLp φ).integrable one_le_two

/-- The density multiplied `k` times by `is`. -/
private def mulPow (k : ℕ) (φ : Dens) : Dens := (memLp_pow_mul φ k).toLp _

private theorem norm_mulPow_le (k : ℕ) (φ : Dens) : ‖mulPow k φ‖ ≤ π ^ k * ‖φ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(memLp_pow_mul φ k).coeFn_toLp,
    ae_restrict_mem (measurableSet_Ioc (a := -π) (b := π))] with s h hs
  rw [mulPow, h, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  gcongr
  exact abs_le.2 ⟨hs.1.le, hs.2⟩

/-- The Taylor expansion of the values at a perturbed point. -/
private theorem hasSum_paleyWienerFunction_add (φ : Dens) (x δ : ℝ) :
    HasSum (fun k : ℕ ↦ (δ : ℂ) ^ k / k.factorial *
        paleyWienerFunction π (mulPow k φ) (x : ℂ))
      (paleyWienerFunction π φ ((x + δ : ℝ) : ℂ)) := by
  have hπ : -π ≤ π := neg_le_self Real.pi_pos.le
  have hterm (k : ℕ) : (δ : ℂ) ^ k / k.factorial * paleyWienerFunction π (mulPow k φ) (x : ℂ)
      = ∫ s in -π..π, φ s * Complex.exp (Complex.I * s * x) *
          ((Complex.I * s * δ) ^ k / k.factorial) := by
    rw [show paleyWienerFunction π (mulPow k φ)
        = paleyWienerFunction π (fun s : ℝ ↦ (Complex.I * s) ^ k * φ s) from
      paleyWienerFunction_congr_ae_restrict Real.pi_pos.le (memLp_pow_mul φ k).coeFn_toLp,
      paleyWienerFunction_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [mul_pow]
    ring
  simp_rw [hterm]
  rw [paleyWienerFunction_def]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k s ↦ ‖φ s‖ * ((π * |δ|) ^ k / k.factorial)) (fun k ↦ ?_) (fun k ↦ ?_) ?_ ?_ ?_
  · rw [uIoc_of_le hπ]
    exact ((Lp.aestronglyMeasurable φ).mul
      (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (Complex.I * s * x)).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun s : ℝ ↦
        (Complex.I * s * δ) ^ k / (k.factorial : ℂ)).aestronglyMeasurable
  · refine .of_forall fun s hs ↦ ?_
    rw [uIoc_of_le hπ] at hs
    have h1 : ‖Complex.exp (Complex.I * s * x)‖ = 1 := by
      simp [Complex.norm_exp]
    rw [norm_mul, norm_mul, h1, mul_one, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      Real.norm_eq_abs]
    gcongr
    exact abs_le.2 ⟨hs.1.le, hs.2⟩
  · exact .of_forall fun s _ ↦ (Real.summable_pow_div_factorial _).mul_left _
  · simp_rw [tsum_mul_left]
    exact (intervalIntegrable_dens φ).norm.mul_const _
  · refine .of_forall fun s _ ↦ ?_
    have h : HasSum (fun k : ℕ ↦ (Complex.I * s * δ) ^ k / k.factorial)
        (Complex.exp (Complex.I * s * δ)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have h' := h.mul_left (φ s * Complex.exp (Complex.I * s * x))
    rwa [mul_assoc (φ s), ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add] at h'

/-- The normalizing constant `(2π)^{-1/2}`. -/
private def cst : ℂ := (√(2 * π) : ℂ)⁻¹

private theorem cst_ne_zero : cst ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.two_pi_pos))

private theorem norm_cst_sq : ‖cst‖ ^ 2 = (2 * π)⁻¹ := by
  rw [cst, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt Real.two_pi_pos.le]

/-- **The perturbation estimate**: the values on `S ∪ {0}` differ from the coordinates in the
basis of exponentials by at most `κ ‖φ‖` in `ℓ²`. -/
private theorem sum_norm_sq_sub_le
    (U : Dens ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
    (hU : ∀ (φ : Dens) (n : ℤ), U φ n = cst * paleyWienerFunction π φ ((n : ℝ) : ℂ))
    (φ : Dens) (F : Finset ℤ) :
    ∑ n ∈ F, ‖cst * paleyWienerFunction π φ (pwPointZero n) - U φ n‖ ^ 2
      ≤ (kappa * ‖φ‖) ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem (k : ℕ) : Memℓp (fun n : ℤ ↦ ‖U (mulPow (k + 1) φ) n‖) 2 :=
    memℓp_gen (by simpa using (lp.memℓp (U (mulPow (k + 1) φ))).summable h2)
  set g : ℕ → lp (fun _ : ℤ ↦ ℝ) 2 := fun k ↦
    ((1 / 8 : ℝ) ^ (k + 1) / (k + 1).factorial) • ⟨_, hmem k⟩ with hg
  have hnorm (k : ℕ) : ‖g k‖ ≤ (π / 8) ^ (k + 1) / (k + 1).factorial * ‖φ‖ := by
    have h1 : ‖(⟨_, hmem k⟩ : lp (fun _ : ℤ ↦ ℝ) 2)‖ = ‖U (mulPow (k + 1) φ)‖ := by
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      simp only [norm_norm]
    rw [hg]
    simp only
    rw [norm_smul, h1, U.norm_map, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_mulPow_le _ _) (by positivity)).trans_eq ?_
    rw [show π / 8 = 1 / 8 * π by ring, mul_pow (1 / 8 : ℝ)]
    ring
  have hs : Summable fun k ↦ ‖g k‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm (hasSum_kappa.summable.mul_right _)
  set G := ∑' k, g k
  have hGn : ‖G‖ ≤ kappa * ‖φ‖ :=
    (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_le_tsum hnorm (hasSum_kappa.summable.mul_right _)).trans_eq
        (hasSum_kappa.mul_right _).tsum_eq)
  have hpt (n : ℤ) : ‖cst * paleyWienerFunction π φ (pwPointZero n) - U φ n‖ ≤ G n := by
    set δ := pwPointZero n - n with hδ
    have hx : pwPointZero n = n + δ := by rw [hδ]; ring
    have h0 : mulPow 0 φ = φ := by
      refine Lp.ext ?_
      filter_upwards [(memLp_pow_mul φ 0).coeFn_toLp] with s h
      rw [mulPow, h, pow_zero, one_mul]
    have h1 := (hasSum_paleyWienerFunction_add φ (n : ℝ) δ).mul_left cst
    rw [← hx, ← hasSum_nat_add_iff' 1] at h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, h0, ← hU] at h1
    have hGs : HasSum (fun k ↦ g k n) (G n) :=
      (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 n).hasSum hs.of_norm.hasSum
    rw [← h1.tsum_eq]
    refine tsum_of_norm_bounded hGs fun k ↦ ?_
    have h3 : cst * ((δ : ℂ) ^ (k + 1) / (k + 1).factorial *
          paleyWienerFunction π (mulPow (k + 1) φ) ((n : ℝ) : ℂ))
        = (δ : ℂ) ^ (k + 1) / (k + 1).factorial * U (mulPow (k + 1) φ) n := by
      rw [hU]; ring
    have h4 : g k n = (1 / 8 : ℝ) ^ (k + 1) / (k + 1).factorial * ‖U (mulPow (k + 1) φ) n‖ :=
      rfl
    rw [h3, h4, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs]
    gcongr
    exact abs_pwPointZero_sub_le n
  have h5 := lp.sum_rpow_le_norm_rpow h2 G F
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h5
  calc ∑ n ∈ F, ‖cst * paleyWienerFunction π φ (pwPointZero n) - U φ n‖ ^ 2
      ≤ ∑ n ∈ F, ‖G n‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (hpt n).trans (le_abs_self _)
    _ ≤ ‖G‖ ^ 2 := h5
    _ ≤ (kappa * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGn 2

/-- The sampling operator on `S ∪ {0}` is an isomorphism of `L²(-π, π)` onto `ℓ²(ℤ)`. -/
private theorem exists_samplingEquiv :
    ∃ A : Dens ≃ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
      (∀ (φ : Dens) (n : ℤ), A φ n = cst * paleyWienerFunction π φ (pwPointZero n)) ∧
      ∀ φ, (1 - kappa) * ‖φ‖ ≤ ‖A φ‖ ∧ ‖A φ‖ ≤ (1 + kappa) * ‖φ‖ := by
  obtain ⟨e, he⟩ := AnalysisToolkit.exists_hilbertBasis_paleyWienerFunction Real.pi_pos 0
  set U := e.repr
  have hU (φ : Dens) (n : ℤ) : U φ n = cst * paleyWienerFunction π φ ((n : ℝ) : ℂ) := by
    rw [he φ n, cst, div_self Real.pi_ne_zero, mul_one, zero_add, Complex.ofReal_intCast]
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum (φ : Dens) (F : Finset ℤ) :
      ∑ n ∈ F, ‖cst * paleyWienerFunction π φ (pwPointZero n) - U φ n‖ ^ (2 : ℝ≥0∞).toReal
        ≤ (kappa * ‖φ‖) ^ (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using sum_norm_sq_sub_le U hU φ F
  have hmem (φ : Dens) :
      Memℓp (fun n ↦ cst * paleyWienerFunction π φ (pwPointZero n) - U φ n) 2 :=
    memℓp_gen' (hsum φ)
  have hadd (φ ψ : Dens) : paleyWienerFunction π (φ + ψ : Dens)
      = paleyWienerFunction π φ + paleyWienerFunction π ψ := by
    rw [← paleyWienerFunction_add (intervalIntegrable_dens φ)
      (intervalIntegrable_dens ψ)]
    exact paleyWienerFunction_congr_ae_restrict Real.pi_pos.le (Lp.coeFn_add _ _)
  have hsmul (a : ℂ) (φ : Dens) : paleyWienerFunction π (a • φ : Dens)
      = a • paleyWienerFunction π φ := by
    rw [← paleyWienerFunction_smul]
    exact paleyWienerFunction_congr_ae_restrict Real.pi_pos.le (Lp.coeFn_smul _ _)
  let E : Dens →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    { toFun := fun φ ↦ ⟨_, hmem φ⟩
      map_add' := fun φ ψ ↦ by
        refine lp.ext (funext fun n ↦ ?_)
        change cst * paleyWienerFunction π (φ + ψ : Dens) (pwPointZero n) - U (φ + ψ) n
          = (cst * paleyWienerFunction π φ (pwPointZero n) - U φ n)
            + (cst * paleyWienerFunction π ψ (pwPointZero n) - U ψ n)
        rw [hadd, map_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
        ring
      map_smul' := fun a φ ↦ by
        refine lp.ext (funext fun n ↦ ?_)
        change cst * paleyWienerFunction π (a • φ : Dens) (pwPointZero n) - U (a • φ) n
          = a * (cst * paleyWienerFunction π φ (pwPointZero n) - U φ n)
        rw [hsmul, map_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
  have hE (φ : Dens) : ‖E φ‖ ≤ kappa * ‖φ‖ :=
    lp.norm_le_of_forall_sum_le h2 (mul_nonneg kappa_nonneg (norm_nonneg _)) (hsum φ)
  set T : Dens →L[ℂ] Dens :=
    (U.symm.toContinuousLinearEquiv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] Dens).comp
      (E.mkContinuous kappa hE)
  have hTn : ‖-T‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt (T.opNorm_le_bound kappa_nonneg fun φ ↦ ?_) kappa_lt_one
    change ‖U.symm (E φ)‖ ≤ _
    rw [U.symm.norm_map]
    exact hE φ
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hTn
  let B : Dens ≃L[ℂ] Dens := ContinuousLinearEquiv.ofUnit u
  have hA (φ : Dens) : U (B φ) = U φ + E φ := by
    have h : B φ = φ + U.symm (E φ) := by
      change (u : Dens →L[ℂ] Dens) φ = _
      rw [hu, sub_neg_eq_add]
      rfl
    rw [h, map_add, U.apply_symm_apply]
  refine ⟨B.toLinearEquiv.trans U.toLinearEquiv, fun φ n ↦ ?_, fun φ ↦ ?_⟩
  · change U (B φ) n = _
    rw [hA, lp.coeFn_add, Pi.add_apply]
    change U φ n + (cst * paleyWienerFunction π φ (pwPointZero n) - U φ n) = _
    ring
  · change _ ≤ ‖U (B φ)‖ ∧ ‖U (B φ)‖ ≤ _
    rw [hA]
    have h1 := norm_sub_le (U φ + E φ) (E φ)
    have h3 := norm_add_le (U φ) (E φ)
    rw [add_sub_cancel_right, U.norm_map] at h1
    rw [U.norm_map] at h3
    have h4 := hE φ
    constructor <;> linarith

/-- The square of the norm of a Paley–Wiener transform. -/
private theorem lineNormSq_paleyWienerFunction (φ : Dens) :
    lineNormSq (paleyWienerFunction π φ) = ENNReal.ofReal (2 * π * ‖φ‖ ^ 2) := by
  rw [lineNormSq_eq_ofReal_integral (memLp_paleyWienerFunction Real.pi_pos.le (Lp.memLp φ)),
    integral_norm_paleyWienerFunction_sq Real.pi_pos.le (Lp.memLp φ),
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), Lp.integral_norm_sq_eq_norm_sq]

/-- Every function of `PW_π` is the transform of an element of `L²(-π, π)`. -/
private theorem exists_dens {f : ℂ → ℂ} (hf : f ∈ AnalysisToolkit.paleyWienerLp π 2) :
    ∃ φ : Dens, paleyWienerFunction π φ = f := by
  obtain ⟨φ, hφ, rfl⟩ := (AnalysisToolkit.mem_paleyWienerLp_two_iff Real.pi_pos.le).1 hf
  exact ⟨hφ.toLp φ, paleyWienerFunction_congr_ae_restrict Real.pi_pos.le hφ.coeFn_toLp⟩

private theorem paleyWienerFunction_dens_mem (φ : Dens) :
    paleyWienerFunction π φ ∈ AnalysisToolkit.paleyWienerLp π 2 :=
  AnalysisToolkit.paleyWienerFunction_mem_paleyWienerLp Real.pi_pos.le (Lp.memLp _)

/-- Away from `0` the points of `S ∪ {0}` are the points of the example. -/
theorem pwPointZero_of_ne {n : ℤ} (hn : n ≠ 0) : pwPointZero n = pwPoint n := by
  rw [pwPointZero, ite_eq_right hn]

/-- The values on the sequence `S ∪ {0}` can be prescribed in `ℓ²`, with uniqueness and with
equivalence of norms: the sequence is complete interpolating for `PW_π`. -/
theorem exists_unique_interpolation_pwPointZero {v : ℤ → ℂ} (hv : Summable fun n ↦ ‖v n‖ ^ 2) :
    ∃! f : ℂ → ℂ, f ∈ AnalysisToolkit.paleyWienerLp π 2 ∧ ∀ n, f (pwPointZero n) = v n := by
  obtain ⟨A, hA, -⟩ := exists_samplingEquiv
  have hv' : Memℓp v 2 := memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two])
  set w : lp (fun _ : ℤ ↦ ℂ) 2 := cst • ⟨v, hv'⟩
  have hwn (n : ℤ) : w n = cst * v n := rfl
  refine ⟨paleyWienerFunction π (A.symm w), ⟨paleyWienerFunction_dens_mem _, fun n ↦ ?_⟩, ?_⟩
  · have h := hA (A.symm w) n
    rw [A.apply_symm_apply, hwn] at h
    exact (mul_left_cancel₀ cst_ne_zero h).symm
  · rintro g ⟨hg, hgv⟩
    obtain ⟨φ, rfl⟩ := exists_dens hg
    have h : A φ = w := by
      refine lp.ext (funext fun n ↦ ?_)
      rw [hA, hgv, hwn]
    rw [← h, A.symm_apply_apply]

/-- The sequence `S ∪ {0}` is sampling for `PW_π` (Kadets–Ingham). -/
theorem isSamplingPW_pwPointZero : IsSamplingPW pwPointZero := by
  obtain ⟨A, hA, hAn⟩ := exists_samplingEquiv
  have h1κ : 0 < 1 - kappa := sub_pos.2 kappa_lt_one
  refine ⟨(1 - kappa) ^ 2, (1 + kappa) ^ 2, pow_pos h1κ 2, fun f hf ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := exists_dens hf
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : HasSum (fun n ↦ ‖A φ n‖ ^ 2) (‖A φ‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm h2 (A φ)
  have hs' : HasSum (fun n ↦ ‖paleyWienerFunction π φ (pwPointZero n)‖ ^ 2)
      (2 * π * ‖A φ‖ ^ 2) := by
    refine (hs.mul_left (2 * π)).congr_fun fun n ↦ ?_
    rw [hA, norm_mul, mul_pow, norm_cst_sq, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have ht : ∑' n, ‖paleyWienerFunction π φ (pwPointZero n)‖ₑ ^ 2
      = ENNReal.ofReal (2 * π * ‖A φ‖ ^ 2) := by
    simp_rw [enorm_sq_eq_ofReal]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs'.summable, hs'.tsum_eq]
  rw [ht, lineNormSq_paleyWienerFunction, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  constructor <;> refine ENNReal.ofReal_le_ofReal ?_ <;> rw [mul_left_comm, ← mul_pow] <;>
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) Real.two_pi_pos.le
  · exact mul_nonneg h1κ.le (norm_nonneg _)
  · exact (hAn φ).1
  · exact norm_nonneg _
  · exact (hAn φ).2

/-- There is a non-zero function of `PW_π` that vanishes at all the points of `S ∪ {0}` but one. -/
theorem exists_vanishing_pwPointZero (m : ℤ) :
    ∃ f ∈ AnalysisToolkit.paleyWienerLp π 2,
      lineNormSq f ≠ 0 ∧ ∀ n, n ≠ m → f (pwPointZero n) = 0 := by
  have hv : Summable fun n : ℤ ↦ ‖(Pi.single m 1 : ℤ → ℂ) n‖ ^ 2 := by
    refine summable_of_ne_finset_zero (s := {m}) fun n hn ↦ ?_
    simp [Finset.notMem_singleton.1 hn]
  obtain ⟨f, ⟨hf, hfv⟩, -⟩ := exists_unique_interpolation_pwPointZero hv
  refine ⟨f, hf, fun h0 ↦ ?_, fun n hn ↦ by rw [hfv, Pi.single_eq_of_ne hn]⟩
  obtain ⟨c, C, -, h⟩ := isSamplingPW_pwPointZero
  have h1 := (le_tsum (f := fun n : ℤ ↦ ‖f (pwPointZero n)‖ₑ ^ 2) m).trans (h f hf).2
  rw [h0, mul_zero, hfv, Pi.single_eq_same] at h1
  simp at h1

/-- The sequence `S ∪ {0}` is a minimal sampling sequence: it is not sampling if any one of its
points is removed. -/
theorem not_isSamplingPW_removed (m : ℤ) :
    ¬ IsSamplingPW (fun n : {n : ℤ // n ≠ m} ↦ pwPointZero n) := by
  rintro ⟨c, C, hc, h⟩
  obtain ⟨f, hf, h0, hfv⟩ := exists_vanishing_pwPointZero m
  have h1 := (h f hf).1
  have h2 : ∑' n : {n : ℤ // n ≠ m}, ‖f (pwPointZero n)‖ₑ ^ 2 = 0 := by
    refine tsum_eq_zero_iff.2 fun n ↦ ?_
    simp [hfv n n.property]
  rw [h2, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h1
  exact h1.elim (fun h ↦ absurd h hc.not_ge) h0

end ReverseCarleson

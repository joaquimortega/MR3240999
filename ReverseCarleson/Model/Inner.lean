/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import TauCeti.Analysis.Fourier.Hardy.HarmonicMajorant
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

/-!
# Multiplication by an inner function and the model space

Multiplication by an inner function is an isometry of `H²`; `K_Θ` is the orthogonal complement of
its range. The reproducing kernels of `K_Θ`, and the formula for the norm of `f / (1 - conj a Θ)`
that is behind the Clark measures and the Crofoot transform.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- The product of a function of `H²` and a bounded holomorphic function is in `H²`. -/
theorem exists_mul_bounded {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ M) (h : HardySpace) :
    ∃ g : HardySpace, EqOn g.diskFunction (fun z ↦ G z * h.diskFunction z) (ball 0 1) ∧
      ‖g‖ ≤ M * ‖h‖ := by
  sorry

/-- Multiplication by an inner function is an isometry of `H²`. -/
theorem exists_innerMul (hΘ : IsInner Θ) :
    ∃ T : HardySpace →ₗᵢ[ℂ] HardySpace, ∀ h : HardySpace,
      EqOn (T h).diskFunction (fun z ↦ Θ z * h.diskFunction z) (ball 0 1) := by
  sorry

/-- Multiplication by the inner function `Θ`, as an isometry of `H²`. -/
def innerMul (hΘ : IsInner Θ) : HardySpace →ₗᵢ[ℂ] HardySpace := (exists_innerMul hΘ).choose

/-- The holomorphic function of `innerMul hΘ h` is `Θ h`. -/
theorem diskFunction_innerMul (hΘ : IsInner Θ) (h : HardySpace) :
    EqOn (innerMul hΘ h).diskFunction (fun z ↦ Θ z * h.diskFunction z) (ball 0 1) :=
  (exists_innerMul hΘ).choose_spec h

/-- The model space is the orthogonal complement of `Θ H²`. -/
theorem mem_modelSpace_iff (hΘ : IsInner Θ) {f : HardySpace} :
    f ∈ modelSpace Θ ↔ ∀ h : HardySpace, ⟪innerMul hΘ h, f⟫_ℂ = 0 := by
  sorry

/-- The reproducing kernel of the model space. -/
theorem exists_isModelKernel (hΘ : IsInner Θ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ k : modelSpace Θ, IsModelKernel Θ w k ∧
      ∀ f : modelSpace Θ, ⟪k, f⟫_ℂ = (f : HardySpace).diskFunction w := by
  sorry

/-- The norm of the reproducing kernel of the model space. -/
theorem IsModelKernel.norm_sq (hΘ : IsInner Θ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {k : modelSpace Θ} (hk : IsModelKernel Θ w k) :
    ‖k‖ ^ 2 = (1 - ‖Θ w‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
  sorry

/-- For `f` in the model space and `|a| < 1`, `(1 - |a|²) ‖f / (1 - conj a Θ)‖² = ‖f‖²`. -/
theorem exists_div_one_sub_mul (hΘ : IsInner Θ) {a : ℂ} (ha : ‖a‖ < 1) {f : HardySpace}
    (hf : f ∈ modelSpace Θ) :
    ∃ g : HardySpace,
      EqOn g.diskFunction (fun z ↦ f.diskFunction z / (1 - conj a * Θ z)) (ball 0 1) ∧
      (1 - ‖a‖ ^ 2) * ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
  sorry

end ReverseCarleson

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Origin
public import ReverseCarleson.Model.Crofoot
public import ReverseCarleson.Model.Aleksandrov

/-!
# Theorem 3.1: failure of the reproducing kernel thesis in the model spaces
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- **Theorem 3.1**, for every inner function that is not a Blaschke product of degree at most two
(the final note of the paper). There are a finite measure `μ` on the circle and a bounded operator
`J : K_Θ → L²(μ)`, the embedding, such that:
* `J f` is the restriction of `f` to the circle if `f` is continuous on the closed disc (these
  functions are dense in `K_Θ`, `dense_continuous_modelSpace`, so `J` is unique);
* if `k` is a reproducing kernel, then `J k` is the radial limit of `k`, `μ`-almost everywhere;
* `C ‖k‖₂ ≤ ‖k‖_{L²(μ)}` for the reproducing kernels, inequality (3.1);
* there is a function `f ≠ 0` with `J f = 0`, with radial limit `0` `μ`-almost everywhere;
* there is no constant `C > 0` with `C ‖f‖₂ ≤ ‖f‖_{L²(μ)}` for the functions `f` of `K_Θ` that are
  continuous on the closed disc.

The paper writes `K_Θ ⊂ L²(μ)` and uses that every `f ∈ K_Θ` has boundary values `μ`-almost
everywhere (Poltoratski's theorem, reference [10] of the paper). We do not prove or claim this for a
general `f`: `J f` is defined by continuity from the functions that are continuous on the closed
disc, and it is identified with the radial limits of `f` only for those functions, for the
reproducing kernels and for the function `f` of the fourth part. -/
theorem theorem3_1_of_degree (hΘ : IsInner Θ) (hB : ∀ n ≤ 2, ¬ IsFiniteBlaschke Θ n) :
    ∃ (μ : Measure Circle) (_ : IsFiniteMeasure μ) (J : modelSpace Θ →L[ℂ] Lp ℂ 2 μ),
      (∀ (f : modelSpace Θ) (F : ℂ → ℂ), IsContinuousExtension (f : HardySpace) F →
        J f =ᵐ[μ] fun ζ : Circle ↦ F ζ) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k → ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (k : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 (J k ζ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k →
        C * ‖k‖ ≤ ‖J k‖) ∧
      (∃ f : modelSpace Θ, f ≠ 0 ∧ J f = 0 ∧ ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (f : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 0)) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : modelSpace Θ) (F : ℂ → ℂ),
        IsContinuousExtension (f : HardySpace) F → C * ‖f‖ ≤ ‖J f‖ := by
  sorry

/-- **Theorem 3.1** of the paper, with `K_Θ ⊂ L²(μ)` understood as the bounded operator `J`, for an
inner function that is not a finite Blaschke product (the unimodular constants are the Blaschke
products of degree `0`). See `theorem3_1_of_degree` for the meaning of each part and for what is not
claimed. -/
theorem theorem3_1 (hΘ : IsInner Θ) (hB : ∀ n, ¬ IsFiniteBlaschke Θ n) :
    ∃ (μ : Measure Circle) (_ : IsFiniteMeasure μ) (J : modelSpace Θ →L[ℂ] Lp ℂ 2 μ),
      (∀ (f : modelSpace Θ) (F : ℂ → ℂ), IsContinuousExtension (f : HardySpace) F →
        J f =ᵐ[μ] fun ζ : Circle ↦ F ζ) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k → ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (k : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 (J k ζ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : ℂ) 1, ∀ k : modelSpace Θ, IsModelKernel Θ w k →
        C * ‖k‖ ≤ ‖J k‖) ∧
      (∃ f : modelSpace Θ, f ≠ 0 ∧ J f = 0 ∧ ∀ᵐ ζ : Circle ∂μ,
        Tendsto (fun r : ℝ ↦ (f : HardySpace).diskFunction (r * ζ)) (𝓝[<] 1) (𝓝 0)) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ (f : modelSpace Θ) (F : ℂ → ℂ),
        IsContinuousExtension (f : HardySpace) F → C * ‖f‖ ≤ ‖J f‖ :=
  theorem3_1_of_degree hΘ fun n _ ↦ hB n

end ReverseCarleson

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Inner
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

/-!
# Clark measures

The Clark measure `σ` of an inner function `θ`, and the isometric embedding of `K_θ` in `L²(σ)`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {θ : ℂ → ℂ} {σ : Measure Circle}

/-- `σ` is the Clark measure of `θ`: `Re ((1 + θ) / (1 - θ))` is the Poisson integral of `σ`. -/
def IsClarkMeasure (θ : ℂ → ℂ) (σ : Measure Circle) : Prop :=
  IsFiniteMeasure σ ∧ ∀ z ∈ ball (0 : ℂ) 1,
    ((1 + θ z) / (1 - θ z)).re = ∫ ζ : Circle, (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2 ∂σ

/-- `G` is in the disc algebra. -/
def InDiscAlgebra (G : ℂ → ℂ) : Prop :=
  ContinuousOn G (closedBall 0 1) ∧ DifferentiableOn ℂ G (ball 0 1)

/-- Every inner function has a Clark measure (the measure `0` if `θ` is the constant `1`). -/
theorem exists_isClarkMeasure (hθ : IsInner θ) :
    ∃ σ : Measure Circle, IsClarkMeasure θ σ := by
  sorry

/-- The identity of Clark for the functions `f ∈ K_θ` with `z f = G₁ + G₂ θ`, where `G₁` and `G₂`
are in the disc algebra. -/
theorem IsClarkMeasure.integral_norm_sq (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ)
    {f : HardySpace} (hf : f ∈ modelSpace θ)
    {G₁ G₂ : ℂ → ℂ} (hG₁ : InDiscAlgebra G₁) (hG₂ : InDiscAlgebra G₂)
    (h : ∀ z ∈ ball (0 : ℂ) 1, z * f.diskFunction z = G₁ z + G₂ z * θ z) :
    ∫ ζ : Circle, ‖G₁ ζ + G₂ ζ‖ ^ 2 ∂σ = ‖f‖ ^ 2 := by
  sorry

/-- **Clark's embedding.** There is an isometry of `K_θ` in `L²(σ)` that gives the boundary values
of the functions `f` with `z f = G₁ + G₂ θ`; on the support of `σ` the values of `θ` are `1`. -/
theorem IsClarkMeasure.exists_embedding (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ) :
    ∃ J : modelSpace θ →ₗᵢ[ℂ] Lp ℂ 2 σ, ∀ (f : modelSpace θ) (G₁ G₂ : ℂ → ℂ),
      InDiscAlgebra G₁ → InDiscAlgebra G₂ →
      (∀ z ∈ ball (0 : ℂ) 1, z * (f : HardySpace).diskFunction z = G₁ z + G₂ z * θ z) →
      J f =ᵐ[σ] fun ζ : Circle ↦ conj (ζ : ℂ) * (G₁ ζ + G₂ ζ) := by
  sorry

end ReverseCarleson

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Clark
public import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Radial limits at almost every point of the Clark measure

The Clark measure is singular, and `θ` has radial limit `1` at almost every point of it.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {θ : ℂ → ℂ} {σ : Measure Circle}

/-- **Radial limits for the Clark measure**: `θ(r ζ) → 1` for `σ`-almost every `ζ`. -/
theorem IsClarkMeasure.ae_tendsto_radial (hθ : IsInner θ) (hσ : IsClarkMeasure θ σ) :
    ∀ᵐ ζ : Circle ∂σ, Tendsto (fun r : ℝ ↦ θ (r * ζ)) (𝓝[<] 1) (𝓝 1) := by
  sorry

end ReverseCarleson

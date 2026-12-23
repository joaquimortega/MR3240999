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
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {C : ℝ}

/-- A lower bound for the Carleson windows gives the same lower bound for the measure of the closed
arcs of the circle. -/
theorem le_measure_closedArc
    (h : ∀ I ℓ, IsArc I ℓ → ENNReal.ofReal (C * ℓ) ≤ μ (window I ℓ)) {a b : ℝ} (hab : a < b)
    (hb : b ≤ a + 2 * π) :
    ENNReal.ofReal (C * (b - a)) ≤ μ (circlePoint '' Icc a b) := by
  sorry

/-- **Theorem 2.1, (3) ⟹ (4)**, with the same constant. -/
theorem le_rnDeriv_of_le_window
    (h : ∀ I ℓ, IsArc I ℓ → ENNReal.ofReal (C * ℓ) ≤ μ (window I ℓ)) :
    ∀ᵐ z ∂arcLength, ENNReal.ofReal C ≤ (μ.restrict (sphere 0 1)).rnDeriv arcLength z := by
  sorry

/-- If `μ` satisfies the Carleson condition in the closed disc, then its restriction to the circle
is absolutely continuous, with bounded density. -/
theorem restrict_sphere_le_of_carleson
    (h : ∀ I ℓ, IsArc I ℓ → μ (window I ℓ) ≤ ENNReal.ofReal (C * ℓ)) :
    μ.restrict (sphere 0 1) ≤ ENNReal.ofReal C • arcLength := by
  sorry

end ReverseCarleson

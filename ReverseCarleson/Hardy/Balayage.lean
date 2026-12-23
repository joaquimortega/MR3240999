/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Hardy.Norm
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The balayage argument

The estimates of the functions `φ_h` (`balayage`) and the implication (2) ⟹ (3) of Theorem 2.1.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {p : ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]

/-- The functions `φ_h` are bounded on the closed disc, uniformly in `h` and in the arc. -/
theorem balayage_le (hp : 1 < p) :
    ∃ C : ℝ, ∀ I ℓ, IsArc I ℓ → ∀ h ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1,
      balayage p I h z ≤ ENNReal.ofReal C := by
  sorry

/-- The functions `φ_h` tend to zero at the points of the closed disc outside the closed arc. -/
theorem tendsto_balayage_zero (hp : 1 < p) {I : Set ℂ} {ℓ : ℝ} (hI : IsArc I ℓ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hzI : z ∉ closure I) :
    Tendsto (fun h ↦ balayage p I h z) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- The functions `φ_h` are bounded below on the closed arc. -/
theorem le_balayage (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ I ℓ, IsArc I ℓ → ∀ h, 0 < h → h ≤ ℓ → h ≤ 1 → ∀ z ∈ closure I,
      ENNReal.ofReal c ≤ balayage p I h z := by
  sorry

/-- **The inequality (2.1)**: the lower bound for the kernels, integrated over a window. -/
theorem le_lintegral_balayage (hp : 1 < p) {C : ℝ} (hC : 0 < C)
    (h : ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal C ≤ ∫⁻ z, ‖normalizedKernel p w z‖ₑ ^ p ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ I ℓ, IsArc I ℓ → ∀ h ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c * ℓ) ≤ ∫⁻ z, balayage p I h z ∂μ := by
  sorry

/-- **Theorem 2.1, (2) ⟹ (3).** -/
theorem exists_le_window (hp : 1 < p) (hμ : μ (closedBall 0 1)ᶜ = 0) {C : ℝ} (hC : 0 < C)
    (h : ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal C ≤ ∫⁻ z, ‖normalizedKernel p w z‖ₑ ^ p ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ I ℓ, IsArc I ℓ → ENNReal.ofReal (c * ℓ) ≤ μ (window I ℓ) := by
  sorry

end ReverseCarleson

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Dimension

/-!
# The Frostman shift and the Crofoot transform
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ} {a : ℂ}

/-- The Frostman shift `Θ_a = (Θ - a) / (1 - conj a Θ)`. -/
def frostmanShift (a : ℂ) (Θ : ℂ → ℂ) (z : ℂ) : ℂ := (Θ z - a) / (1 - conj a * Θ z)

/-- The Frostman shift of an inner function is an inner function. -/
theorem IsInner.frostmanShift (hΘ : IsInner Θ) (ha : ‖a‖ < 1) : IsInner (frostmanShift a Θ) := by
  sorry

/-- **The Crofoot transform**: `f ↦ √(1 - |a|²) f / (1 - conj a Θ)` is an isometry of `K_Θ` onto the
model space of the Frostman shift. -/
theorem exists_crofoot (hΘ : IsInner Θ) (ha : ‖a‖ < 1) :
    ∃ U : modelSpace Θ ≃ₗᵢ[ℂ] modelSpace (frostmanShift a Θ), ∀ f : modelSpace Θ,
      EqOn (U f : HardySpace).diskFunction
        (fun z ↦ (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) * (f : HardySpace).diskFunction z)
        (ball 0 1) := by
  sorry

/-- The Crofoot transform of the reproducing kernels, with the constant
`c_{a,w} = √(1 - |a|²) / (1 - a conj (Θ w))`. -/
theorem modelKernel_frostmanShift (hΘ : IsInner Θ) (ha : ‖a‖ < 1) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    modelKernel (frostmanShift a Θ) w z =
      (√(1 - ‖a‖ ^ 2) : ℂ) / (1 - conj a * Θ z) *
        ((√(1 - ‖a‖ ^ 2) : ℂ) / (1 - a * conj (Θ w)) * modelKernel Θ w z) := by
  sorry

/-- The Frostman shift does not change the property of being a Blaschke product of degree `n`. -/
theorem isFiniteBlaschke_frostmanShift_iff (hΘ : IsInner Θ) (ha : ‖a‖ < 1) (n : ℕ) :
    IsFiniteBlaschke (frostmanShift a Θ) n ↔ IsFiniteBlaschke Θ n := by
  sorry

end ReverseCarleson

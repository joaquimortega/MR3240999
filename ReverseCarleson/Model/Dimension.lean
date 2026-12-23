/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Inner

/-!
# The dimension of the model space

`K_Θ` has finite dimension `n` if and only if `Θ` is a Blaschke product of degree `n`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- A finite Blaschke product is an inner function. -/
theorem IsFiniteBlaschke.isInner {n : ℕ} (h : IsFiniteBlaschke Θ n) : IsInner Θ := by
  sorry

/-- The model space of a Blaschke product of degree `n` has dimension `n`. -/
theorem IsFiniteBlaschke.finrank_modelSpace {n : ℕ} (h : IsFiniteBlaschke Θ n) :
    FiniteDimensional ℂ (modelSpace Θ) ∧ Module.finrank ℂ (modelSpace Θ) = n := by
  sorry

/-- If the model space has finite dimension, the inner function is a finite Blaschke product. -/
theorem isFiniteBlaschke_of_finiteDimensional (hΘ : IsInner Θ)
    [FiniteDimensional ℂ (modelSpace Θ)] :
    IsFiniteBlaschke Θ (Module.finrank ℂ (modelSpace Θ)) := by
  sorry

end ReverseCarleson

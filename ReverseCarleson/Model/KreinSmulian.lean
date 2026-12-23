/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# The theorem of Krein and Smulian for subspaces of the dual of a separable space
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Krein–Smulian**, in the form that is used here. Let `X` be a separable Banach space and `V` a
subspace of its dual such that limits, at every point of `X`, of bounded sequences of `V` are in
`V`. If `L` vanishes at every `x` where all the elements of `V` vanish, then `L ∈ V`. -/
theorem mem_of_forall_seq_closed [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (V : Submodule ℂ (StrongDual ℂ X))
    (hV : ∀ (u : ℕ → StrongDual ℂ X) (L : StrongDual ℂ X), (∀ n, u n ∈ V) → (∀ n, ‖u n‖ ≤ 1) →
      (∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (L x))) → L ∈ V)
    (L : StrongDual ℂ X) (hL : ∀ x, (∀ v ∈ V, v x = 0) → L x = 0) : L ∈ V := by
  sorry

end ReverseCarleson

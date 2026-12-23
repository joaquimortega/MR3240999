/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator
public import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian

/-!
# The theorem of Krein and Smulian for subspaces of the dual of a separable space

A subspace `V` of the dual of a separable Banach space that is closed under limits of bounded
sequences (at every point) is weak-* closed; so it contains every functional that vanishes on the
common kernel of `V`. This is the closedness argument behind the density of the continuous
functions in `K_Θ` (Aleksandrov; Section 3 of Hartmann, Massaneda, Nicolau and Ortega-Cerdà,
MR3240999).

The proof applies the Krein–Smulian theorem of Tau Ceti: it is enough that `V` meets the closed
unit ball in a weak-* closed set, and on that ball the weak-* topology is metrizable.
-/

open Metric Set Filter Topology TauCeti WeakDual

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
  let G : Submodule ℂ (WeakDual ℂ X) := V.map StrongDual.toWeakDual.toLinearMap
  have hmem : ∀ f : WeakDual ℂ X, f ∈ G ↔ toStrongDual f ∈ V := fun f ↦
    Submodule.mem_map_equiv (e := StrongDual.toWeakDual (𝕜 := ℂ) (E := X)) _
  have hball : IsClosed ((G : Set (WeakDual ℂ X)) ∩ toStrongDual ⁻¹' closedBall 0 1) := by
    have hK := WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := X) 0 1
    have := WeakDual.metrizable_of_isCompact ℂ X _ hK
    have hcl := WeakDual.isClosed_closedBall (𝕜 := ℂ) (E := X) 0 1
    have h1 : IsClosed ((↑) ⁻¹' (G : Set (WeakDual ℂ X)) :
        Set (toStrongDual ⁻¹' closedBall 0 1 : Set (WeakDual ℂ X))) := by
      refine IsSeqClosed.isClosed fun u l hu hul ↦ ?_
      refine (hmem _).2 (hV (fun n ↦ toStrongDual (u n : WeakDual ℂ X))
        (toStrongDual (l : WeakDual ℂ X)) (fun n ↦ (hmem _).1 (hu n))
        (fun n ↦ mem_closedBall_zero_iff.1 (u n).property) fun x ↦ ?_)
      exact (((WeakDual.continuous_eval continuous_subtypeVal x)).tendsto l).comp hul
    have := hcl.isClosedEmbedding_subtypeVal.isClosedMap _ h1
    rwa [Subtype.image_preimage_coe, inter_comm] at this
  have hG := (Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one G).2 hball
  have h2 := Submodule.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure V
  have h3 : StrongDual.toWeakDual L ∈
      (V.map StrongDual.toWeakDual.toLinearMap).topologicalClosure := by
    rw [← h2]
    refine Submodule.mem_map_of_mem ?_
    rw [Submodule.mem_orthogonalBilin]
    intro x hx
    rw [Submodule.mem_orthogonalBilin] at hx
    exact hL x fun v hv ↦ hx v hv
  rw [IsClosed.submodule_topologicalClosure_eq hG] at h3
  exact (hmem _).1 h3

end ReverseCarleson

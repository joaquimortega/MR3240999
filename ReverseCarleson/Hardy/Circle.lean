/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs

/-!
# Arcs and windows of the unit circle

Elementary facts about the parametrization `circlePoint θ = e^{iθ}` of the unit circle, and the
measurability of the arcs and of the Carleson windows that occur in Theorem 2.1 of
Hartmann, Massaneda, Nicolau and Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces*.
-/

open MeasureTheory Metric Set
open scoped ENNReal Real

public noncomputable section

namespace ReverseCarleson

/-- `circlePoint` is the parametrization `circleMap 0 1` of the unit circle. -/
lemma circlePoint_eq_circleMap : circlePoint = circleMap 0 1 := by
  funext θ
  simp [circlePoint, circleMap]

/-- The points `e^{iθ}` have modulus `1`. -/
lemma norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- The parametrization of the unit circle is continuous. -/
lemma continuous_circlePoint : Continuous circlePoint :=
  circlePoint_eq_circleMap ▸ continuous_circleMap 0 1

/-- The parametrization of the unit circle is injective on every half-open interval of length
`2π`. -/
lemma injOn_circlePoint (a : ℝ) : InjOn circlePoint (Ico a (a + 2 * π)) :=
  circlePoint_eq_circleMap ▸
    injOn_circleMap_of_abs_sub_le' one_ne_zero (add_sub_cancel_left _ _).le

/-- Every point of the unit circle is some `e^{iθ}`. -/
lemma exists_circlePoint_eq {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : ∃ θ, circlePoint θ = z := by
  rwa [← abs_one (α := ℝ), ← range_circleMap, ← circlePoint_eq_circleMap] at hz

/-- The closed arcs are compact. -/
lemma isCompact_image_circlePoint_Icc (a b : ℝ) : IsCompact (circlePoint '' Icc a b) :=
  isCompact_Icc.image continuous_circlePoint

/-- The integral over the circle can be computed on any interval of angles of length `2π`. -/
lemma setLIntegral_circlePoint (g : ℂ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ θ in Ioc 0 (2 * π), g (circlePoint θ) =
      ∫⁻ θ in Ioc a (a + 2 * π), g (circlePoint θ) := by
  have hper : Function.Periodic (fun θ ↦ g (circlePoint θ)) (2 * π) := by
    rw [circlePoint_eq_circleMap]
    exact (periodic_circleMap 0 1).comp g
  have h := (isAddFundamentalDomain_Ioc Real.two_pi_pos 0).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos a) (fun θ ↦ g (circlePoint θ))
    hper.map_vadd_zmultiples
  rwa [zero_add] at h

/-- An arc, with or without its end points, is a Borel set. -/
lemma measurableSet_of_arc {I : Set ℂ} {a b : ℝ}
    (h₁ : circlePoint '' Ioo a b ⊆ I) (h₂ : I ⊆ circlePoint '' Icc a b) : MeasurableSet I := by
  set F : Set ℂ := {circlePoint a, circlePoint b} with hF
  set K := circlePoint '' Icc a b with hK
  have hI : I = K \ F ∪ I ∩ F := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset ?_ inter_subset_left)
    · by_cases hzF : z ∈ F
      · exact Or.inr ⟨hz, hzF⟩
      · exact Or.inl ⟨h₂ hz, hzF⟩
    · rintro z ⟨⟨θ, hθ, rfl⟩, hzF⟩
      refine h₁ ⟨θ, ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩, rfl⟩
      · rintro rfl
        exact hzF (Or.inl rfl)
      · rintro rfl
        exact hzF (Or.inr rfl)
  rw [hI]
  have hKm : MeasurableSet K := (isCompact_image_circlePoint_Icc a b).measurableSet
  have hFf : F.Finite := by simp [hF]
  exact (hKm.diff hFf.measurableSet).union (hFf.subset inter_subset_right).measurableSet

/-- The window of a Borel set is a Borel set. -/
lemma measurableSet_window {I : Set ℂ} (hI : MeasurableSet I) (h : ℝ) :
    MeasurableSet (window I h) := by
  have hm : Measurable fun z : ℂ ↦ z / (‖z‖ : ℂ) := by fun_prop
  exact (measurableSet_le measurable_const measurable_norm).inter
    ((measurableSet_le measurable_norm measurable_const).inter (hm hI))

end ReverseCarleson

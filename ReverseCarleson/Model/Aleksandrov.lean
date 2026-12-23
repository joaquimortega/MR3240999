/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Model.Inner
public import ReverseCarleson.Model.KreinSmulian
public import ReverseCarleson.Model.Kolmogorov

/-!
# Aleksandrov's theorem: the continuous functions are dense in the model space
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {Θ : ℂ → ℂ}

/-- `G` is in `H^q` for every `q < 1`. -/
def InHardyBelowOne (G : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ G (ball 0 1) ∧ ∀ q ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
    Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 r ≤ C

/-- If `F` is in `H^q` with constant `C` and `F = Θ G` with `G` in all the spaces `H^s`, `s < 1`,
then `G` is in `H^q` with the same constant. -/
theorem circleAverage_rpow_le_of_eq_mul (hΘ : IsInner Θ) {F G : ℂ → ℂ} (hG : InHardyBelowOne G)
    (hFG : ∀ z ∈ ball (0 : ℂ) 1, F z = Θ z * G z) {q C : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ r ∈ Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖F z‖ ^ q) 0 r ≤ C) :
    ∀ r ∈ Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 r ≤ C := by
  sorry

/-- **Smirnov's theorem**, in the form that is used here: if `φ ∈ H²` and `φ = Θ G` with `G` in all
the spaces `H^q`, `q < 1`, then `G ∈ H²`. -/
theorem exists_hardySpace_of_eq_mul (hΘ : IsInner Θ) {φ : HardySpace} {G : ℂ → ℂ}
    (hG : InHardyBelowOne G)
    (h : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = Θ z * G z) :
    ∃ g : HardySpace, EqOn g.diskFunction G (ball 0 1) := by
  sorry

/-- **Aleksandrov's theorem.** The functions of `K_Θ` with a continuous extension to the closed disc
are dense in `K_Θ`. -/
theorem dense_continuous_modelSpace (hΘ : IsInner Θ) :
    Dense {f : modelSpace Θ | ∃ F : ℂ → ℂ, IsContinuousExtension (f : HardySpace) F} := by
  sorry

end ReverseCarleson

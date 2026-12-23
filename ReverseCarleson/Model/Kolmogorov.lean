/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.Poisson.Integral
public import AnalysisToolkit.CirclePolynomials.Hardy

/-!
# Kolmogorov's theorem for Cauchy transforms

The Cauchy transform of a functional on the continuous functions of the circle is in `H^q` for
every `q < 1`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

/-- The Szegő kernel as a continuous function on the circle. -/
def szegoCircle (w : ℂ) (hw : ‖w‖ < 1) : C(UnitAddCircle, ℂ) where
  toFun t := (1 - conj w * AddCircle.toCircle t)⁻¹
  continuous_toFun := by
    sorry

/-- The Cauchy transform `z ↦ conj (ν (k_z))` of a functional `ν` on the continuous functions of
the circle. If `ν` is the inner product with `φ ∈ H²`, it is the function `φ`. -/
def cauchyTransform (ν : StrongDual ℂ C(UnitAddCircle, ℂ)) (z : ℂ) : ℂ :=
  if hz : ‖z‖ < 1 then conj (ν (szegoCircle z hz)) else 0

/-- The Cauchy transform is holomorphic in the disc. -/
theorem differentiableOn_cauchyTransform (ν : StrongDual ℂ C(UnitAddCircle, ℂ)) :
    DifferentiableOn ℂ (cauchyTransform ν) (ball 0 1) := by
  sorry

/-- **Kolmogorov's theorem**: the means of `|C ν| ^ q`, `0 < q < 1`, are bounded by
`C_q ‖ν‖ ^ q`. -/
theorem circleAverage_norm_cauchyTransform_rpow_le {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : StrongDual ℂ C(UnitAddCircle, ℂ)), ∀ r ∈ Ico (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖cauchyTransform ν z‖ ^ q) 0 r ≤ C * ‖ν‖ ^ q := by
  sorry

end ReverseCarleson

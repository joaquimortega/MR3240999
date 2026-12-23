/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.PaleyWiener.Kadets

/-!
# The reproducing kernel thesis fails in the Paley–Wiener space

The Remark of Section 2.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

/-- The norm of the kernel: `‖sinc (π (· - w))‖² = sinh (2π Im w) / (2π Im w)`. -/
theorem lineNormSq_pwKernel {w : ℂ} (hw : w.im ≠ 0) :
    lineNormSq (pwKernel w) = ENNReal.ofReal (Real.sinh (2 * π * w.im) / (2 * π * w.im)) := by
  sorry

/-- For a real point the kernel has norm one. -/
theorem lineNormSq_pwKernel_ofReal (x : ℝ) : lineNormSq (pwKernel x) = 1 := by
  sorry

/-- The constant of the normalized kernel: `c_w ^ 2 ≃ (1 + |Im w|) e^{-2π |Im w|}`. -/
theorem pwKernel_normalization :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : ℂ,
      c * ((1 + |w.im|) * Real.exp (-2 * π * |w.im|)) ≤ (lineNormSq (pwKernel w)).toReal⁻¹ ∧
      (lineNormSq (pwKernel w)).toReal⁻¹ ≤ C * ((1 + |w.im|) * Real.exp (-2 * π * |w.im|)) := by
  sorry

/-- The kernels are in the Paley–Wiener space and reproduce its values. -/
theorem pwKernel_reproducing (w : ℂ) :
    pwKernel (conj w) ∈ AnalysisToolkit.paleyWienerLp π 2 ∧
      ∀ f ∈ AnalysisToolkit.paleyWienerLp π 2,
        ∫ x : ℝ, f x * conj (pwKernel (conj w) x) = f w := by
  sorry

/-- The measure of the example is a Carleson measure for `PW_π`. -/
theorem pwMeasure_carleson :
    ∃ C : ℝ, ∀ f ∈ AnalysisToolkit.paleyWienerLp π 2,
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂pwMeasure ≤ ENNReal.ofReal C * lineNormSq f := by
  sorry

/-- The measure of the example does not satisfy the reverse inequality. -/
theorem pwMeasure_not_reverse :
    ¬ ∃ C : ℝ, ∀ f ∈ AnalysisToolkit.paleyWienerLp π 2,
      lineNormSq f ≤ ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ 2 ∂pwMeasure := by
  sorry

/-- The measure of the example satisfies the reverse inequality for the normalized reproducing
kernels. -/
theorem pwMeasure_reverse_kernel :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ,
      ENNReal.ofReal δ ≤ ∫⁻ z, ‖pwNormalizedKernel w z‖ₑ ^ 2 ∂pwMeasure := by
  sorry

end ReverseCarleson

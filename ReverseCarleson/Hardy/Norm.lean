/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ReverseCarleson.Defs
public import AnalysisToolkit.CirclePolynomials.Arcs
public import AnalysisToolkit.CirclePolynomials.Hardy
public import TauCeti.Analysis.Complex.Poisson.InverseSquare

/-!
# The norm of the Hardy space and of its reproducing kernels

For a function that is continuous on the closed disc, `‖f‖_p` is the `L^p` norm of the boundary
values. The norm of the reproducing kernel `k_w` is comparable with `(1 - |w|) ^ (-1/p')`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

public noncomputable section

namespace ReverseCarleson

variable {p : ℝ} {f : ℂ → ℂ}

/-- For `f` in the disc algebra, `‖f‖_p ^ p` is the mean of `|f| ^ p` on the unit circle. -/
theorem hardyNormPow_eq_circleAverage (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) :
    hardyNormPow p f = ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 1) := by
  sorry

/-- For `f` in the disc algebra, the integral of `|f| ^ p` for the length is `2π ‖f‖_p ^ p`. -/
theorem lintegral_arcLength (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂arcLength = ENNReal.ofReal (2 * π) * hardyNormPow p f := by
  sorry

/-- The functions of the disc algebra are in `H^p`. -/
theorem isHardy_of_continuousOn (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) : IsHardy p f := by
  sorry

/-- The basic estimate for the integral of the kernel on an arc, for `|z| ≤ 1` and a point of
modulus `ρ < 1`. -/
theorem lintegral_kernel_le (hp : 1 < p) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) {a b : ℝ} (hab : b ≤ a + 2 * π) :
    ∫⁻ θ in Ioo a b, ENNReal.ofReal (1 / ‖1 - conj (ρ * circlePoint θ) * z‖ ^ p) ≤
      ENNReal.ofReal (2 * π * (p / (p - 1)) * (1 - ρ) ^ (1 - p)) := by
  sorry

/-- The upper estimate of the norm of the reproducing kernel. -/
theorem hardyNormPow_szegoKernel_le (hp : 1 < p) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hardyNormPow p (szegoKernel w) ≤ ENNReal.ofReal (p / (p - 1) * (1 - ‖w‖) ^ (1 - p)) := by
  sorry

/-- The lower estimate of the norm of the reproducing kernel. -/
theorem le_hardyNormPow_szegoKernel (hp : 1 < p) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal ((2 ^ p * π)⁻¹ * (1 - ‖w‖) ^ (1 - p)) ≤ hardyNormPow p (szegoKernel w) := by
  sorry

/-- **The norm of the reproducing kernel**: `‖k_w‖_p ≃ (1 - |w|) ^ (-1/p')`, `1/p + 1/p' = 1`. -/
theorem hardyNorm_szegoKernel (hp : 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (c * (1 - ‖w‖) ^ (-(1 - 1 / p))) ≤ hardyNorm p (szegoKernel w) ∧
      hardyNorm p (szegoKernel w) ≤ ENNReal.ofReal (C * (1 - ‖w‖) ^ (-(1 - 1 / p))) := by
  sorry

/-- For `p = 2` and `|z| = 1`, `|K_w(z)| ^ 2` is the Poisson kernel. -/
theorem norm_normalizedKernel_two_sq {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : ‖z‖ = 1) :
    ‖normalizedKernel 2 w z‖ ^ 2 = poissonKernel 0 w z := by
  sorry

end ReverseCarleson

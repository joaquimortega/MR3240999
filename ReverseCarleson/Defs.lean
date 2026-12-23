/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.PaleyWiener.ExpType
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Statement-level definitions

A. Hartmann, X. Massaneda, A. Nicolau, J. Ortega-Cerdà, *Reverse Carleson measures in Hardy
spaces*, Collect. Math. **65** (2014), 357–365 (MR3240999).

## Conventions

* The unit disc is `ball (0 : ℂ) 1`. For Theorem 2.1 a measure on the closed disc is a finite
  measure `μ` on `ℂ` with `μ (closedBall 0 1)ᶜ = 0`.
* `hardyNormPow p f` is `‖f‖_p ^ p`, the supremum of the means of `|f| ^ p` on the circles of
  radius `r < 1`, with respect to `dθ / 2π`, as in the paper.
* `IsArc I ℓ` says that `I` is an arc of the unit circle of length `ℓ`; it can be open, closed or
  half-open. `arcLength` is the length measure of the circle, of mass `2π`.
* For the model spaces, `H²` is `TauCeti.HardySpace`, a closed subspace of `L²` of the circle, and
  `f.diskFunction` is the holomorphic function in the disc given by `f`.
-/

open MeasureTheory Metric Set Filter Topology TauCeti
open scoped ENNReal ComplexConjugate Real InnerProductSpace

@[expose] public noncomputable section

namespace ReverseCarleson

/-! ### Hardy spaces and Carleson windows -/

/-- `‖f‖_p ^ p` for the Hardy space `H^p` of the unit disc. -/
def hardyNormPow (p : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)

/-- The norm of the Hardy space `H^p` of the unit disc. -/
def hardyNorm (p : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ := hardyNormPow p f ^ (1 / p)

/-- The function `f` belongs to the Hardy space `H^p` of the unit disc. -/
structure IsHardy (p : ℝ) (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  hardyNorm_lt_top : hardyNorm p f < ∞

/-- The reproducing kernel `k_w(z) = 1 / (1 - conj w * z)` of the Hardy space. -/
def szegoKernel (w z : ℂ) : ℂ := (1 - conj w * z)⁻¹

/-- The normalized reproducing kernel `K_w = k_w / ‖k_w‖_p`. -/
def normalizedKernel (p : ℝ) (w z : ℂ) : ℂ :=
  szegoKernel w z / ((hardyNorm p (szegoKernel w)).toReal : ℂ)

/-- The point `e^{iθ}` of the unit circle. -/
def circlePoint (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- `I` is an arc of the unit circle of length `ℓ`, `0 < ℓ ≤ 2π`, with or without its end points. -/
def IsArc (I : Set ℂ) (ℓ : ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ b ≤ a + 2 * π ∧ b - a = ℓ ∧
    circlePoint '' Ioo a b ⊆ I ∧ I ⊆ circlePoint '' Icc a b

/-- The window `S_{I,h}`: the points `z` with `1 - h ≤ |z| ≤ 1` and `z / |z| ∈ I`. The Carleson
window `S_I` of an arc of length `ℓ` is `window I ℓ`. The origin is in no window; this matters only
if `h ≥ 1`. -/
def window (I : Set ℂ) (h : ℝ) : Set ℂ := {z | 1 - h ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ z / (‖z‖ : ℂ) ∈ I}

/-- The length measure on the unit circle, as a measure on `ℂ`. -/
def arcLength : Measure ℂ := (volume.restrict (Ioc 0 (2 * π))).map circlePoint

/-- The function `φ_h` of the proof of Theorem 2.1: the balayage of the normalized area measure
of the window `S_{I,h}`. -/
def balayage (p : ℝ) (I : Set ℂ) (h : ℝ) (z : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal h)⁻¹ * ∫⁻ w in window I h,
    ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (p - 1) / ‖1 - conj w * z‖ ^ p)

/-! ### The example in the Paley–Wiener space -/

/-- The points `x_n` of the example: `n + 1/8` if `n` is even and `n - 1/8` if `n` is odd. -/
def pwPoint (n : ℤ) : ℝ := if Even n then n + 1 / 8 else n - 1 / 8

/-- The measure `μ = ∑_{n ≠ 0} δ_{x_n}` of the example. -/
def pwMeasure : Measure ℂ :=
  Measure.sum fun n : {n : ℤ // n ≠ 0} ↦ Measure.dirac ((pwPoint n : ℝ) : ℂ)

/-- The kernel `sinc (π (z - w)) = sin (π (z - w)) / (π (z - w))` of the Paley–Wiener space. -/
def pwKernel (w z : ℂ) : ℂ :=
  if z = w then 1 else Complex.sin (π * (z - w)) / (π * (z - w))

/-- The square of the norm of `L²(ℝ)`. -/
def lineNormSq (f : ℂ → ℂ) : ℝ≥0∞ := ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2

/-- The kernel of the Paley–Wiener space, normalized in `L²(ℝ)`. -/
def pwNormalizedKernel (w z : ℂ) : ℂ := pwKernel w z / (√(lineNormSq (pwKernel w)).toReal : ℂ)

/-- A family of real points is sampling for the Paley–Wiener space `PW_π`. -/
def IsSamplingPW {ι : Type*} (x : ι → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ f ∈ AnalysisToolkit.paleyWienerLp π 2,
    ENNReal.ofReal c * lineNormSq f ≤ ∑' i, ‖f (x i)‖ₑ ^ 2 ∧
    ∑' i, ‖f (x i)‖ₑ ^ 2 ≤ ENNReal.ofReal C * lineNormSq f

/-! ### Model spaces -/

/-- `Θ` is an inner function: holomorphic in the unit disc, bounded by `1`, and with radial limits
of modulus `1` at almost every point of the circle. -/
structure IsInner (Θ : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ Θ (ball 0 1)
  norm_le_one : ∀ z ∈ ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1
  tendsto_norm : ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
    Tendsto (fun r : ℝ ↦ ‖Θ (r * AddCircle.toCircle t)‖) (𝓝[<] 1) (𝓝 1)

/-- The subspace `Θ H²` of the Hardy space. -/
def innerMultiples (Θ : ℂ → ℂ) : Submodule ℂ HardySpace :=
  Submodule.span ℂ {g | ∃ h : HardySpace,
    EqOn g.diskFunction (fun z ↦ Θ z * h.diskFunction z) (ball 0 1)}

/-- The model space `K_Θ = H² ⊖ Θ H²`. -/
def modelSpace (Θ : ℂ → ℂ) : Submodule ℂ HardySpace := (innerMultiples Θ)ᗮ

/-- The reproducing kernel `(1 - conj (Θ w) Θ z) / (1 - conj w z)` of the model space. -/
def modelKernel (Θ : ℂ → ℂ) (w z : ℂ) : ℂ := (1 - conj (Θ w) * Θ z) / (1 - conj w * z)

/-- `k`, an element of the model space, is the reproducing kernel at the point `w` of the disc. -/
def IsModelKernel (Θ : ℂ → ℂ) (w : ℂ) (k : modelSpace Θ) : Prop :=
  EqOn (k : HardySpace).diskFunction (modelKernel Θ w) (ball 0 1)

/-- `F` is a continuous extension of `f ∈ H²` to the closed disc. -/
def IsContinuousExtension (f : HardySpace) (F : ℂ → ℂ) : Prop :=
  ContinuousOn F (closedBall 0 1) ∧ EqOn f.diskFunction F (ball 0 1)

/-- In the disc `Θ` is a finite Blaschke product of degree `n`. -/
def IsFiniteBlaschke (Θ : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ (c : ℂ) (a : Fin n → ℂ), ‖c‖ = 1 ∧ (∀ i, ‖a i‖ < 1) ∧
    EqOn Θ (fun z ↦ c * ∏ i, (z - a i) / (1 - conj (a i) * z)) (ball 0 1)

end ReverseCarleson

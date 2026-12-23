# Referee report rv1: Hardy spaces (Section 2) and the Paley–Wiener example

Files: `Hardy/{Norm,Window,Balayage,Main}.lean`, `PaleyWiener/{Kadets,Main}.lean`, the part of `Defs.lean` that they use, M01–M04.
Checked against the PDF (pages 358–362, rendered: `pdftotext` loses the bars of `Ī` and `D̄`).

| Module | Statements | Written proof |
|---|---|---|
| M01 `Hardy/Norm` | accept | accept, minor 1, 2 |
| M02 `Hardy/Window` | accept | accept, minor 3 |
| M03 `Hardy/Balayage`, `Hardy/Main` | accept | accept, minor 4, 5, 6 |
| M04 `PaleyWiener/{Kadets,Main}` | accept | accept, minor 7, 8 |
| Definitions used | accept | minor 9, 10 |

**No blocker and no major.** I found no counterexample to any statement. This is a review by hand of the statements and proofs, with the numerical and Lean checks listed below; the theorems themselves are still `sorry`.

## Definitions
- `hardyNormPow`, `hardyNorm`: `dθ/2π`, supremum over `0 ≤ r < 1`. The means are finite for `f` holomorphic in the disc, so `circleAverage` has no junk value. As in the paper.
- `IsArc`: `0 < ℓ ≤ 2π`, `ℓ` is determined by `I`. The circle and the circle without one point both have `ℓ = 2π` only. Every nondegenerate arc of the paper is covered; degenerate arcs have `|I| = 0` and give nothing in (3).
- `window`: the closed window of the paper. For `h ≥ 1` it is the whole sector **without the origin** (`0/0 = 0 ∉ I`; checked in Lean). In the paper `z/|z|` has no meaning at `0`. Theorem 2.1 is the same with either convention, because (4) follows from the arcs with `ℓ < 1`.
- `arcLength`: mass `2π` (checked in Lean), the "length measure" of (4).
- `normalizedKernel`: for `w` in the disc the norm is in `(0,∞)`, so `toReal` is harmless. For `‖w‖ ≥ 1` the value is junk, and no statement uses it.
- `balayage`: at `‖1 - conj w z‖ = 0` the value is `0`, and this happens only on a null set of `w` for each `z`. `le_lintegral_balayage` has no hypothesis on the support of `μ`; it is still true, because the pointwise inequality is `0 ≤ 0` at a pole outside the disc.
- `pwPoint` elaborates in `ℝ` (`x_0 = 1/8`, `x_1 = 7/8`, `x_{-1} = -9/8`, `x_2 = 17/8`, checked in Lean); `pwNormalizedKernel` has the real square root of the real norm.
- `p` close to `1`: the statements stay true, and the constants grow like `p/(p-1)`.

## Findings (all minor)
1. **M01, `norm_normalizedKernel_two_sq`.** `TauCeti.circleAverage_inv_norm_sub_sq_of_mem_ball` exists in the sources (`TauCeti.Analysis.Complex.Poisson.InverseSquare`), but that module is **not compiled** in the store. Fix: compile it with `scripts/build_tauceti_module`, or use `TauCeti.circleAverage_poissonKernel` (`Poisson/Integral`), which gives it in a few lines.
2. **M01, imports.** `two_div_pi_mul_abs_le_norm_circleExp_sub_one` is in `AnalysisToolkit.CirclePolynomials.Arcs`, which `Norm.lean` does not import. Fix: add the import. Optional: `le_hardyNormPow_szegoKernel` needs only `0 < p`.
3. **M02, `restrict_sphere_le_of_carleson`.** The two routes of the blueprint are correct but long, and the second divides by `C`, which can be `≤ 0`. Shorter: `ν(closedBall x r) ≤ (ofReal C • arcLength)(closedBall x r)` for `|x| = 1`, `0 < r < 1`, and then `VitaliFamily.measure_le_of_frequently_le` with `Besicovitch.vitaliFamily ν` and `Besicovitch.tendsto_filterAt`. The general step (domination on small balls centred on the circle gives `ν ≤ m`) is **proved** in `scratch/rv1_b.lean`, ready to copy. No case distinction on `C`.
4. **M03, `le_lintegral_of_le_rnDeriv`: the remark on the paper is only half right.** "The paper takes `C₁ = C₄`, forgetting `2π`": the *equality* `C₄ ∫ |f|^p dm = C₄ ‖f‖_p^p` on p. 360 is wrong when `m` is the length, but the *conclusion* "one can choose `C₁ = C₄`" is right, because `2π ≥ 1`. The better constant is `2π C₄`. Fix: reword here and in NOTEBOOK. Optional: the lemma needs only `0 < p`.
5. **M03, polar coordinates.** `AnalysisToolkit.lintegral_eq_lintegral_circleMap` (`AnalysisToolkit.Complex.Polar`), with an indicator, gives the helper almost directly. Only the change from `Ioc 0 (2π)` to `Ioo a b` remains (periodicity). Fix: name it and import it.
6. **M03, "the limit of `φ_h` is not proved there to exist".** Right, but the limit does exist: it is `c_p = 2^{p-1} √π Γ((p-1)/2)/Γ(p/2)` inside the arc and `c_p/2` at its end points (if `ℓ < 2π`); numerically confirmed for `p = 1.5, 2, 3`. So the claim of the paper is true, and only its proof is incomplete. The upper limit is the right choice for Lean.
7. **M04, `pwMeasure_reverse_kernel`, case `|η| ≤ 1`.** The line "`≤ 4(…)·…`" is not a proof. Write: with `a = |sin v|`, `b = |sin(v+πd)|`, `1 ≤ a² + (√2 b + a)² ≤ 3a² + 4b² ≤ 4(a² + b²)`, so `a² + b² ≥ 1/4` (the true minimum is `1 - 1/√2 = 0.2929`). `1/6` is then also right. The bound `|sinc(π(x_j-w))|² ≥ |sin π(x_j-w)|²/(π²R²)` holds also for `x_j = w`, so that case is not special.
8. **M04, the kernels.** State first `pwKernel w z = TauCeti.paleyWienerKernel π (conj w) z` (proved in `scratch/rv1_b.lean`). Then the three facts on norm and reproduction are in Tau Ceti: `integral_norm_paleyWienerKernel_sq_eq_sinh`, `integral_norm_paleyWienerKernel_ofReal_sq`, `paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel`. The first is not named in the blueprint.
9. **`Defs`, `window`.** Fix: say in the docstring that the origin is in no window, and that this only concerns `h ≥ 1`.
10. **`Defs`, name `arcLength`.** Mathlib has `_root_.arcLength`; outside `namespace ReverseCarleson`, with `open ReverseCarleson`, the name is ambiguous (seen in Lean). Fix: keep the comparator files inside the namespace, or write the full name.

Completeness: every assertion of Theorem 2.1 and of the Remark has a declaration. Not formalized: the comment after the theorem that `∫ |f|^p dμ` can be infinite when the density is not bounded. It is not part of a statement; say so in NOTEBOOK.

## The claims of the blueprint about the paper
| Claim | My verdict |
|---|---|
| p. 362: the nearest point does not bound the sum below (`w = -1/8`) | **Right.** `x_{-1} = -9/8` and `x_1 = 7/8` are the nearest points, both at distance exactly `1`, and both terms are `0` (proved in Lean). The result is true. Another fix: near `-1/8` use `x_{-2}`, at distance `7/4`; everywhere else the gaps of `S` are `≤ 5/4`. |
| p. 360: "for every open `O ⊇ I` there is `h` with `S_{I,h} ⊂ O`" fails if `I` is not closed | **Right**; true for closed arcs, and that is enough. |
| p. 361: the uniform bound of `φ_h` is written only for `z ∈ Ī` | **Right**; it is needed in the closed disc, and the same estimate gives it. |
| p. 361: the proof gives `μ(Ī) ≳ \|I\|`, not yet (3) for arcs that are not closed | **Right**; a smaller closed arc repairs it. |
| p. 360: `\|K_λ(z)\|²` is the Poisson kernel for `p = 2` | **Right** that it holds only for `\|z\| = 1`. |
| p. 360: `C₁ = C₄` forgets `2π` | **Half right**, finding 4. |
| `S ∪ {1/8}` is a zero set, so Kadets–Ingham is not needed | **Right**; type `π/2 + π/2 = π`, in `L²`, zero on `S`. |

More candidates for NOTEBOOK.md:
- p. 360, first display of (2) ⟹ (3): `C₂ |I| h ≤ …` should be `≲`, since the area of `S_{I,h}` is `|I|(h - h²/2)`.
- p. 361: "In Sect. 2 we will show how it can be adapted" should be Sect. 3; "`z = e^{it} ∈ Ī`" should be `e^{iθ₀}`.

## Numerical checks (`scratch/rv1_num.py`, `scratch/rv1_pw.py`)
- `‖k_w‖_p^p (1-|w|)^{p-1}` against `(2^pπ)^{-1}` and `p/(p-1)`: 9 values of `p` in `[1.0001, 20]`, 9 of `|w|` in `[0, 0.999999]`. No violation; it is at least `6.28` times the lower bound and at most `0.95` times the upper one.
- `φ_h` against `2^pπp/(p-1)` and `2^{-p-2}`: `p ∈ {1.05, 1.5, 2, 4}`, `ℓ` from `0.05` to `2π` (also `6.2`), `h` from `10^{-4}` to `0.999`, `|z|` from `0` to `1`. No violation; at most `0.28` of the upper bound, at least `9.8` times the lower one.
- `sinh(2πη)/(2πη)` for `η = 0.1, 1, 2`: agrees with direct integration (relative error `≤ 3·10^{-8}`). `c_w²/((1+|η|)e^{-2π|η|})` is between `1` and `4π`.
- `‖K_w‖²_{L²(μ)}` on a grid (`|Re w| ≤ 6`, `|Im w| ≤ 20`): minimum `0.0355`, at `w ≈ -0.075`, close to the point where the argument of the paper fails.
- Kadets: finite section of order 801, `‖A - 1‖ = 0.389 ≤ κ = 0.481`, singular values in `[0.777, 1.188]`.
- By hand: the constants `C/(2^{p+1}π)` of (2.1) and `cℓ/(2C')` of (2) ⟹ (3), and the exponents of `hardyNorm_szegoKernel`.

Lean: `scratch/rv1_b.lean` compiles. `scratch/rv1_a.lean` has three errors, all from my own test lines (the ambiguity of finding 10 and the two missing imports of findings 1 and 2); its other checks pass.

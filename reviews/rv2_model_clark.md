# Referee report rv2: `Model/{Inner,Dimension,Crofoot}` (M05) and `Model/{Clark,Radial,Origin}` (M06)

Reviewed against the PDF (pages 362–364, rendered). All proofs are `sorry`; this is a review of the statements, the definitions and the written proofs.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| `Model/Inner` | accept | accept |
| `Model/Dimension` | accept | accept after minor 1, 2 |
| `Model/Crofoot` | accept | accept after minor 3 |
| `Model/Clark` | accept | accept after minor 4 |
| `Model/Radial` | accept | accept; minor 5 is detail for the implementer |
| `Model/Origin` | accept | accept; simplification in minor 6 |

No blockers. No majors. I found no false statement. The statements can be frozen.

## Findings (all minor)
1. **`IsFiniteBlaschke.finrank_modelSpace`, step (S): the proof of `b_a H² = k_a^⊥` is not finished** (the second variant ends in "…"; the first needs a majorant of `|g/b_a|²` near and far from the circle). *Fix*, without division: only "`h ⟂ b_a H²` implies `h ∈ ℂ k_a`", that is `K_{b_a} = ℂ k_a`, is used. `b_a` is inner and
   `(1 - conj(b_a(w)) b_a(z))/(1 - conj w z) = (1-|a|²)/((1 - a conj w)(1 - conj a z))`,
   so by `exists_isModelKernel` each kernel of `K_{b_a}` is a multiple of `k_a`. If `h ∈ K_{b_a}` and `h ⟂ k_a`, then `h(w) = 0` for all `w`, so `h = 0`.
2. **`isFiniteBlaschke_of_finiteDimensional`: "`Complex.dist_le…`" is not a lemma name**, and `Θ₁` at the point `a` is not discussed. *Fix*: `Θ₁ = dslope (Θ ∘ b_{-a}) 0 ∘ b_a`. Then `Θ = b_a Θ₁` in `D`, `Θ₁` is holomorphic, and `Complex.norm_dslope_le_div_of_mapsTo_ball` (its hypothesis is `MapsTo … (closedBall …)`, so `|Θ| ≤ 1` is enough) gives `|Θ₁| ≤ 1` also at `a`. `IsInner.exists_eq_mul` is the case `a = 0`: prove both with one lemma.
   Also: `|μ| < 1` for the eigenvalue. If `|μ| > 1`, take `z = 1/μ`. If `|μ| = 1`, `|f(r conj μ)| = |f(0)|/(1-r)` contradicts `norm_diskFunction_le`.
   Tau Ceti has `blaschkeFactor` with `norm_blaschkeFactor_eq_one`, `norm_blaschkeFactor_le_one`, `analyticOnNhd_blaschkeFactor` (`Analysis/Complex/Conformal/BlaschkeProduct`); they give `IsFiniteBlaschke.isInner`.
3. **`exists_crofoot`, "onto"**: `frostmanShift (-a) (frostmanShift a Θ)` is equal to `Θ` only in `D`, so the two model spaces are not definitionally or syntactically equal. *Fix*: add the helper `modelSpace_congr : EqOn Θ Θ' (ball 0 1) → modelSpace Θ = modelSpace Θ'` to `Model/Inner` (proved in `scratch/rv2_check2.lean`).
4. **`IsClarkMeasure.exists_embedding`: `LinearIsometry.extend` has another meaning** in Mathlib (from a subspace of a finite-dimensional space to the whole space). `ContinuousLinearMap.extend` and `LinearMap.extendOfNorm` exist but lose the isometry. *Fix*: `LinearMap.extendOfIsometry` with `extendOfIsometry_eq` (`Mathlib/Analysis/Normed/Operator/Extend`): it takes a dense range and `‖f x‖ = ‖e x‖` and returns a `→ₗᵢ`.
5. **`ae_tendsto_radial`, details to add.**
   - Only the lower bound `m(B(ζ,δ)) ≥ δ/π` (`0 < δ ≤ π`) is used, in (a) and in (b); it follows from `|e(t)-e(s)| ≤ 2π|t-s|`. The upper bound in `≃` is not needed.
   - `Circle` has no `HasBesicovitchCovering` instance, so the images in `ℂ` are necessary, as the document says. (a) combines a statement for almost every `t` with one for almost every point of the image measure: go back to the image with `ae_map_iff` and the measurability of `rnDeriv`.
   - `Besicovitch.ae_tendsto_rnDeriv` uses closed balls; the inequality (*) is valid for `|τ-ζ| ≤ 1-r`, so they agree. The restriction `1/2 ≤ r` is not needed for (*).
   - `HardySpace.exists_seq_tendsto_ae` is private. Use `tendsto_eLpNorm_diskFunction_sub` and `TendstoInMeasure.exists_seq_tendsto_ae'` (it accepts the filter `𝓝[<] 1`).
6. **Duplicates.** `finrank_modelSpace_le` is step (S) of M05 with `a = 0` (with equality). The backward shift is used in M05 and in M06. *Fix*: one helper in `Model/Inner`: `S* = ` adjoint of multiplication by `z` (`innerMul` of the inner function `z`). `z k_w conj w = k_w - 1` gives `w (S*f)(w) = f(w) - f(0)` by `inner_reproducingKernel`, without series, and `‖S*f‖ ≤ ‖f‖`.
7. **`hΘ : IsInner Θ` is redundant** in `finrank_modelSpace_le`, `exists_embedding_mul`, `measure_compl_singleton_ne_zero`, `exists_le_integral_modelKernel`: it follows from `hθ` and `h` (proved in `scratch/rv2_check2.lean`). Harmless; optional to remove. All the other hypotheses are used.
8. **Dilations helper**: `TauCeti.circleDensityMeasure`, `isFiniteMeasure_circleDensityMeasure`, `integral_circleDensityMeasure` (public, `MeasureTheory/Group/Circle`) are the measures `σ_r`. The lemma for `F(r·)` in `Herglotz/Basic` (`exists_isFiniteMeasure_comp_mul_eq_integral_add_div_sub`) is private, but its proof can be followed. `AddCircle.integral_haarAddCircle_comp_toCircle` changes from `haarAddCircle` to `circleAverage`.
9. **README**: `reproducingKernel` takes a point of the subtype `ball (0:ℂ) 1`, not `w : ℂ` with a hypothesis.

## What was checked
**Identity of Clark** (`integral_norm_sq`). Each step is right:
`1-s²|θ|² = (1-s²) + s²(1-|θ|²)`; `|1-sθ| ≥ 1-s`, so the second term is `≤ (1-s)^{-2}∫(1-|θ_r|²)|f_r|² → 0`; the first tends to `(1-s²)‖f/(1-sθ)‖² = ‖f‖²`; `|1-θ| ≤ |1-sθ| + (1-s)|θ| ≤ 2|1-sθ|`; `|1-sθ|² Re F_s = 1-s²|θ|²`, so the error is `≤ 4M²(1-s²)` in the limit. The order of the limits (first `r → 1`, then `s → 1`) is right, and `Re F_s → Re F` needs `θ(z) ≠ 1`, true when `θ ≢ 1`.
**Radial limits.** (*) holds: `|τ-rζ| ≤ 2(1-r)`, `(1-r²)/(4(1-r)²) = (1+r)/(4(1-r))`. (a), (b) and (c) are right; `P = Re F ≤ |F| ≤ 2/|1-θ|`.
**Inequality (3.1).** `k_w^Θ = k_w^θ + conj(θ(w)) θ`, the values on `T`, the direct computation of `‖k_w^θ‖_{L²(σ)}`, the threshold `R = 2(1+A)` and the compactness argument are right.
**M05.** Orthogonality of `T^n f`, the inner products in `exists_isModelKernel` (conjugate linear in the first variable), the cancellation in `Uf ∈ K_{Θ_a}`, and `1 + conj a Θ_a = (1-|a|²)/(1-conj a Θ)` are right.
**Interfaces.** `exists_embedding_mul` with `G₁ = k_w`, `G₂ = -conj(Θ(w)) z k_w` gives the integrand of `exists_le_integral_modelKernel`; with `G₂ = 0`, the continuous functions; with `G₁ = 1`, `G₂ = -1`, the function `1-θ` with image `0`. These are the uses in M08.

**Degenerate cases.**
- `θ ≡ 1` in `D`: in Lean the left side is `0`, and `σ = 0` is the only Clark measure (proved in `scratch/rv2_check2.lean`); `K_θ = 0`; all statements of `Clark` and `Radial` hold. In `Origin`, `Θ = z` is excluded by `hB` where it matters; `exists_embedding_mul` holds with `L²(0) = 0`.
- `θ ≡ c`, `|c| = 1`, `c ≠ 1`: `Re F = 0`, `σ = 0`, same conclusion. The general proof covers it.
- `Θ` constant: inner, and a Blaschke product of degree `0` (both proved in the scratch file); `K_Θ = 0`; `finrank = 0`; the Frostman shift is again a constant of modulus `1`.
- `a = 0`: all statements reduce to the identity. Values of `Θ` outside `D` do not enter any definition.

**Library.** The Tau Ceti and Mathlib lemmas named in the README, M05 and M06 exist with the form used, except as in 2 and 4 (`scratch/rv2_check.lean`: its `#check`s all pass; two of its examples failed and are corrected in `rv2_check2.lean`, which compiles without messages).

**Numerics** (`scratch/rv2_num.py`, Blaschke products `θ` of degrees 1, 2, 3, 4; `scratch/rv2_sing.py`, `θ = exp(-(1+z)/(1-z))`).
- Definition of the Clark measure, identity of Clark, `exists_div_one_sub_mul`, orthogonality of `Uf` to `Θ_a z^n` (`n < 8`) and `modelKernel_frostmanShift`: errors at most `5e-14`.
- The bound `2M√(1-s²)` of step 4, (*) and (c): no violation at the sampled points.
- Singular inner function: Poisson integrals and the norm of a kernel agree to `4e-7` (truncated sum); `θ(rζ) → 1` at an atom.
- (3.1): minimum of the ratio `I²/N²` found on a grid and near the solutions of `Θ = t`: `0.34`, `0.32`, `0.48` for `deg Θ = 4, 3, 5`; `4e-17` for `deg Θ = 2`. So `hB` with `n ≤ 2` cannot be weakened to `n ≤ 1` in `exists_le_integral_modelKernel`.
- With the constant `c_{a,λ}` as printed in the paper, the identity of the kernels fails (errors up to `1.3`).

## For NOTEBOOK.md
1. Item 9 (missing conjugate in `c_{a,λ}`, page 364) is confirmed on the rendered page and numerically.
2. **Item 13 is wrong in one point**: on page 363 the norms are printed correctly, `‖k_{λ_n}^Θ‖₂`. "`kλ_n`" is an artifact of `pdftotext`. Remove it, and any correction for it in `fixed/`.
3. **New: the final note ("degree at least 3") is sharp.** If `Θ` has degree 2, no measure on `T` satisfies Theorem 3.1. A function `f ≠ 0` of `K_Θ` is `p/q` with `deg p ≤ 1`, so it has at most one zero on `T`, and `∫|f|²dμ = 0` gives `μ = cδ_t`. There is `ζ₁ ≠ t` in `T` with `Θ(ζ₁) = Θ(t)`; as `w → ζ₁`, `k_w(t) → 0` and `‖k_w‖² → |Θ'(ζ₁)| > 0`, so (3.1) fails. (`δ₀`, in the disc, works in degree 2.)
4. "`Θ₀` is not a single Blaschke factor" (page 363): the case of `Θ₀` constant (`μ = 0` or not defined for `Θ₀ = 1`) must be excluded too; it is, by the hypothesis on `Θ`.
5. Simplification: `‖k_λ^{Θ₀}‖_{L²(μ)} = ‖k_λ^{Θ₀}‖₂` is the definition of the Clark measure, so Clark's theorem is not needed for (3.1), only for `K_Θ ⊂ L²(μ)`.

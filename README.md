# Formalization of Hartmann–Massaneda–Nicolau–Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces* (2014)

A Lean 4 / Mathlib formalization of

> A. Hartmann, X. Massaneda, A. Nicolau, J. Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces*, Collect. Math. 65 (2014), 357–365. MR3240999.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`μ` is a finite measure on the closed unit disc, `1 < p < ∞`, `K_λ` are the normalized reproducing kernels of `H^p`, and `S_I` is the Carleson window of the arc `I`.

> **Theorem 2.1.** The following are equivalent: (1) `‖f‖_{L^p(μ)} ≥ C ‖f‖_p` for the functions `f` of `H^p` that are continuous on the closed disc; (2) the same for the kernels `K_λ`; (3) `μ(S_I) ≥ C |I|` for all the arcs `I`; (4) the restriction of `μ` to the circle has a density bounded below.

> **Theorem 3.1.** If `Θ` is an inner function that is not a finite Blaschke product, there is a measure `μ` on the circle such that `K_Θ ⊂ L²(μ)` and the reverse inequality holds for the reproducing kernels of the model space `K_Θ`, but not for all its functions.

| Paper | Lean (namespace `ReverseCarleson`) |
|---|---|
| **Theorem 2.1** | `theorem2_1` |
| Only the part of `μ` on the circle matters | `reverseCarleson_iff_restrict_sphere` |
| Introduction: a Carleson measure has a bounded density on the circle | `restrict_sphere_le_of_carleson` |
| `‖k_λ‖_p ≃ (1-|λ|)^{-1/p'}`; the Poisson kernel for `p = 2` | `hardyNorm_szegoKernel`; `norm_normalizedKernel_two_sq` |
| `‖f‖_p` and the boundary values | `hardyNormPow_eq_circleAverage`, `isHardy_of_continuousOn` |
| The function `φ_h` of the proof | `balayage_le`, `tendsto_balayage_zero`, `le_balayage` |
| **Remark**, Paley–Wiener space: `S ∪ {0}` is a minimal sampling sequence | `isSamplingPW_pwPointZero`, `not_isSamplingPW_removed` |
| the kernels `K_λ` and their norm | `pwKernel_reproducing`, `pwKernel_normalization` |
| `μ` is a Carleson measure; the reverse inequality holds for the kernels and fails in `PW_π` | `pwMeasure_carleson`, `pwMeasure_reverse_kernel`, `pwMeasure_not_reverse` |
| **Theorem 3.1** | `theorem3_1`; if `Θ` is not a Blaschke product of degree at most two (final note), `theorem3_1_of_degree` |
| Reproducing kernels of `K_Θ`; dimension of `K_Θ` | `exists_isModelKernel`; `IsFiniteBlaschke.finrank_modelSpace`, `isFiniteBlaschke_of_finiteDimensional` |
| Clark measures; the isometry `K_Θ₀ → L²(μ)` | `exists_isClarkMeasure`, `IsClarkMeasure.exists_embedding` |
| Aleksandrov's theorem: density of the continuous functions | `dense_continuous_modelSpace` |
| Frostman shift and Crofoot transform | `exists_crofoot`, `modelKernel_frostmanShift` |
| Finite Blaschke products and `δ₀`; degree one | `finiteBlaschke_dirac`; `reverse_of_degree_one` |

There are no hypotheses from the literature. The results that the paper quotes and that are needed are proved: the Kadets–Ingham theorem for this sequence, Clark's isometry and Aleksandrov's theorem.

**The meaning of `K_Θ ⊂ L²(μ)`.** The paper uses that every `f ∈ K_Θ` has boundary values `μ`-almost everywhere (Poltoratski's theorem, reference [10]). We do not prove or claim this for a general `f`. In Lean the embedding is a bounded operator `J : K_Θ → L²(μ)`: `J f` is defined by continuity from the functions that are continuous on the closed disc, which are dense, and it is identified with the radial limits of `f` for those functions, for the reproducing kernels and for the function that gives the counterexample.

Not formalized: Carleson's theorem and the other background of the introduction, Poltoratski's theorem, and the comment that `∫ |f|^p dμ` can be infinite when the density is not bounded.

## What the formalization found

The two theorems are correct. [`NOTEBOOK.md`](NOTEBOOK.md) lists the points that need a correction or a precision; the main ones:

- **Paley–Wiener example** (1): the sum cannot be bounded below by the term of the closest point of `S`, which is zero for `λ = -1/8`. Two consecutive points are enough.
- **(3) ⟹ (4)** and **(2) ⟹ (3)** (2–5): the arcs must be closed in some steps, and the bound of `φ_h` is needed in the whole closed disc.
- **Theorem 3.1** (8): the kernels at boundary points, whose existence needs an unquoted theorem, can be avoided with a compactness argument.
- **"In any model space"** (10): the dimension must be at least two.

A corrected version of the paper is [`fixed/reverse_carleson_hardy_fixed.pdf`](fixed/reverse_carleson_hardy_fixed.pdf).

## Status

**No `sorry`, no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 29 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`ReverseCarlesonChallenge.lean`](ReverseCarlesonChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library `ReverseCarleson` (7179 lines, 19 files) builds without warnings with the Mathlib standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (the Hardy space `H²`, Herglotz representation, Krein–Smulian theorem, Paley–Wiener functions), and the library `AnalysisToolkit` `v0.3.0` ([`joaquimortega/AnalysisToolkit`](https://github.com/joaquimortega/AnalysisToolkit), which fixes the versions of the other two).

```sh
lake exe cache get
lake build ReverseCarleson
```

## Repository

| Path | Content |
|---|---|
| `ReverseCarleson/` | the formalization: `Defs.lean`; `Hardy/` (Theorem 2.1), `PaleyWiener/` (the example), `Model/` (model spaces, Clark measures, Aleksandrov's theorem, Theorem 3.1) |
| `ReverseCarlesonChallenge.lean`, `ReverseCarlesonSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.

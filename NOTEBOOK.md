# Notebook: A. Hartmann, X. Massaneda, A. Nicolau, J. Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces*

Pages are those of the printed version (Collect. Math. 65 (2014), 357–365), which is the authoritative source. Theorems 2.1 and 3.1 are correct. The names in parentheses are those of the Lean declarations.
The text of the TeX file up to `\end{document}` is the one of the printed version, with the same formulas; after it, the file contains an old proof for one-component inner functions, which was not used.

## 1. Mistakes, gaps and points that need a precision

1. **Page 362, the example in the Paley–Wiener space, `|Im λ| ≤ 1`.** The sum is bounded below by the term of the point `x_{n₀}` of `S` closest to `λ`. This term can be zero: for `λ = -1/8` the closest points are `x_{-1} = -9/8` and `x_1 = 7/8`, at distance exactly `1`, and `sin(π(x_{n₀} - λ)) = 0`.
   *Fix*: use two consecutive points of `S` near `λ`. Their distance is `3/4` or `5/4`, so `sin(π(x_n - λ))` cannot be small at both. The conclusion is right (`pwMeasure_reverse_kernel`). The constant `c_λ²`, which is bounded below for `|Im λ| ≤ 1`, is also missing in the display.
2. **Page 360, (3) ⟹ (4).** "For every open set `O` for which `I ⊂ O` there exists `h > 0` such that `S_{I,h} ⊂ O`" is false if the arc `I` is not closed, because `O` can become thin near an end point.
   *Fix*: take `I` closed; this is enough for (4) (`le_measure_closedArc`).
3. **Page 361, (2) ⟹ (3): the conclusion.** The proof gives `μ(Ī) ≳ |I|`, and `Ī` is not contained in `S_I` if `I` is not closed. *Fix*: apply it to a closed arc `J ⊂ I` with `|J| = |I|/2`; `J ⊂ S_I` (`exists_le_window`).
4. **Page 361, the uniform bound of `φ_h`.** It is proved for `z ∈ Ī`, but dominated convergence needs it for all `z` in the closed disc. *Fix*: the same computation holds for `|z| ≤ 1`, because `|1 - conj λ z| ≥ max(1 - |λ|, |θ - θ₀|/π)` (`balayage_le`, `lintegral_kernel_le`).
5. **Pages 360–361, the limit of `φ_h`.** The estimates show that `φ_h` is between two positive constants on `Ī`, not that the limit exists (it does: a computation gives a constant inside the arc and half of it at the end points). *Fix*: use the upper limit and Fatou's lemma. Only the upper bound of `φ_h` is needed.
6. **Page 360, constants.** `‖f‖_p` is defined with `dθ/2π` and (4) with the length measure, so `C₄ ∫|f|^p dm = 2πC₄ ‖f‖_p^p`, not `C₄ ‖f‖_p^p`. The choice `C₁ = C₄` is right because `2π ≥ 1`; `C₁ = 2πC₄` is better (`le_lintegral_of_le_rnDeriv`). In the first display of (2) ⟹ (3), `C₂|I| × h ≤` must be `≲`: the area of `S_{I,h}` is `|I|(h - h²/2)`.
7. **Page 360, "when `p = 2`, `|K_λ(z)|²` is nothing but the Poisson kernel".** This is true for `|z| = 1` (`norm_normalizedKernel_two_sq`), not inside the disc.
8. **Page 363, the kernel at a boundary point.** If the norms `‖k_{λ_n}^Θ‖₂` are bounded and `λ_n → λ₀ ∈ 𝕋`, the paper says that `k_{λ₀}^Θ` is correctly defined and belongs to `K_Θ`. This is true, but it is the theorem of Ahern and Clark on angular derivatives, which is not quoted.
   *Fix*: it is not needed. `μ`-a.e. `|k_λ^Θ(ζ)| = |1 - conj(Θ(λ)) ζ|/|1 - conj λ ζ| ≥ |ζ - Θ(λ)|/2`, and `∫|ζ - u|² dμ(ζ)` has a positive minimum for `|u| ≤ 1`, because `μ` is not concentrated at a point (`IsClarkMeasure.exists_le_integral_modelKernel`).
9. **Page 364, the constant `c_{a,λ}`.** A conjugate is missing: `c_{a,λ} = √(1-|a|²)/(1 - a conj(Θ(λ)))` (`modelKernel_frostmanShift`). The modulus is the same, so the proof is not affected.
10. **Abstract and pages 358, 362: "the analogue never holds in any model space".** If `Θ` is a Blaschke factor, `K_Θ` has dimension one, all its functions are multiples of a reproducing kernel, and the reproducing kernel thesis holds for every measure (`reverse_of_degree_one`). *Fix*: any model space of dimension at least two.
11. **Page 361, Remark.** "In Sect. 2 we will show how it can be adapted to any model space": it is Section 3.
12. **Page 362, the meaning of `K_Θ ⊂ L²(μ)`.** (See also the docstring of `theorem3_1_of_degree`: that the image of a general `f ∈ K_Θ` is its radial limit `μ`-a.e. is not claimed.) `μ` can be singular with respect to the length, so the values of `f ∈ K_Θ` on the circle need an explanation. The paper refers to Poltoratski's theorem (radial limits at `μ`-almost every point, for every `f`). It is not needed: the embedding is the bounded operator that extends the restriction to the circle of the functions of `K_Θ` that are continuous on the closed disc, which are dense by Aleksandrov's theorem; and the values of the kernels and of the function `1 - Θ₀` are radial limits (`theorem3_1`).
13. **Misprints.** "is of course" (page 359, printed "if of course"); "if and only if" (page 358, printed "if and only it"); "immediately" (page 362); page 361, "`z = e^{it} ∈ Ī`" is `z = e^{iθ₀}`.

14. **Page 363, "`Θ₀` is not a single Blaschke factor".** For the same conclusion one must also exclude that `Θ₀` is constant (then the Clark measure is zero, or is not defined if `Θ₀ = 1`); the hypothesis on `Θ` does it.
15. **Page 364, the final note** ("the proof works for finite Blaschke products with degree at least 3") is right (`theorem3_1_of_degree`) and sharp (a remark, not formalized): in degree 2 no measure on `𝕋` satisfies the theorem. Indeed `f ∈ K_Θ`, `f ≠ 0`, has at most one zero on `𝕋`, so `∫|f|² dμ = 0` gives `μ = cδ_t`;
    if `ζ₁ ≠ t` is the other point with `Θ(ζ₁) = Θ(t)`, then `k_λ^Θ(t) → 0` as `λ → ζ₁` and the norms `‖k_λ^Θ‖₂` do not tend to zero, so (3.1) fails. The measure `δ₀`, which is not on `𝕋`, works in degree 2 (`finiteBlaschke_dirac`).
16. **Page 362, finite Blaschke products and `δ₀`.** The reverse inequality for the kernels also needs that the norms `‖k_λ^Θ‖₂` are bounded, which is true for a finite product (`finiteBlaschke_dirac`).
17. **Theorem 3.1**: the unimodular constants must be counted as finite Blaschke products (of degree `0`); for them `K_Θ = 0`.
18. **Page 359, the comment that `∫|f|^p dμ` can be infinite** when the density is not bounded is right; it is not formalized.

## 2. What is proved in another way, and why

1. **(3) ⟹ (4)**: continuity from above of `μ` on the windows `S_{I,h}` instead of outer regularity.
2. **The Kadets–Ingham theorem** is quoted from [8]. For this sequence, `|x_n - n| ≤ 1/8` and `e^{π/8} - 1 < 1`, so the classical perturbation argument of Paley and Wiener is enough (`isSamplingPW_pwPointZero`, `not_isSamplingPW_removed`).
3. **Clark's theorem** (the isometry `K_Θ₀ → L²(μ)`) is quoted from [6]. We prove it for the functions `f` with `z f = G₁ + G₂Θ₀`, `G₁` and `G₂` continuous on the closed disc, from the identity `(1-s²)‖f/(1-sΘ₀)‖² = ‖f‖²`, and extend it by density (`IsClarkMeasure.integral_norm_sq`, `IsClarkMeasure.exists_embedding`). It is not needed that the operator is onto.
4. **Aleksandrov's density theorem** is quoted from [3, 5]. We prove it with the theorems of Krein–Smulian, Kolmogorov and Smirnov (`dense_continuous_modelSpace`). Krein–Smulian is in Tau Ceti.
5. **`Θ₀ = 1` `μ`-a.e.** is used without a reference. It follows from the differentiation of measures (`IsClarkMeasure.ae_tendsto_radial`).
6. **Page 364, the measure for `Θ(0) ≠ 0`.** The paper takes `dμ = (1-|a|²)/|1 - conj a Θ|² dμ_a`. `μ_a`-a.e. `Θ = (ζ+a)/(1+conj a ζ)`, so the density is continuous and between two positive constants. We take `μ = μ_a`, with the same embedding: only the constant of (3.1) changes.

## 3. Simplifications

1. **(2) ⟹ (3)**: the lower bound of `φ_h` on `Ī` is not needed. It is formalized because it is part of the claim of the paper (`le_balayage`).
2. **The Paley–Wiener example**: `S ∪ {1/8}` is the zero set of `sin(π(z-1/8)/2) sin(π(z-7/8)/2)`. So `sin(π(z-1/8)/2) sin(π(z-7/8)/2)/(z-1/8)` is a function of `PW_π`, not zero, that vanishes on `S`, and the reverse inequality fails without the Kadets–Ingham theorem.
3. **Kernels with bounded norm in Theorem 3.1**: item 8 of section 1; no subsequences are needed.
4. **Inequality (3.1)**: that `‖k_λ^{Θ₀}‖_{L²(μ)} = ‖k_λ^{Θ₀}‖₂` is the definition of the Clark measure; Clark's theorem is needed only for `K_Θ ⊂ L²(μ)`.
5. **The Crofoot transform**: that it is an isometry is the identity of section 2, item 3, with `a` instead of `s`: the functions `Θⁿf` are orthogonal.

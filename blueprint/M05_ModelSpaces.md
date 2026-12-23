# M05. Model spaces (`Model/Inner.lean`, `Model/Dimension.lean`, `Model/Crofoot.lean`)
We never use the boundary function of `Θ`: only that `|Θ(r e(t))| → 1` for almost every `t` (definition of `IsInner`).

## `Model/Inner.lean`
**`exists_mul_bounded`.** `|G h|² ≤ M² P[|h|²]`, harmonic (`poissonMajorant`), so `exists_eqOn_diskFunction_of_harmonic_majorant` gives `g`, with `‖g‖² ≤ M²‖h‖²`. (`M ≥ 0` because `0 ∈ D`.)
**Pairing by circle means** (helper, see README).
**`exists_innerMul`.** Linear by uniqueness (`eqOn_diskFunction_zero_iff`). Norm: `‖h‖² - ‖Θh‖² = lim_r ∫(1-|Θ_r|²)|h_r|²dm`, and `∫(1-|Θ_r|²)|h_r|² ≤ 2∫|h_r-h|² + 2∫(1-|Θ_r|²)|h|² → 0`, the first by convergence in `L²`, the second by dominated convergence.
Helper worth stating: for `h ∈ H²`, `∫(1-|Θ_r|²)|h_r|² dm → 0` as `r → 1⁻` (used again in M06).
**`modelSpace_congr`.** Unfold the definitions; proved in `scratch/rv2_check2.lean` (`rv2_modelSpace_congr`).
**`backwardShift`.** `S = innerMul isInner_id` is multiplication by `z`, `S* = ` its adjoint. For `|w| < 1`, `z conj(w) k_w = k_w - 1`, so `w (S*f)(w) = ⟪conj(w) k_w, S*f⟫ = ⟪conj(w) z k_w, f⟫ = ⟪k_w - 1, f⟫ = f(w) - f(0)` (`inner_reproducingKernel`; `1 = reproducingKernel 0`). Norms: `f - f(0)·1 = S S*f`, and `1 ⟂ zH²`. Invariance: `⟪Θh, S*f⟫ = ⟪zΘh, f⟫ = 0`.
**`mem_modelSpace_iff`.** The generators of `innerMultiples Θ` are exactly the `innerMul hΘ h` (uniqueness).
**`exists_isModelKernel`.** `k = k_w - conj(Θ(w)) Θ k_w` with `k_w = reproducingKernel w`. Its function is `modelKernel Θ w`. For `h ∈ H²`: `⟪Θh, k⟫ = conj⟪k_w, Θh⟫ - conj(Θ(w))⟪Θh, Θk_w⟫ = conj(Θ(w)h(w)) - conj(Θ(w))conj(h(w)) = 0`. For `f ∈ K_Θ`, `⟪k,f⟫ = f(w) - Θ(w)⟪Θk_w,f⟫ = f(w)`.
**`IsModelKernel.norm_sq`.** `k` is the kernel of the previous result (uniqueness), so `‖k‖² = k(w)`.
**`exists_div_one_sub_mul`.** Let `T = innerMul hΘ`. For `f ∈ K_Θ` the vectors `T^n f` are orthogonal: for `n > m`, `⟪T^n f, T^m f⟫ = ⟪T^{n-m}f, f⟫ = 0`. So `g = Σ_n conj(a)^n T^n f` converges and `‖g‖² = Σ|a|^{2n}‖f‖² = ‖f‖²/(1-|a|²)`. Evaluation at a point is continuous, so `g(z) = Σ conj(a)^nΘ(z)^n f(z) = f(z)/(1 - conj a Θ(z))`. Export also the formula `g = Σ conj(a)^n T^n f` as a helper for Crofoot.

## `Model/Dimension.lean`
For `|a| < 1` let `b_a(z) = (z-a)/(1 - conj a z)`.
**`IsInner.exists_eq_blaschke_mul`.** `Θ₁ = dslope (Θ ∘ b_{-a}) 0 ∘ b_a`, where `b_{-a}` is the inverse of `b_a`. `Complex.norm_dslope_le_div_of_mapsTo_ball` (its hypothesis is with `closedBall`, so `|Θ| ≤ 1` is enough) gives `|Θ₁| ≤ 1`, also at `a`. `|b_a(r e(t))| → 1`, so `|Θ₁(r e(t))| → 1` a.e. The case `a = 0` is `IsInner.exists_eq_mul` of M06.
**`IsFiniteBlaschke.isInner`.** (Tau Ceti: `blaschkeFactor`, `norm_blaschkeFactor_eq_one`, `norm_blaschkeFactor_le_one`, `analyticOnNhd_blaschkeFactor` in `Analysis/Complex/Conformal/BlaschkeProduct`.) Each factor is holomorphic near the closed disc, has modulus `≤ 1` in `D` and `1` on the circle; so the radial limits have modulus `1` everywhere.
**Step (S)** (`finrank_modelSpace_blaschke_mul`). If `Θ = b_a Θ₁` on `D`, `Θ, Θ₁` inner, then `K_{Θ₁} ⊆ K_Θ` and `K_Θ = K_{Θ₁} ⊕ ℂ·Θ₁k_a` (orthogonal, `Θ₁k_a ≠ 0`). Proof: `ΘH² ⊆ Θ₁H²` gives the inclusion. If `f ∈ K_Θ` is orthogonal to `K_{Θ₁}`, then `f ∈ Θ₁H²` (the range of an isometry is closed), `f = Θ₁h`, and `0 = ⟪b_aΘ₁g, Θ₁h⟫ = ⟪b_a g, h⟫` for all `g`, so `h ⟂ b_aH²`. This means `h ∈ K_{b_a}`, and `K_{b_a} = ℂk_a`: `b_a` is inner and `(1 - conj(b_a(w))b_a(z))/(1 - conj w z) = (1-|a|²)/((1 - a conj w)(1 - conj a z))`, so by `exists_isModelKernel` every kernel of `K_{b_a}` is a multiple of `k_a`; if `h ∈ K_{b_a}` and `h ⟂ k_a`, then `h(w) = 0` for all `w`. So `h ∈ ℂk_a`. Conversely `Θ₁k_a ∈ K_Θ`.
Hence `dim K_Θ = dim K_{Θ₁} + 1` (finite if one of them is).
**`IsFiniteBlaschke.finrank_modelSpace`.** Induction on `n` with (S). `n = 0`: `Θ` is a unimodular constant, `ΘH² = H²`, `K_Θ = 0`.
**`isFiniteBlaschke_of_finiteDimensional`.** Induction on `n = dim K_Θ`.
`n = 0`: `ΘH² = H²` (closed subspace with orthogonal complement `0`), so `1 = Θh`, `‖h‖ = ‖1‖ = 1` and `|Θ(0)||h(0)| = 1`, `|h(0)| ≤ 1`, so `|Θ(0)| = 1` and `Θ` is constant (maximum principle).
`n ≥ 1`: the backward shift maps `K_Θ` into itself, so it has an eigenvector `f ≠ 0`, `f(z) - f(0) = μ z f(z)`. Then `f(0) ≠ 0` and `f(z)(1-μz) = f(0)`; `|μ| < 1`: if `|μ| > 1` take `z = 1/μ`; if `|μ| = 1`, `|f(r conj μ)| = |f(0)|/(1-r)` contradicts `norm_diskFunction_le`. So `f = f(0) k_a` with `a = conj μ`. So `k_a ∈ K_Θ`, `a = conj μ`. Then `⟪Θ·1, k_a⟫ = 0` gives `Θ(a) = 0`, and `Θ = b_aΘ₁` by `exists_eq_blaschke_mul`. By (S), `dim K_{Θ₁} = n-1`.

## `Model/Crofoot.lean`
**`IsInner.frostmanShift`.** `|(ζ-a)/(1-conj a ζ)| ≤ 1` for `|ζ| ≤ 1`, and `1 - |Θ_a|² = (1-|a|²)(1-|Θ|²)/|1-conj a Θ|²`.
**`exists_crofoot`.** Let `f ∈ K_Θ`, `g = f/(1-conj a Θ) = Σ conj(a)^nT^nf` (previous module), `(1-|a|²)‖g‖² = ‖f‖²`. So `Uf = √(1-|a|²) g` is a linear isometry into `H²`.
*`Uf ∈ K_{Θ_a}`*: let `h ∈ H²`, `h' = h/(1-conj a Θ) ∈ H²` (`exists_mul_bounded`). Then `Θ_a h = (Θ-a)h'` and
`⟪(Θ-a)h', Σ conj(a)^nT^nf⟫ = Σ_{n≥0}conj(a)^n⟪Th',T^nf⟫ - conj(a)Σ_{n≥0}conj(a)^n⟪h',T^nf⟫`; in the first sum the term `n = 0` is `0` and `⟪Th',T^nf⟫ = ⟪h',T^{n-1}f⟫` for `n ≥ 1`. The two sums cancel.
*Onto*: `Θ` is the Frostman shift of `Θ_a` with the point `-a`. Let `V` be the transform `K_{Θ_a} → K_Θ`. `1 + conj a Θ_a = (1-|a|²)/(1-conj a Θ)`, so `UV = 1` and `VU = 1`. (The second Frostman shift is equal to `Θ` only in `D`: use `modelSpace_congr`.)
**`modelKernel_frostmanShift`.** `1 - conj(Θ_a(w))Θ_a(z) = (1-|a|²)(1-conj(Θ(w))Θ(z))/((1-a conj(Θ(w)))(1-conj a Θ(z)))`. The paper has `1 - conj a Θ(λ)` in the constant `c_{a,λ}`: a conjugate is missing.
**`isFiniteBlaschke_frostmanShift_iff`.** Both conditions are "`dim K = n`" (previous module), and `U` preserves the dimension.

## Implementation notes
* `exists_div_one_sub_mul`: no series `Σ conj(a)^nT^nf`. The quotient `g = f/(1-conj a Θ)` is in `H²` by `exists_mul_bounded` (now `exists_div_one_sub_conj_mul`, for every `h ∈ H²`), and `g = f + conj a Θg` (`eq_add_smul_innerMul`) is an orthogonal decomposition.
* `exists_crofoot`: the orthogonality of `Uf` to `Θ_aH²` follows from the same identity, without series. For surjectivity only `UV = 1` is used.
* `finrank_modelSpace_blaschke_mul`: the sum `K_Θ = K_{Θ₁} + ℂΘ₁k_a` is obtained from `f - Θ₁Θ₁*f ∈ K_{Θ₁}` (`sub_innerMul_adjoint_mem`); `K_{b_a} = ℂk_a` is `eq_smul_reproducingKernel_of_mem`.
* `isFiniteBlaschke_of_finiteDimensional`: `|μ| < 1` follows from `‖f‖² = |f(0)|² + ‖S*f‖²`, without the growth estimate (`norm_lt_one_of_backwardShift_eq_smul`). The two cases are `exists_eqOn_const_of_modelSpace_eq_bot` and `exists_zero_of_finiteDimensional`.
* New public lemmas in `Inner`: `one_sub_norm_le_norm_one_sub_conj_mul`, `one_sub_norm_sq_moebius_le`, `exists_div_one_sub_conj_mul`.
* NOTEBOOK: the paper prints `1 - conj a Θ(λ)` in the constant `c_{a,λ}`; a conjugate is missing (`modelKernel_frostmanShift`).

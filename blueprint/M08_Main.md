# M08. Theorem 3.1 and the finite Blaschke products (`Model/Main.lean`, `Model/FiniteBlaschke.lean`)

## `theorem3_1_of_degree`
`a = Θ(0)`; `|a| < 1` (otherwise `Θ` is constant, a Blaschke product of degree `0`). `Θ_a = frostmanShift a Θ` is inner, `Θ_a(0) = 0`, and it is not a Blaschke product of degree `≤ 2` (M05). `Θ_a = zθ`, `σ` the Clark measure of `θ`, `J_a : K_{Θ_a} → L²(σ)` the embedding (M06), `U : K_Θ → K_{Θ_a}` the Crofoot transform.
On the support of `σ`, `θ = 1`, `Θ_a = ζ` and `Θ = (ζ+a)/(1+conj a ζ)`, so `1 - conj a Θ = (1-|a|²)/(1+conj a ζ)`. Let `c = √(1-|a|²)`.
**The measure** (paper: `dμ = (1-|a|²)/|1-conj a Θ|² dμ_a`): this is `ϱ dσ`, `ϱ(ζ) = |1+conj a ζ|²/c²`, continuous, with `0 < (1-|a|)²/c² ≤ ϱ ≤ 4/c²`. So the spaces `L²(ϱσ)` and `L²(σ)` are equal, with equivalent norms, and **we take `μ = σ`** (the statement asks only for some `μ`).
**The embedding**: `Jf = (c/(1+conj a ζ))·J_a(Uf)`. A bounded multiplier: `c/2 ≤ |c/(1+conj a ζ)| ≤ c/(1-|a|)`. Linear and bounded, `‖Jf‖ ≥ (c/2)‖J_aUf‖`.
**What is not claimed**: that `Jf` is the radial limit of `f` for a general `f ∈ K_Θ` (Poltoratski's theorem).
1. *Continuous functions.* If `F` is a continuous extension of `f`, then on `D`, as `1/(1-conj a Θ) = (1+conj a Θ_a)/c²`: `Uf = cF/(1-conj a Θ) = F(1+conj a zθ)/c = G₁+G₂θ`, `G₁ = F/c`, `G₂ = conj a zF/c`, in the disc algebra. So `J_aUf = F(1+conj a ζ)/c` and `Jf = F` a.e.
2. *Kernels.* `θ(rζ) → 1` `σ`-a.e. (M06), so `Θ_a(rζ) → ζ` and `Θ(rζ) = (Θ_a+a)/(1+conj a Θ_a) → ϑ(ζ) := (ζ+a)/(1+conj a ζ)`; `k_w^Θ(rζ) → (1-conj(Θ(w))ϑ(ζ))/(1-conj w ζ)`. And `k = k_w^Θ` has the form of 1. with `F` replaced by `(1-conj(Θ(w))Θ)k_w`: `Uk = c^{-1}(1+conj a zθ)k_w - conj(Θ(w))c^{-1}(zθ+a)k_w` (because `cΘ/(1-conj a Θ) = (Θ_a+a)/c`), again `G₁+G₂θ`. So `J_aUk = c^{-1}k_w(ζ)[(1+conj a ζ) - conj(Θ(w))(ζ+a)]` and `Jk = k_w(ζ)(1-conj(Θ(w))ϑ(ζ))`: the radial limit.
**General helper** (implement this one; it covers 1 and 2): if `f ∈ K_Θ`, `f = G₁+G₂Θ` with `G_i` in the disc algebra, then `Jf = G₁+G₂ϑ`, and this is the radial limit of `f`, `μ`-a.e.
3. *Inequality (3.1)*. `Uk_w^Θ = ((1 - a conj(Θ(w)))/c)·k_w^{Θ_a}` (`modelKernel_frostmanShift`). For `k_w^{Θ_a} = k_w - conj(Θ_a(w))k_w·zθ`, `J_ak_w^{Θ_a} = (1-conj(Θ_a(w))ζ)/(1-conj w ζ)`, and `exists_le_integral_modelKernel` with `IsModelKernel.norm_sq` gives `‖J_ak_w^{Θ_a}‖ ≥ C‖k_w^{Θ_a}‖`. Multiples and isometries: `‖Jk‖ ≥ (c/2)‖J_aUk‖ ≥ (c/2)C‖Uk‖ = (c/2)C‖k‖`.
4. *Failure.* `f₀ = 1-θ ∈ K_{Θ_a}` (`⟪zθh, 1⟫ = 0`, `⟪zθh, θ⟫ = ⟪zh, 1⟫ = 0`), `f₀ ≠ 0` (else `Θ_a = z`, degree 1), `J_af₀ = 1-1 = 0`. (`1 = reproducingKernel 0`, `θ = innerMul hθ 1`; `zh ∈ H²` by `exists_mul_bounded`.) `g₀ = U^{-1}f₀ ≠ 0`, `Jg₀ = 0`; `g₀ = (1-conj a Θ)f₀/c → 0` radially `μ`-a.e.
5. *Failure for continuous functions.* If `C‖f‖ ≤ ‖Jf‖` for the continuous functions of `K_Θ`, by density (M07) and continuity of `J` it holds for all, also for `g₀`: contradiction.

## `Model/FiniteBlaschke.lean`
**`finiteBlaschke_dirac`.** `|f(0)| ≤ ‖f‖` (`norm_diskFunction_le` at `0`). Kernels: `k_w(0) = 1-conj(Θ(w))Θ(0)`, `|k_w(0)| ≥ 1-|Θ(0)| > 0` (`|Θ(0)| = ∏|a_i| < 1`), and `‖k_w‖² = (1-|Θ(w)|²)/(1-|w|²)` is bounded in `D`: for a product, `1-|Π b_i|² ≤ Σ(1-|b_i|²)`, and `(1-|b_{a}(w)|²)/(1-|w|²) = (1-|a|²)/|1-conj a w|² ≤ (1+|a|)/(1-|a|)`. Last part: `f ↦ f(0)` is a linear functional on a space of dimension `n ≥ 2`.
**`reverse_of_degree_one`.** `dim K_Θ = 1`, `K_Θ = ℂk` for any kernel `k = k_w ≠ 0` (`‖k_w‖² > 0`). `f = ck`: `C‖f‖ = |c|C‖k‖ ≤ |c|N(k) = N(f)`.
So the sentence of the abstract "the analogue never holds in any model space" needs `dim K_Θ ≥ 2`.

## Implementation notes (`Model/Main.lean`)
* The multiplication by `c/(1+conj a ζ)` on `L²(σ)` is `BoundedContinuousFunction.mulLpL` (Tau Ceti).
* The "general helper" is split: `ae_eq_of_decomp` (value of `Jf`) and `ae_eq_and_tendsto_of_decomp` (with the radial limit).
* `1 - θ` in part 4 is `diskFunction_one_sub_innerMul` of `Model/Radial`.

## Implementation notes (`Model/FiniteBlaschke.lean`)
* The bound of `(1-|b_a(w)|²)/(1-|w|²)` used is `(1-|a|²)/(1-|a|)²` (`one_sub_norm_sq_moebius_le`, in `Model/Inner`), equal to `(1+|a|)/(1-|a|)`.

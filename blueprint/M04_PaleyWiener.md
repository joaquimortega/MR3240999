# M04. The example in the Paley–Wiener space (`PaleyWiener/Kadets.lean`, `PaleyWiener/Main.lean`)
`PW_π = paleyWienerLp π 2` (toolkit, type in radians). By `mem_paleyWienerLp_two_iff`, `f ∈ PW_π` iff `f(z) = ∫_{-π}^{π} φ(s)e^{isz}ds`, `φ ∈ L²(-π,π)`; Plancherel: `‖f‖²_{L²(ℝ)} = 2π‖φ‖²`. `y_n = pwPointZero n`; `|y_n - n| ≤ 1/8`, `y_0 = 0`, `y_n = x_n` for `n ≠ 0`.

## Kadets–Ingham for this sequence
Let `U, A : L²(-π,π) → ℓ²(ℤ)`, `(Uφ)_n = f(n)`, `(Aφ)_n = f(y_n)`. `U/√(2π)·…` is unitary up to a constant: `Σ|f(n)|² = ‖f‖²_{L²(ℝ)} = 2π‖φ‖²` and `U` is onto (`hasSum_norm_sq_paleyWienerFunction_lattice`, `exists_hilbertBasis_paleyWienerFunction` with `a = 0`).
With `δ_n = y_n - n`, `e^{isy_n} - e^{isn} = Σ_{k≥1} (iδ_n s)^k/k! · e^{isn}`, so `(A-U)φ = Σ_{k≥1} (1/k!) D^k U(M^kφ)`, where `M` is multiplication by `is` (`‖M‖ ≤ π`) and `D` is multiplication by `δ_n` in `ℓ²` (`‖D‖ ≤ 1/8`). So `‖A - U‖ ≤ ‖U‖ Σ_{k≥1}(π/8)^k/k! = κ‖U‖`, `κ = e^{π/8} - 1 < 1` (`e^{π/8} < e^{0.4} < 1.5`).
Hence `A = U(1 + U^{-1}(A-U))` is invertible (Neumann series; `U^{-1}` has norm `1/‖U‖`), and `(1-κ)²‖f‖² ≤ Σ|f(y_n)|² ≤ (1+κ)²‖f‖²`.
- `exists_unique_interpolation_pwPointZero`: `A` is bijective.
- `isSamplingPW_pwPointZero`: the two inequalities (`tsum` in `ℝ≥0∞`).
- `not_isSamplingPW_removed m`: let `f` be the solution of `f(y_n) = δ_{nm}`. `f ≠ 0`, so `‖f‖ > 0`, and `Σ_{n≠m}|f(y_n)|² = 0`.

## The kernels (`w = u + iη`)
**First**: `pwKernel w z = TauCeti.paleyWienerKernel π (conj w) z` (proved in `scratch/rv1_b.lean`). Then `integral_norm_paleyWienerKernel_sq_eq_sinh`, `integral_norm_paleyWienerKernel_ofReal_sq` and `paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel` of Tau Ceti give the three facts on norm and reproduction.
**`lineNormSq_pwKernel`.** `sinc(π(z-w)) = (2π)^{-1}∫_{-π}^{π} e^{is(z-w)}ds`, so the density is `φ(s) = (2π)^{-1}e^{-isw}` and `‖·‖² = 2π∫|φ|² = (2π)^{-1}∫_{-π}^{π} e^{2ηs}ds = sinh(2πη)/(2πη)`. For `η = 0` it is `1`. See also `TauCeti.paleyWienerKernel`, `integral_norm_paleyWienerKernel_ofReal_sq`.
**`pwKernel_normalization`.** With `x = 2π|η|`: `x/sinh x ≃ (1+x)e^{-x}` for `x ≥ 0`: `sinh x ≤ xe^x` and `sinh x ≤ e^x/2` give `x/sinh x ≥ max(1, 2x)e^{-x} ≥ ½(1+x)e^{-x}`; and `sinh x = (e^x/2)(1-e^{-2x}) ≥ (e^x/2)(2x/(1+2x))` gives `x/sinh x ≤ (1+2x)e^{-x}`.
**`pwKernel_reproducing`.** The kernel at `w` in the sense of Hilbert spaces is `sinc(π(z - conj w))`: `∫ f(x) conj(k(x))dx = 2π∫φ(s)·(2π)^{-1} e^{isw} ds = f(w)`. (The paper writes `K_λ` with `λ` instead of `conj λ`: the same family.)
**`pwMeasure_carleson`.** The upper sampling inequality, dropping `n = 0`; `lintegral` for a sum of Dirac measures is the `tsum`.
**`pwMeasure_not_reverse`.** `not_isSamplingPW_removed 0`: with `f` from its proof, `∫|f|²dμ = 0 < ‖f‖²`. (Helper: state it as "there is `f ∈ PW_π`, `f ≠ 0`, `f(x_n) = 0` for all `n ≠ 0`".)

**`pwMeasure_reverse_kernel`.** We need `Σ_{n≠0}|sinc(π(x_n-w))|² ≥ δ‖k_w‖²`. For all complex `v`, `|sin(α+iβ)|² = sin²α + sinh²β`.
*Case `|η| ≥ 1`.* `|sin π(x_n-w)|² ≥ sinh²(πη) ≥ c e^{2π|η|}`. The `n ≠ 0` with `|n-u| ≤ |η|+2` are at least `|η|` in number, and for them `|x_n - w|² ≤ (|η|+3)² + η² ≤ 17η²`. So the sum is `≥ |η|·c e^{2π|η|}/(17π²η²)`, and `‖k_w‖² ≤ e^{2π|η|}/(4π|η|)`.
*Case `|η| ≤ 1`.* **The paper is wrong here**: it bounds the sum below by the term of the nearest point `x_{n₀}`, and for `w = -1/8` the nearest points are `x_{-1} = -9/8` and `x_1 = 7/8`, both at distance exactly `1`, where `sinc` vanishes. Correction: use two consecutive points. There are `m, m+1 ≠ 0` with `|x_m - w|, |x_{m+1} - w| ≤ R` (an absolute constant, e.g. `R = 6`): take `m = ⌊u⌋` if `m ∉ {-1,0}`, and `m = 1` otherwise.
`d = x_{m+1} - x_m ∈ {3/4, 5/4}`, so `|cos πd| = |sin πd| = 1/√2`. With `v = π(x_m - w)`: `sin(v+πd) = sin v cos πd + cos v sin πd`, so `|cos v| ≤ √2|sin(v+πd)| + |sin v|`, and `1 = |sin²v + cos²v| ≤ |sin v|² + (√2|sin(v+πd)| + |sin v|)² ≤ 3|sin v|² + 4|sin(v+πd)|²`, so `|sin v|² + |sin(v+πd)|² ≥ 1/4`.
`|sinc(π(x_j-w))|² ≥ |sin π(x_j-w)|²/(π²R²)`, also for `x_j = w`. So the sum is `≥ 1/(4π²R²)`, and `‖k_w‖² ≤ sinh(2π)/(2π)` (or `1`).
Then divide by the norm: `|pwNormalizedKernel|² = |pwKernel|²/lineNormSq`, `0 < lineNormSq < ∞`.

*Simplification* (NOTEBOOK, not used): `S ∪ {1/8}` is the zero set of `sin(π(z-1/8)/2) sin(π(z-7/8)/2)`, so `sin(π(z-1/8)/2) sin(π(z-7/8)/2)/(z-1/8)` is a function of `PW_π` that vanishes on `S`: the Kadets–Ingham theorem is not needed.

## Implementation notes
* `A - U` is not summed as a series of operators: each entry `((A - U)φ)_n` is dominated by the `n`-th entry of one vector of `ℓ²(ℤ)` of norm at most `κ‖φ‖` (`sum_norm_sq_sub_le`). `U` is `repr` of the toolkit's Hilbert basis; `(Uφ)_n = (2π)^{-1/2} f(n)`, and `A` is `U` plus a perturbation of norm `≤ κ`.
* `|x_n - n| ≤ 1/8` is the public `abs_pwPoint_sub_le`, and `lineNormSq f = ∫|f|²` for `f ∈ L²` is the public `lineNormSq_eq_ofReal_integral` (both in `Kadets`).

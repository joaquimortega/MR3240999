# M01. The norm of `H^p` and the norm of the reproducing kernels (`Hardy/Norm.lean`)
Depends on `Defs`, `AnalysisToolkit.monotoneOn_circleAverage_norm_rpow` (Hardy's monotonicity theorem on `Ico 0 R`).

**`hardyNormPow_eq_circleAverage`.** Let `A(r)` be the mean of `|f|^p` on `|z| = r`. `A` is nondecreasing on `[0,1)`. `(r,θ) ↦ |f(re^{iθ})|^p` is continuous on the compact set `[0,1] × [0,2π]`, so `A` is continuous on `[0,1]` (`continuousOn` of a parametric interval integral, or uniform continuity).
Hence `sup_{r<1} A(r) = lim_{r→1⁻} A(r) = A(1)`; pass to `ENNReal.ofReal`, which is continuous and monotone (the supremum of a monotone function that converges is its limit).

**`lintegral_arcLength`.** Change of variables in the map that defines `arcLength` (`lintegral_map` needs measurability of `|f|^p`: `f` is only continuous on the closed disc, so replace `f` by its restriction, or use `ContinuousOn` on the sphere and `AEMeasurable` with `arcLength (sphere)ᶜ = 0`; `circlePoint` is a measurable embedding on `Ioc 0 (2π)`).
Then `∫⁻ = ofReal ∫_0^{2π} |f(e^{iθ})|^p dθ = ofReal (2π A(1))`, and the previous result. `‖f‖ₑ^p = ofReal (‖f‖^p)`.

**`isHardy_of_continuousOn`.** `f` is bounded on the closed disc; the norm is the `1/p` power of a finite number.

**`lintegral_kernel_le`.** Put `ζ = conj(e^{iθ}) z ρ`, so the integrand is `|1 - ρ|z| e^{i(α-θ)}|^{-p}` with `z = |z|e^{iα}`. Let `ρ' = ρ|z| ≤ ρ` and `s = α - θ`. Two lower bounds:
(i) `|1 - ρ'e^{is}| ≥ 1 - ρ' ≥ 1 - ρ`;
(ii) `|1 - e^{is}| ≤ |1 - ρ'e^{is}| + (1-ρ') ≤ 2|1 - ρ'e^{is}|` and `|1 - e^{is}| = 2|sin(s/2)| ≥ 2|s|/π` for `|s| ≤ π` (toolkit: `two_div_pi_mul_abs_le_norm_circleExp_sub_one`), so `|1 - ρ'e^{is}| ≥ |s|/π`.
The integrand is nonnegative and `2π`-periodic and `(a,b)` has length at most `2π`, so the integral is at most the one over `s ∈ (-π,π)`. With `δ = 1-ρ ∈ (0,1]`:
`∫_{|s|≤πδ} δ^{-p} ds + 2∫_{πδ}^{∞} (s/π)^{-p} ds = 2πδ^{1-p} + 2πδ^{1-p}/(p-1) = 2π (p/(p-1)) δ^{1-p}`.

**`hardyNormPow_szegoKernel_le`.** For each `r < 1` the mean of `|k_w|^p` on `|z| = r` is `(2π)^{-1}∫_0^{2π} |1 - conj(w) r e^{iθ}|^{-p} dθ`. Use the previous lemma with `ρ = |w|`, `z = r e^{iβ}` for a suitable unimodular factor, after `θ ↦ -θ` (the modulus of `1 - conj(w) r e^{iθ}` equals that of its conjugate `1 - w r e^{-iθ}`; with `w = |w|e^{iβ}` it is `1 - conj(|w|e^{iθ}) (r e^{iβ})`).

**`le_hardyNormPow_szegoKernel`.** `k_w` is in the disc algebra, so the norm is the mean on the unit circle. If `w = ρe^{iβ}`, for `|s| ≤ 1-ρ` (`≤ π`) `|1 - ρe^{is}| ≤ (1-ρ) + ρ|1-e^{is}| ≤ 2(1-ρ)`. So the mean is at least `(2π)^{-1} · 2(1-ρ) · (2(1-ρ))^{-p} = (2^p π)^{-1}(1-ρ)^{1-p}`.

**`hardyNorm_szegoKernel`.** Powers `1/p` of the two estimates; `(1-p)/p = -(1-1/p)`.

**`norm_normalizedKernel_two_sq`.** `‖k_w‖_2² = 1/(1-|w|²)` (mean of `|1 - conj w z|^{-2}` on the unit circle: `TauCeti.circleAverage_inv_norm_sub_sq_of_mem_ball` in `TauCeti.Analysis.Complex.Poisson.InverseSquare`, or `TauCeti.circleAverage_poissonKernel`, or `norm_reproducingKernel_sq`), and for `|z| = 1`, `|1 - conj w z| = |z - w|`. So `|K_w(z)|² = (1-|w|²)/|z-w|² = poissonKernel 0 w z`. The paper says this for all `z`; it is true only on the circle (NOTEBOOK).

## Implementation notes
- `lintegral_kernel_le`: the estimate over the whole circle is the private lemma `intervalIntegral_kernel_le`. The integrand is even in `s`, so it is integrated over `(0, π)`, split at `π(1-ρ)`; the lower bound (ii) is proved only for `0 ≤ s ≤ π` (`div_pi_le_norm_one_sub_mul_exp`), and the second integral stops at `π` instead of `∞`.
- New public lemmas of `Hardy/Norm`: `hardyNorm_rpow`, `differentiableOn_szegoKernel`, `continuousOn_szegoKernel`. That `1 - conj w z ≠ 0` and `|1 - conj w z| = |z - w|` for unimodular arguments come from Tau Ceti.
- New module `Hardy/Circle` (imported by `Norm` and `Window`): facts on `circlePoint` (from `circleMap`), measurability of arcs and windows, and `setLIntegral_circlePoint`, the integral over any period.

# M03. The balayage argument and Theorem 2.1 (`Hardy/Balayage.lean`, `Hardy/Main.lean`)
Depends on M01, M02. `1 < p`. For an arc `I` of length `ℓ` and `h ∈ (0,1)`,
`φ_h(z) = h^{-1} ∫_{S_{I,h}} (1-|w|²)^{p-1} |1 - conj w z|^{-p} dA(w)` (`balayage p I h z`).

**Polar coordinates** (helper). For `g ≥ 0` measurable, `∫⁻_{window I h} g = ∫⁻_{r ∈ Icc (1-h) 1} ∫⁻_{θ ∈ Ioo a b} ofReal r · g(r e^{iθ})` with `a, b` from `IsArc`. (`AnalysisToolkit.lintegral_eq_lintegral_circleMap`, in `AnalysisToolkit.Complex.Polar`, with an indicator; then periodicity in `θ`; end points and `z = 0` are null.)

**`balayage_le`** (paper, "integrating in polar coordinates"). For `|z| ≤ 1`, `r = |w| < 1`: `(1-r²)^{p-1} ≤ 2^{p-1}(1-r)^{p-1}` and by `lintegral_kernel_le` the integral in `θ` is `≤ 2π (p/(p-1)) (1-r)^{1-p}`. So `φ_h(z) ≤ h^{-1}∫_{1-h}^1 2^{p-1} 2π p/(p-1) dr = 2^p π p/(p-1)`.
*Gap of the paper*: it writes this only for `z ∈ Ī`, and the bound is needed for all `z` in the closed disc, because `μ` lives there.

**`tendsto_balayage_zero`** (paper). `K = closure I` is compact, `z ∉ K`, `|z| ≤ 1`. The continuous function `ζ ↦ |1 - conj ζ z|` does not vanish on `K` (`|ζ| = 1`: `conj ζ z = 1` gives `z = ζ`), so it is `≥ 2δ > 0` there. For `w ∈ S_{I,h}`, `|w - w/|w|| ≤ h`, so `|1 - conj w z| ≥ 2δ - h ≥ δ` for `h ≤ δ`. Then `φ_h(z) ≤ h^{-1} δ^{-p} (2h)^{p-1} · ℓh → 0` (area of `S_{I,h}` is `≤ ℓh`; `1-|w|² ≤ 2h`; `p > 1`).

**`le_balayage`** (paper). `z = e^{iθ₀}`, `θ₀ ∈ [a,b]`, `h ≤ min(ℓ,1)`. For `w = (1-t)e^{iθ}`, `|1 - conj w z| = |e^{iθ₀} - (1-t)e^{iθ}| ≤ |θ-θ₀| + t ≤ 2t` if `|θ-θ₀| ≤ t`; `(1-|w|²)^{p-1} ≥ t^{p-1}`. As `t ≤ ℓ`, `{θ ∈ (a,b) : |θ-θ₀| ≤ t}` contains an interval of length `t/2` at least. So
`φ_h(z) ≥ h^{-1}∫_0^h (t/2) t^{p-1}(2t)^{-p}(1-t) dt = 2^{-p-1}(1 - h/2) ≥ 2^{-p-2}`. This lower bound belongs to the claim of the paper on `lim φ_h`, but (2) ⟹ (3) does not need it.

**`le_lintegral_balayage`** (2.1). By `le_hardyNormPow_szegoKernel`, `|K_w(z)|^p = |1 - conj w z|^{-p}/‖k_w‖_p^p ≤ 2^pπ (1-|w|)^{p-1}|1 - conj w z|^{-p} ≤ 2^pπ (1-|w|²)^{p-1}|1 - conj w z|^{-p}`. (`toReal`: `‖k_w‖_p` is finite and positive.)
Integrate the hypothesis over `S_{I,h}` (points with `|w| = 1` are null): `C·A(S_{I,h}) ≤ 2^pπ ∫_{S_{I,h}}∫ (1-|w|²)^{p-1}|1 - conj w z|^{-p} dμ(z) dA(w) = 2^pπ h ∫ φ_h dμ` (Tonelli; the integrand is measurable in `(w,z)`), and `A(S_{I,h}) = ℓ(h - h²/2) ≥ ℓh/2`. So `c = C/(2^{p+1}π)`.

**`exists_le_window`** (2) ⟹ (3). Given an arc `I ⊇ circlePoint '' Ioo a b`, let `J = circlePoint '' Icc a' b'` be the closed arc with the same centre and length `ℓ/2`; `J ⊆ I`, and `J ⊆ window I ℓ`. Apply (2.1) to `J`, `h = h_n → 0`: `cℓ/2 ≤ ∫ φ_{h_n} dμ`. Reverse Fatou (`limsup_lintegral_le`, dominated by the constant of `balayage_le`; `μ` finite and carried by the closed disc):
`cℓ/2 ≤ ∫ limsup φ_{h_n} dμ ≤ C' μ(J)`, because the limsup is `0` outside `J` and `≤ C'` on `J`. So `μ(window I ℓ) ≥ μ(J) ≥ cℓ/(2C')`.
*Differences with the paper*: the proof of the paper gives `μ(Ī) ≳ |I|`; for the windows of arcs that are not closed one goes to a smaller closed arc. The limit of `φ_h` on `Ī` is not proved there to exist (it does exist), so we use the upper limit instead of "dominated convergence".

**`le_lintegral_of_le_rnDeriv`** (4) ⟹ (1). `∫|f|^p dμ ≥ ∫_{sphere}|f|^p dμ ≥ ∫ |f|^p (dν/dm) dm ≥ C∫|f|^p d arcLength = 2πC‖f‖_p^p` (`withDensity_rnDeriv_le`, `lintegral_arcLength`). The paper writes the equality `C₄∫|f|^p dm = C₄‖f‖_p^p`, forgetting `2π`; its choice `C₁ = C₄` is still valid because `2π ≥ 1`.

**`theorem2_1`.** 1 ⟹ 2: `k_w` is in the disc algebra (the pole `1/conj w` is outside the closed disc), so `IsHardy`; apply (1) to `k_w` and divide by `‖k_w‖_p^p ∈ (0,∞)`. 2 ⟹ 3: `exists_le_window`. 3 ⟹ 4: `le_rnDeriv_of_le_window`. 4 ⟹ 1.

**`reverseCarleson_iff_restrict_sphere`.** Apply `theorem2_1` to `μ` and to `μ.restrict (sphere 0 1)`; condition (4) is the same, `(μ.restrict S).restrict S = μ.restrict S`.

## Implementation notes
- `tendsto_balayage_zero`: the lower bound `δ ≤ |1 - conj w z|` on the thin windows is the private lemma `exists_le_norm_one_sub_conj_mul`, with `δ = min (ε/2) (1/2)`, `ε` a lower bound on `closure I`; positivity on `closure I` is `|1 - conj ζ z| = |z - ζ|`.
- `le_balayage` (SIMPLIFICATION): the set `{θ ∈ (a,b) : |θ-θ₀| ≤ t}` contains an interval of length `t` (not only `t/2`), and the factor `(1-t)` of polar coordinates is bounded by its integral over `(1-h,1)`, which is at least `h/2`. The constant is `2^{-p-1}`. The two pointwise steps are `div_le_kernel` and `le_lintegral_arc_kernel`.
- `le_lintegral_balayage` only assumes `μ` s-finite.
- `measurableSet_of_arc` and `measurableSet_window` are now public, in `Hardy/Circle`.

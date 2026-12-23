# M06. The Clark measure and the case `Θ(0) = 0` (`Model/Clark.lean`, `Model/Radial.lean`, `Model/Origin.lean`)
`θ` is inner (the `Θ₀` of the paper), `Θ = zθ`. If `θ ≡ 1` in `D` (this happens as soon as `θ(z) = 1` at one point of `D`), then in Lean `(1+θ)/(1-θ) = 0`, the Clark measure is `0`, `K_θ = 0`, and all the statements are trivial. Treat this case first; in the rest `θ ≠ 1` in `D`.

## `Model/Clark.lean`
**`exists_isClarkMeasure`.** `F = (1+θ)/(1-θ)` is holomorphic and `Re F = (1-|θ|²)/|1-θ|² ≥ 0`: `exists_isFiniteMeasure_eq_herglotzTransform_add`. `Re((ζ+z)/(ζ-z)) = (1-|z|²)/|ζ-z|²`. Conversely `IsClarkMeasure` gives `Re σ.herglotzTransform = Re F`.

**Dilations (helper).** Let `F` be holomorphic in `D` with `Re F ≥ 0`, and `σ` finite with `Re σ.herglotzTransform = Re F`. The measures `σ_r` with density `Re F(rζ)` for the normalized measure of `Circle` converge weakly to `σ` as `r → 1⁻`: `Re σ_r.herglotzTransform(z) = Re F(rz)` (Poisson formula for the function `F_r`, harmonic near the closed disc) `→ Re F(z)`; use `tendsto_finiteMeasure_of_re_herglotzTransform_tendsto`.
(Tau Ceti, `MeasureTheory/Group/Circle`: `circleDensityMeasure`, `isFiniteMeasure_circleDensityMeasure`, `integral_circleDensityMeasure` are these measures; the private lemma `exists_isFiniteMeasure_comp_mul_eq_integral_add_div_sub` of `Complex/Herglotz/Basic` has a proof to follow; `AddCircle.integral_haarAddCircle_comp_toCircle` relates `haarAddCircle` and `circleAverage`. The normalized measure of `Circle` is the image of `haarAddCircle` by `toCircle`.)

**`IsClarkMeasure.integral_norm_sq`.** Let `0 < s < 1`, `F_s = (1+sθ)/(1-sθ)`, `Re F_s = (1-s²|θ|²)/|1-sθ|²`, and `σ_s` its measure (sθ is not inner, but only the Herglotz theorem is used). `Re F_s → Re F` pointwise, so `σ_s → σ` weakly as `s → 1⁻`. Let `M` be a bound for `|G₂|`. All means are on `|z| = r`, `r → 1⁻`.
1. `∫|G₁+G₂|²dσ_s = lim_r ∫|G₁(rζ)+G₂(rζ)|² Re F_s(rζ)dm` (weak convergence of the dilations and uniform convergence `G_i(r·) → G_i` on the circle).
2. On `|z| = r`, `z f = G₁+G₂θ`. `∫|z f|² Re F_s dm = r²∫|f|²(1-s²)/|1-sθ|² + r²∫|f|²s²(1-|θ|²)/|1-sθ|²`. The second term is `≤ (1-s)^{-2}∫(1-|θ_r|²)|f_r|² → 0` (helper of M05). The first tends to `(1-s²)‖f/(1-sθ)‖² = ‖f‖²` by `exists_div_one_sub_mul` with `a = s`.
3. `|(G₁+G₂) - (G₁+G₂θ)| = |G₂||1-θ| ≤ M|1-θ|` and `|1-θ| ≤ |1-sθ| + (1-s)|θ| ≤ 2|1-sθ|`. So `∫|G₂|²|1-θ|²Re F_s dm ≤ 4M²∫(1-s²|θ_r|²)dm → 4M²(1-s²)` (as `∫|θ_r|²dm → 1`).
4. Triangle inequality in `L²(Re F_s(r·)dm)` and `r → 1`: `|(∫|G₁+G₂|²dσ_s)^{1/2} - ‖f‖| ≤ 2M√(1-s²)`. Let `s → 1`: `∫|G₁+G₂|²dσ = ‖f‖²`.

**`IsClarkMeasure.exists_embedding`.** Let `𝒟 ⊆ K_θ` be the subspace of the `f` for which `G₁, G₂` exist. If `(G₁,G₂)` and `(G₁',G₂')` represent the same `f`, the previous identity for the difference (`f = 0`) gives `G₁+G₂ = G₁'+G₂'` `σ`-a.e. So `J₀f = conj ζ (G₁+G₂)` is well defined on `𝒟`, linear and isometric (`|ζ| = 1`). `𝒟` contains the kernels: `z k_w^θ = z/(1-conj w z) - conj(θ(w)) z/(1-conj w z) θ`. The kernels span a dense subspace (`f ⟂` all the kernels gives `f(w) = 0` for all `w`). Extend by density: `LinearMap.extendOfIsometry`, `extendOfIsometry_eq` (`Mathlib/Analysis/Normed/Operator/Extend`: dense range and `‖f x‖ = ‖e x‖`).
This is Clark's unitary operator; we do not need that it is onto.

## `Model/Radial.lean`
**`ae_tendsto_radial`.** `P(z) = ∫(1-|z|²)/|ζ-z|²dσ(ζ) = (1-|θ|²)/|1-θ|²`.
(a) *`σ ⟂ m`.* `x = 1-θ ∈ H²`, `x ≠ 0`. There are `r_n → 1⁻` such that for almost every `t`, `x(r_n e(t)) → x(t)` (convergence in `L²`, hence in measure, hence a.e. for a subsequence) and `x(t) ≠ 0` (`HardySpace.ae_ne_zero`). As `|θ(r_n e(t))| → 1`, `P(r_n e(t)) → 0` for almost every `t`.
For `ζ` in the circle, `1/2 ≤ r < 1` and `|τ-ζ| ≤ 1-r`: `|τ-rζ| ≤ 2(1-r)`, so `P(rζ) ≥ (1-r²)/(4(1-r)²) σ(B(ζ,1-r)) ≥ σ(B(ζ,1-r))/(4(1-r))` (*).
So `liminf σ(B(ζ,δ))/δ = 0` `m`-a.e.; `m(B(ζ,δ)) ≃ δ`; the derivative `dσ/dm` exists `m`-a.e. as the limit of `σ(B)/m(B)` (Besicovitch, for the images of the measures in `ℂ`), so it is `0` `m`-a.e. and `σ ⟂ m`.
(b) By the same theorem with the measures exchanged, `m(B(ζ,δ))/σ(B(ζ,δ)) → (dm/dσ)(ζ) = 0` for `σ`-a.e. `ζ`. So `σ(B(ζ,δ))/δ → ∞` and by (*) `P(rζ) → ∞` as `r → 1⁻`.
Details: only `m(B(ζ,δ)) ≥ δ/π` (`0 < δ ≤ π`) is needed, from `|e(t)-e(s)| ≤ 2π|t-s|`. `Circle` has no `HasBesicovitchCovering` instance, so use the images in `ℂ`; `ae_map_iff` and the measurability of `rnDeriv` go back. `Besicovitch.ae_tendsto_rnDeriv` has closed balls, as (*). The a.e. convergent sequence: `TendstoInMeasure.exists_seq_tendsto_ae'` with `tendsto_eLpNorm_diskFunction_sub` (`HardySpace.exists_seq_tendsto_ae` is private).
(c) `P(z) ≤ |1+θ|/|1-θ| ≤ 2/|1-θ(z)|`, so `|1-θ(rζ)| ≤ 2/P(rζ) → 0`.
The limit is also nontangential (the same proof), but we only state the radial limit.

## `Model/Origin.lean`
**`IsInner.exists_eq_mul`.** The case `a = 0` of `IsInner.exists_eq_blaschke_mul` (M05). Directly: `θ = Θ/z` with the removable singularity (`dslope Θ 0`). `|θ| ≤ 1` by Schwarz's lemma. `|θ(r e(t))| = |Θ(r e(t))|/r → 1`.
**Structure (paper: `K_Θ = ℂ ⊕ zK_θ`).** For `f ∈ K_Θ` `S*f` is `backwardShift f` (M05). `⟪θh, S*f⟫ = ⟪zθh, f⟫ = 0`, so `S*f ∈ K_θ` (`backwardShift_mem_of_eq_mul`); `f = f(0) + z S*f` and `‖f‖² = |f(0)|² + ‖S*f‖²`.
**`finrank_modelSpace_le`.** `f ↦ (f(0), S*f)` is injective into `ℂ × K_θ`; or `finrank_modelSpace_blaschke_mul` with `a = 0`.
**`exists_embedding_mul`.** With `J₀` the embedding of `K_θ`, `Jf = f(0) + ζ J₀(S*f)`, bounded. If `f = G₁+G₂θ`, then `z S*f = (G₁-f(0)) + G₂θ`, so `J₀(S*f) = conj ζ (G₁-f(0)+G₂)` and `Jf = G₁+G₂`.
Remark: this is where the decomposition of the paper is needed: for `f` continuous on the closed disc, `S*f` is also continuous, while the components of `f` in `K_Θ = K_θ ⊕ ℂθ` are not.
**`measure_compl_singleton_ne_zero`.** If `σ({ζ}ᶜ) = 0`, `L²(σ)` has dimension `≤ 1` (every function is a.e. constant), so by `J₀` `dim K_θ ≤ 1`, `dim K_Θ ≤ 2`, and by M05 `Θ` is a Blaschke product of degree `≤ 2`. (Paper: "the support of `μ` contains at least two points, since `Θ₀` is not a single Blaschke factor".)
**`exists_le_integral_modelKernel`** (inequality (3.1)). Write `N(w)² = (1-|Θ(w)|²)/(1-|w|²) = ‖k_w^Θ‖²`, `I(w)² = ∫|(1-conj(Θ(w))ζ)/(1-conj w ζ)|²dσ = ‖Jk_w^Θ‖²`, `A = σ(T)^{1/2}`.
*Large norms* (paper): `k_w^Θ = k_w^θ + conj(θ(w))θ`, orthogonal; `N(w)² = ‖k_w^θ‖² + |θ(w)|²`, so `‖k_w^θ‖ ≥ N(w) - 1`. `Jk_w^Θ = J₁k_w^θ + conj(θ(w))·1`, where `J₁k_w^θ` has values `(1-conj(θ(w)))/(1-conj w ζ)` and `∫|1-θ(w)|²/|1-conj w ζ|²dσ = |1-θ(w)|² P(w)/(1-|w|²) = (1-|θ(w)|²)/(1-|w|²) = ‖k_w^θ‖²` (definition of the Clark measure: no embedding needed). So `I(w) ≥ N(w) - 1 - A ≥ N(w)/2` if `N(w) ≥ R := 2(1+A)`.
*Bounded norms.* `|1-conj w ζ| ≤ 2`, so `I(w)² ≥ ¼∫|1-conj(Θ(w))ζ|²dσ = ¼∫|ζ-Θ(w)|²dσ ≥ v/4`, `v = min_{|u|≤1}∫|ζ-u|²dσ(ζ)`. The integral is continuous in `u` and positive for each `u`, because `σ` is not concentrated at `u` (nor zero); so `v > 0`. If `N(w) ≤ R`, `I(w) ≥ (√v/(2R))N(w)`.
*Difference with the paper*: the paper takes `λ_n → λ₀` in the closed disc and the kernel `k_{λ₀}^Θ` at a boundary point, which "is correctly defined and belongs to `K_Θ`" by a theorem on angular derivatives that is not quoted. Using compactness only for the value `u = Θ(λ)` avoids the boundary kernels.

## Implementation notes (`Model/Clark.lean`)
* The case `θ ≡ 1` is `IsInner.eqOn_one_or_ne_one`, `IsClarkMeasure.eq_zero_of_eqOn_one`, `eq_zero_of_mem_modelSpace_of_eqOn_one`.
* The dilation helper is `tendsto_integral_radial_mul_re`, stated directly for integrals of uniformly convergent functions against the densities `Re F(r·)` (so steps 1 of the identity and the weak convergence are one statement).
* The Herglotz measure of `(1+g)/(1-g)`, `|g| ≤ 1`, `g ≠ 1`, is one lemma, used for `g = θ` and `g = sθ`; `s → 1⁻` is taken along a sequence.
* SIMPLIFICATION: in step 4 the triangle inequality in `L²` is replaced by `|b+c|² ≤ (1+δ)|b|² + (1+δ⁻¹)|c|²`, then `δ → 0`; no square roots.
* The embedding is `IsClarkMeasure.exists_embedding_smul` (followed by a unimodular multiplier, also used in `Model/Origin`). `𝒟` is replaced by the submodule of the pairs `(f, G₁+G₂)` in `H² × C(T)`, so no choice of `G₁, G₂` and no separate well-definedness argument is needed.
## Implementation notes (`Model/Radial.lean`, `Model/Origin.lean`)
* `Radial`: the proof is in three private steps: `P(r_n e(t)) → 0` almost everywhere (`exists_seq_tendsto_ae_poissonRe_zero`), `σ ⟂ m` (`mutuallySingular_circleLebesgue`), `P(rζ) → ∞` `σ`-a.e. (`ae_tendsto_poissonRe_atTop`). The function `x = 1-θ ∈ H²` is `1 - innerMul θ 1` (public `diskFunction_one_sub_innerMul`, also used in `Model/Main`), and `P → ∞` is used in (c) through `P·|1-θ| ≤ 2`.
* `Radial` uses the a.e. statement `TendstoInMeasure.exists_seq_tendsto_ae` (not the primed version).
* `Origin` imports `Model/Clark` and not `Model/Radial`; `Model/Main` imports `Radial` itself.
* `exists_le_integral_modelKernel`: the two cases are the private lemmas `div_four_le_integral_of_le` (large norms: `I² ≥ N²/4`) and `integral_norm_sub_sq_div_le` with `exists_pos_le_integral_norm_sub_sq` (bounded norms).


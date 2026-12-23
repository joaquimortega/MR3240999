# M07. Aleksandrov's density theorem (`Model/KreinSmulian.lean`, `Model/Kolmogorov.lean`, `Model/Aleksandrov.lean`)
The paper quotes it from [3] and [5, p. 187]. `X = C(UnitAddCircle, ℂ)`, `X*` its dual.

## `Model/KreinSmulian.lean`: `mem_of_forall_seq_closed`
**Proved.** Tau Ceti has the theorem of Krein–Smulian for subspaces of `WeakDual 𝕜 E` (`Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one`) and the double annihilator (`Submodule.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure`). The unit ball of the dual of a separable space is metrizable and compact for the weak-star topology, so sequentially closed implies closed there.

## `Model/Kolmogorov.lean`
`szegoCircle w` is `k_w` on the circle; `k_z = Σ_{n≥0} conj(z)^n e_n` uniformly, `e_n = fourier n`.
**`differentiableOn_cauchyTransform`.** `Cν(z) = conj ν(k_z) = Σ_n conj(ν(e_n)) z^n`, `|ν(e_n)| ≤ ‖ν‖`: a power series with radius `≥ 1`.
**`circleAverage_norm_cauchyTransform_rpow_le`.** Fix `r < 1`, `z = Rz'`, `R ∈ (r,1)`, `|z'| < 1`.
(a) *Reduction to densities.* `u(τ) = conj ν(P_{Rτ})`, where `P_w(t) = poissonKernel 0 w (e(t)) = k_w + conj k_w - 1` (`ofReal_poissonKernel_eq`), is continuous on the circle and `∫|u|dm ≤ ‖ν‖`: with `χ` measurable, `|χ| = 1`, `|u| = χu`, `∫|u| = conj ν(∫conj(χ(τ)) P_{Rτ}dm(τ))` (Bochner integral in `X`), and the function `t ↦ ∫conj χ(τ)P_{Rτ}(t)dm(τ)` has modulus `≤ ∫P_{Rτ}(t)dm(τ) = 1`. And `Cν(Rz') = ∫u(τ)/(1 - z' conj τ)dm(τ)` for `|z'| < 1`: both sides are power series with coefficients `R^n conj ν(e_n)`.
(b) *Positive densities.* If `u ≥ 0`, `u ≢ 0`, `g(z) = ∫u/(1-z conj τ)dm` has `Re g > 0` in `D` (`Re(1/(1-ω)) > 1/2` for `|ω| < 1`). `g^q` is holomorphic (principal branch), `|arg g^q| ≤ qπ/2`, so `|g|^q ≤ Re(g^q)/cos(qπ/2)` and the mean of `|g|^q` on every circle is `≤ Re(g(0)^q)/cos(qπ/2) = (∫u)^q/cos(qπ/2)`.
(c) `u = u₁-u₂+i(u₃-u₄)` with `u_i ≥ 0` continuous and `∫u_i ≤ ∫|u|`; `|Σg_i|^q ≤ Σ|g_i|^q` for `q ≤ 1`. So `C_q = 4/cos(qπ/2)`. No limit in `R` is needed: for fixed `r` take one `R ∈ (r,1)`; the mean of `|Cν|^q` on `|z| = r` is the mean of `|g|^q` on `|z'| = r/R`.

## `Model/Aleksandrov.lean`
**Helpers.** (H1) `Real.circleAverage f 0 r = ∫ t, f (r e(t)) ∂haarAddCircle`; used in the whole file.
(H2) *Poisson bound*: `q > 0`, `G` holomorphic in `D`, `|z| < ρ < 1`: `|G(z)|^q ≤ ∫P_{z/ρ}(t)|G(ρe(t))|^q dm(t)`. From `SubharmonicOn.le_of_le_frontier`, `norm_rpow_le_setAverage_ball`, `harmonicOnNhd_planarPoissonIntegral`, `tendsto_planarPoissonIntegral`. So if the means of `|G|^q` are `≤ C`, `|G(z)|^q ≤ C(1+|z|)/(1-|z|)` (`ρ → 1`).
(H3) if `g ∈ X` has zero negative Fourier coefficients, there are `x : HardySpace` with `x = g` a.e. and `F` with `IsContinuousExtension x F`: `F` is the Poisson integral of `g` (`HardySpace.diskFunction_eq_integral_poissonKernel`; boundary values with `tendsto_planarPoissonIntegral` for the real and imaginary parts; continuity on the closed ball also needs the continuity of `g` on the circle).
**Splitting (helper).** `0 < q < s < 1`, `0 < η < 1`, `F = ΘG`, and `B_s` a bound for the means of `|G|^s`. Let `E_ρ = {t : |Θ(ρe(t))| ≤ η}`, `m(E_ρ) → 0` as `ρ → 1⁻`. On the complement `|G| ≤ |F|/η`; on `E_ρ`, by Hölder, `∫_{E_ρ}|G_ρ|^q ≤ B_s^{q/s}m(E_ρ)^{1-q/s}`.
**`circleAverage_rpow_le_of_eq_mul`.** The means of `|G|^q` are nondecreasing in the radius (toolkit, Hardy), so for `r < ρ`: `mean_r|G|^q ≤ mean_ρ|G|^q ≤ η^{-q}C + o(1)`. Let `ρ → 1`, `η → 1`.
**`exists_hardySpace_of_eq_mul`.** Let `z ∈ D`, `|z| < ρ < 1`. `|G|^{1/2}` is below its Poisson integral on `|ζ| = ρ`: `|G(z)|^{1/2} ≤ ∫P_{z/ρ}(t)|G(ρe(t))|^{1/2}dm(t)` (H2).
Split with `q = 1/2`, `s = 3/4`; `P_{z/ρ}` is bounded for `ρ` near `1`; so `|G(z)|^{1/2} ≤ η^{-1/2}∫P_{z/ρ}|φ_ρ|^{1/2}dm + o(1) ≤ η^{-1/2}(∫P_{z/ρ}|φ_ρ|²dm)^{1/4} + o(1)` (Jensen). As `φ_ρ → φ` in `L²(m)` and `P_{z/ρ} → P_z` uniformly, letting `ρ → 1`, `η → 1`: `|G(z)|² ≤ ∫P_z|φ|²dm = φ.poissonMajorant z`, harmonic. Use `exists_eqOn_diskFunction_of_harmonic_majorant`.
**`dense_continuous_modelSpace`.** Let `φ ∈ K_Θ` be orthogonal to the functions of `K_Θ` with continuous extension; we show `φ = 0`. For `ψ ∈ L²(m)` let `ν_ψ ∈ X*`, `ν_ψ(g) = ∫conj(ψ) g dm`. Let
`V = {ν ∈ X* : ∃ G ∈ ⋂_{q<1}H^q, Cν = ΘG in D}`, a subspace (`InHardyBelowOne` is stable under sums because `(a+b)^q ≤ a^q+b^q`).
1. *`V` satisfies the hypothesis of Krein–Smulian.* Let `ν_n ∈ V`, `‖ν_n‖ ≤ 1`, `ν_n → ν` pointwise, `Cν_n = ΘG_n`. Then `Cν_n(z) → Cν(z)` for all `z ∈ D`. By Kolmogorov and `circleAverage_rpow_le_of_eq_mul`, the means of `|G_n|^q` are `≤ C_q`, for all `n` and `q < 1`. So the `G_n` are uniformly bounded on compact sets (H2). `TauCeti.montel` gives a subsequence that converges to a holomorphic `G`, locally uniformly. Then `ΘG = lim Cν_n = Cν` at every point, and the means of `|G|^q` are limits of those of `|G_n|^q`, so they are `≤ C_q`. The zeros of `Θ` play no role.
2. *The common zeros of `V`.* Let `g ∈ X`, `v(g) = 0` for all `v ∈ V`. `ν_{e_{-n}} ∈ V`, `n ≥ 1`, because `Cν_{e_{-n}} = 0`; so the negative coefficients of `g` vanish, `g ∈ H²`, with continuous extension to the closed disc (H3). `ν_{Θh} ∈ V` for `h ∈ H²` (`Cν_{Θh} = Θh`; `H² ⊂ H^q`); so `⟪Θh, g⟫ = 0` and `g ∈ K_Θ`. By the choice of `φ`, `ν_φ(g) = ⟪φ,g⟫ = 0`.
3. By Krein–Smulian `ν_φ ∈ V`: `φ = Cν_φ = ΘG`, `G ∈ ⋂H^q`. By Smirnov `G ∈ H²`, so `φ ∈ ΘH² ∩ K_Θ = {0}`.
Identity used: for `ψ ∈ H²`, `Cν_ψ(z) = conj∫conj(ψ)k_z = ⟪k_z,ψ⟫ = ψ(z)`.

## Implementation notes
* H2 and H3 use one helper: the solution of the Dirichlet problem on a disc
  (`TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`) with its Poisson
  representation (`InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul`).
  H2 compares with `SubharmonicOn.le_of_le_sphere`.
* The two Hölder estimates (on `E_ρ` in the splitting, Jensen in Smirnov) are one weighted
  inequality, `∫ w f^q ≤ (∫ w f^s)^{q/s} (∫ w)^{1-q/s}`.
* SIMPLIFICATION (Smirnov): the uniform convergence `P_{z/ρ} → P_z` is not used. One has
  `‖φ_ρ‖² ≤ (1+x)‖φ‖² + (1+x⁻¹)‖φ_ρ - φ‖²`, dominated convergence applies to
  `∫ P_{z/ρ}‖φ‖²`, and `η = 1 - x`.
* In Kolmogorov step (a), `u(τ) = conj ν(P_{Rτ})` is `exists_continuous_density`; its Fourier
  coefficients are `R^n conj ν(e_n)`, which gives the identity with `Cν(R z')`.

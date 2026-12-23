# Review rv3: density theorem (M07) and Theorem 3.1 (M08)

Reviewed: `Model/{KreinSmulian,Kolmogorov,Aleksandrov}.lean`, `M07_Aleksandrov.md`; `Model/{Main,FiniteBlaschke}.lean`, `M08_Main.md`; `Defs.lean`; the interfaces with M05 and M06. Paper: PDF pp. 361–364, the pages with formulas read as images.
Scratch files: `scratch/rv3_ks.lean` (compiled), `scratch/rv3_check.py` (numerical check).

| Module | Verdict |
|---|---|
| `Model/KreinSmulian` | statement correct; proof correct, but **the theorem is already in Tau Ceti** (finding 1) |
| `Model/Kolmogorov` | accept (minor remarks) |
| `Model/Aleksandrov` | statements correct; proof correct, two steps too short for a literal implementer (findings 3, 4) |
| `Model/Main` | statements true and a fair form of Theorem 3.1; **the docstrings must say what is not claimed** (finding 2) |
| `Model/FiniteBlaschke` | accept (minor remarks) |

No blockers. No statement needs a change of its Lean type. Two majors: 1 (work already done in the library) and 2 (docstrings).

## Majors

**1. `mem_of_forall_seq_closed` (major, duplicate of the library).** Tau Ceti has, in the pinned version,
- `TauCeti/Analysis/Normed/Module/Dual/KreinSmulian.lean`: `Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one` (Krein–Šmulian for subspaces of `WeakDual 𝕜 E`);
- `TauCeti/Analysis/LocallyConvex/WeakDual/Annihilator.lean`: `Submodule.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure` (double annihilator = weak-star closure).

With Mathlib's `WeakDual.metrizable_of_isCompact` and `WeakDual.isCompact_closedBall` (sequentially closed implies closed in the unit ball), the statement follows in about 30 lines. `scratch/rv3_ks.lean` contains this derivation and compiles; there the two Tau Ceti theorems are copied as statements with `sorry`, because their `.olean` files are not in the shared store. I did not build them (it writes outside the project folder).
*Fix*: `scripts/build_tauceti_module TauCeti.Analysis.Normed.Module.Dual.KreinSmulian TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator`; add the two imports to `KreinSmulian.lean`; replace the two `sorry` theorems of the scratch file by the library ones; replace the section of M07 by this argument. The induction and the passage through `c₀` are then not needed.

**2. `theorem3_1_of_degree`, `theorem3_1` (major, docstrings only).** See "Interpretation of `K_Θ ⊂ L²(μ)`" below. The docstring of `theorem3_1` says "The statement of the paper", and neither docstring (nor M08) says that boundary values `μ`-a.e. of a general `f ∈ K_Θ` are not obtained. A reader can take "`J`, the embedding" for the stronger statement.
*Fix*: add to the docstring of `theorem3_1_of_degree`:
> The paper writes `K_Θ ⊂ L²(μ)` and uses that every `f ∈ K_Θ` has boundary values `μ`-almost everywhere (Poltoratski's theorem, reference [10] of the paper). We do not prove or claim this for a general `f`: `J f` is defined by continuity from the functions that are continuous on the closed disc, and it is identified with the radial limits of `f` only for those functions, for the reproducing kernels and for the function `f` of the fourth part.

In the docstring of `theorem3_1` replace "The statement of the paper" by "Theorem 3.1 of the paper, with `K_Θ ⊂ L²(μ)` understood as the bounded operator `J`". Put the same sentence in M08, in the README of the repository and in NOTEBOOK.md.

## Minors

**3. `dense_continuous_modelSpace`, step 1 (minor, proof too short; simplification).**
- "Uniformly bounded on compact sets (sub-mean value property)": the hypothesis bounds the means on circles centred at `0`, and the point is not the centre. Say which argument: `|G(z)|^q ≤ sup P_{z/ρ} · mean_ρ|G|^q`, with the Poisson helper of `exists_hardySpace_of_eq_mul` stated for every exponent `q > 0`; or the area version `AnalyticOnNhd.norm_rpow_le_setAverage_ball` and polar coordinates. The first costs nothing, because the helper is needed anyway.
- The extension of `Cν/Θ` across all the zeros of `Θ` and Fatou on circles with exceptional points are avoidable. `TauCeti.montel` (`Analysis/Complex/HolomorphicFunctions/Montel/Basic`, already built) gives a subsequence `G_{n_k} → G` locally uniformly, `G` holomorphic. Then `ΘG = lim Cν_{n_k} = Cν` at every point, and the means of `|G|^q` are limits of those of `|G_{n_k}|^q` by uniform convergence on the circle, so they are `≤ C_q`. The zeros of `Θ` play no role.

**4. `dense_continuous_modelSpace`, step 2 (minor, missing detail).** "`g ∈ H²`, with continuous extension to the closed disc (its Poisson integral)" needs a helper: if `g ∈ C(UnitAddCircle, ℂ)` has zero negative coefficients, there are `x : HardySpace` with `x = g` a.e. and `F` with `IsContinuousExtension x F`. I found no ready statement. Pieces: `HardySpace.diskFunction_eq_integral_poissonKernel` in the disc and `TauCeti.tendsto_planarPoissonIntegral` at the boundary. The latter is for real data (take real and imaginary parts), radius `1`, and approach through the open ball only; continuity on `closedBall` also needs the continuity of `g` along the circle. State it as a separate lemma.

**5. `exists_hardySpace_of_eq_mul` (minor).** The Poisson bound for `|G|^{1/2}` has no ready statement in the library (searched). Two routes: the one of the blueprint (automorphism and change of variables), or `SubharmonicOn.le_of_le_frontier` with `norm_rpow_le_setAverage_ball` (gives `SubharmonicOn`), `harmonicOnNhd_planarPoissonIntegral` and `tendsto_planarPoissonIntegral`. The second uses only existing lemmas and avoids the change of variables. State it for all `q > 0` (see 3). Also: a helper is needed to pass from `Real.circleAverage … 0 r` to `∫ … ∂haarAddCircle`; it is used in the whole of M07 and is not mentioned.

**6. `circleAverage_norm_cauchyTransform_rpow_le` (minor, simplification).** The limit `R → 1` in (c) is not needed. For fixed `r` take any `R ∈ (r,1)`: the mean of `|Cν|^q` on `|z| = r` is the mean of `|g|^q` on `|z'| = r/R`, already `≤ C_q‖ν‖^q`.

**7. M08, "The measure" (minor, simplification).** The conclusion only asks for some `μ`, so one can take `μ = σ`, without the density `ϱ`, and the same `Jf = (c/(1+conj a ζ))·J_a(Uf)`, now a bounded multiplier on the same `L²(σ)`. Parts 1, 2, 4 and 5 do not change; in part 3 the constant is multiplied by `c/2`, because `|c/(1+conj a ζ)| ≥ c/2`. This avoids the passage between `Lp` of `σ` and of `σ.withDensity ϱ`, for which only an `L¹` version exists in Mathlib. If the measure of the paper is kept for fidelity, state as a helper the isometry `Lp ℂ 2 σ → Lp ℂ 2 (σ.withDensity ϱ)`. Either way write in NOTEBOOK.md which measure is used.

**8. M08, part 3 (minor, garbled).** "`Uk_w^Θ = conj(c_{a,w})^{…}`" is unfinished. Correct text: `Uk_w^Θ = ((1 - a conj(Θ(w)))/c)·k_w^{Θ_a}`.

**9. M08, part 4 (minor).** `f₀ = 1-θ` must be built as an element of `HardySpace`: `1 = reproducingKernel 0`, `θ = innerMul hθ 1`. And `⟪zθh, θ⟫ = ⟪zh, 1⟫` uses `zh ∈ H²` (`exists_mul_bounded`) and `innerMul` of `Θ_a` at `h` `=` `innerMul` of `θ` at `zh`.

**10. `finiteBlaschke_dirac` (minor, docstring).** `δ₀` does not appear in the statement. Add "`‖f‖_{L²(δ₀)} = |f(0)|`". In the proof, `|Θ(0)| = ∏|a_i| < 1` directly from the definition; "`Θ` is not constant" is not needed.

**11. M07, Krein–Smulian text (minor, only if the hand proof is kept).** The first sentence of Step 1 is broken ("no `v ∈ V` has `‖v-L‖ ≤ n+1`… precisely:"). The sets `F_n` can be empty, and then the enumeration is not an infinite sequence: put `0` in every `F_n`.

## Checks

**Krein–Smulian, hand proof.** Complete and correct apart from 11. `P_1` is `dist(L,V) > 1`, obtained by scaling (`V` is norm closed). In the induction the limit `v` satisfies `|(v-L)(x)| ≤ 1` on a dense subset of `{‖x‖ ≤ 1/n}`, so `‖v-L‖ ≤ n`, and the conditions on `F_1,…,F_{n-1}` pass to the limit: contradiction with `P_n`. The `v_j` are bounded by `n+1+‖L‖`, so sequential Banach–Alaoglu applies. In `c₀`: for `v ∈ V` choose `n ≥ ‖v-L‖`; `P_{n+1}` gives `sup_k|(v-L)(x_k)| > 1`; so `dist(SL,SV) ≥ 1`; `Σ|λ_k| < ∞` and completeness of `X` give `x`.

**Kolmogorov.** Conjugations correct: `Cν(z) = Σ conj(ν(e_n))z^n`; `u` has coefficients `R^n conj ν(e_n)`, `n ≥ 0`; `∫|u| ≤ ‖ν‖`. `cos(qπ/2) > 0` for `q < 1`. `C_q = 4/cos(qπ/2)`. `ν = 0`: `0 ≤ 0`, because `0^q = 0`. The value `0` of `cauchyTransform` off the disc is never used.

**Splitting, exponents, limits.** Correct. For `q ∈ (0,1)` take `s = (1+q)/2`; `ρ → 1` with `η` fixed, then `η → 1`. `m(E_ρ) → 0` by a.e. convergence on a probability space, for each `η < 1`. `C ≥ 0` is automatic. `InHardyBelowOne` needs all `q < 1`: the lemma for `q` uses an exponent `s > q`.

**Smirnov.** Correct. `q = 1/2`, `s = 3/4`; Jensen `∫P|φ|^{1/2} ≤ (∫P|φ|²)^{1/4}`; the majorant is `φ.poissonMajorant`, as `exists_eqOn_diskFunction_of_harmonic_majorant` needs.

**Aleksandrov.** Correct. `V` is a complex subspace (`Cν` is conjugate linear in `ν`). `ν_{e_{-n}} ∈ V` for `n ≥ 1` with `G = 0`; `ν_{Θh} ∈ V` with `G = h`. For constant `Θ`, `K_Θ = 0` and the statement is trivial.

**Theorem 3.1.** All the formulas of M08 were recomputed and are correct, among them `ϱ = |1+conj a ζ|²/c²` and the two decompositions `G₁+G₂θ`. The general helper (`f = G₁+G₂Θ` gives `Jf = G₁+G₂ϑ`) covers parts 1 and 2 at once: implement that one.

**Interfaces with M05, M06.** Sufficient: `exists_crofoot`, `modelKernel_frostmanShift`, `isFiniteBlaschke_frostmanShift_iff`, `IsInner.exists_eq_mul`, `exists_isClarkMeasure`, `exists_embedding_mul`, `ae_tendsto_radial`, `exists_le_integral_modelKernel`, `IsModelKernel.norm_sq` and `exists_isModelKernel` are all that M08 uses, with the hypotheses that it has.

**Numerical check** (`scratch/rv3_check.py`; `Θ(0) ≠ 0`, 200000 points `w`, many near the circle; the measure of M08). Smallest value found of `‖Jk_w‖/‖k_w‖`: degree 2, `2·10⁻⁵` (it tends to `0`); degree 3, `0.54`; degree 4, `0.66`.

## Interpretation of `K_Θ ⊂ L²(μ)`

Acceptable, and close to the best possible without Poltoratski's theorem.
- `J` is not an arbitrary operator: the first part fixes it on a dense subspace (`dense_continuous_modelSpace`), so it is unique; the second part is consistent with this and needed, since kernels are in general not continuous on the closed disc.
- (3.1) is about the true boundary values, because for kernels `Jk` is the radial limit.
- The failure is stated in two forms: a nonzero `f` with `Jf = 0` and radial limit `0` `μ`-a.e., so its `L²(μ)` norm is `0` in the literal sense of the paper; and no constant even for continuous functions, where there is no question about boundary values. The second is stronger than the failure on `K_Θ`.
- Weaker than the paper: for a general `f ∈ K_Θ` nothing says that `Jf` is a radial limit. This is what must be written (finding 2).

## Finite Blaschke products

- *`δ₀`, degree `> 1`*: correct. The paper leaves out that `‖k_w‖` is bounded, needed for "immediately".
- *Degree at least 3*: correct, and **sharp** for measures on the circle. In degree 2 the thesis holds for every finite `μ` on `𝕋`: a nonzero `f ∈ K_Θ` has at most one zero, so if the support has two points `‖·‖_{L²(μ)}` is a norm on a space of finite dimension; if `μ = cδ_ζ`, take `w₀ ≠ ζ` on the circle with `Θ(w₀) = Θ(ζ)`: `k_w(ζ) → 0` as `w → w₀`, while `‖k_w‖` is bounded below, so (3.1) fails. So the hypothesis `∀ n ≤ 2` of `theorem3_1_of_degree` is minimal. In degree 2 the counterexample must have mass inside the disc, as `δ₀` has.
- *Degree one*: the claim is correct. `K_Θ` is spanned by one kernel (and it is trivial in degree 0). `reverse_of_degree_one`, for a seminorm, covers the norm of `L²(μ)` for every finite `μ` on the closed disc.

## Candidates for NOTEBOOK.md

1. Abstract, "the analogue never holds in any model space": false if `dim K_Θ ≤ 1`. Fix: "of dimension at least two".
2. P. 364, final note: degree at least 3 is optimal for measures on `𝕋` (above).
3. P. 364, `c_{a,λ}`: a conjugate is missing. Correct: `√(1-|a|²)/(1 - a conj(Θ(λ)))`. Harmless, since only the modulus matters.
4. P. 361, Remark: "In Sect. 2 we will show how it can be adapted to any model space" should be Sect. 3.
5. P. 362, finite Blaschke products: the bound of `‖k_λ‖₂` is not mentioned; "two linearly independent functions of `K_Θ` vanishing at 0" can be misread: for degree 2 there is only one, up to constants.
6. P. 363–364, `dμ = (1-|a|²)/|1-conj a Θ|² dμ_a`: "well defined since `|a| < 1`" also needs the values of `Θ` `μ_a`-a.e.; there `Θ = (ζ+a)/(1+conj a ζ)`, so the density is an explicit continuous function. The density is not necessary (finding 7).
7. P. 363, the step from continuous functions to all of `K_Θ` uses that the embedding is bounded.
8. Theorem 3.1: a unimodular constant must count as a finite Blaschke product of degree 0; otherwise the statement is false (`K_Θ = 0`).

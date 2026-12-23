# Blueprint: reverse Carleson measures in Hardy spaces (MR3240999)

A. Hartmann, X. Massaneda, A. Nicolau, J. Ortega-Cerdà, *Reverse Carleson measures in Hardy spaces*, Collect. Math. 65 (2014), 357–365. The PDF in `literature/` is authoritative.

| Document | Lean files (`ReverseCarleson/`) | Paper | Depends on |
|---|---|---|---|
| `M01_Norm.md` | `Hardy/Circle`, `Hardy/Norm` | norm of `H^p` and of `k_λ` (Section 2) | `Defs` |
| `M02_Window.md` | `Hardy/Window` | (3) ⟹ (4); remark on (1.2) | `Defs` |
| `M03_Balayage.md` | `Hardy/Balayage`, `Hardy/Main` | (2) ⟹ (3), (2.1), Theorem 2.1 | M01, M02 |
| `M04_PaleyWiener.md` | `PaleyWiener/{Kadets,Main}` | Remark at the end of Section 2 | `Defs`, toolkit |
| `M05_ModelSpaces.md` | `Model/{Inner,Dimension,Crofoot}` | Section 3, kernels, Frostman shift, Crofoot transform | `Defs` |
| `M06_Clark.md` | `Model/{Clark,Radial,Origin}` | Theorem 3.1 when `Θ(0) = 0` | M05 |
| `M07_Aleksandrov.md` | `Model/{KreinSmulian,Kolmogorov,Aleksandrov}` | density of the continuous functions in `K_Θ` | M05 |
| `M08_Main.md` | `Model/{Main,FiniteBlaschke}` | Theorem 3.1, finite Blaschke products | M05, M06, M07 |

## Notation
`e(t) = AddCircle.toCircle t = e^{2πit}`, `t ∈ UnitAddCircle`, `m` the normalized measure of the circle (`haarAddCircle`). `D` is `ball 0 1`. `H²` is `TauCeti.HardySpace`; for `f ∈ H²`, `f(z)` is `f.diskFunction z`.
The inner product is conjugate linear in the **first** variable. `F_r(z) = F(rz)`.

**Tools of Tau Ceti for `H²`** (`TauCeti.Analysis.Fourier.Hardy.*`; write `x : HardySpace`):
`x.differentiableOn_diskFunction`; `x.tendsto_eLpNorm_diskFunction_sub` (`x_r → x` in `L²(m)` as `r → 1⁻`); `x.tendsto_circleAverage_norm_sq_diskFunction` (means of `|x|²` on `|z| = r` tend to `‖x‖²`);
`HardySpace.eqOn_diskFunction_zero_iff` (two elements with the same function in `D` are equal); `HardySpace.exists_eqOn_diskFunction_of_harmonic_majorant` (`F` holomorphic with `|F|² ≤ u`, `u` harmonic, is the function of some `x ∈ H²` with `‖x‖² ≤ u(0)`);
`x.poissonMajorant`, `x.norm_sq_diskFunction_le_poissonMajorant`, `x.poissonMajorant_zero`, `x.harmonicOnNhd_poissonMajorant`; `reproducingKernel w` (`w` in the subtype `ball (0:ℂ) 1`), `inner_reproducingKernel`, `diskFunction_reproducingKernel`; `HardySpace.ae_ne_zero` (boundary uniqueness).
**Herglotz**: `μ.herglotzTransform`, `exists_isFiniteMeasure_eq_herglotzTransform_add`, `tendsto_finiteMeasure_of_re_herglotzTransform_tendsto`, `Measure.ext_of_re_herglotzTransform_eq`.

**Pairing of `H²` by circle means** (used many times; prove it once in `Model/Inner`): for `f, g ∈ H²`, `∫ conj (g(r e(t))) f(r e(t)) dm(t) → ⟪g, f⟫` as `r → 1⁻`, because `f_r → f`, `g_r → g` in `L²(m)`.

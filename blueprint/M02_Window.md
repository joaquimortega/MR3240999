# M02. From windows to the circle (`Hardy/Window.lean`)
Depends on `Defs`, Mathlib (`Besicovitch.ae_tendsto_rnDeriv`).

**`le_measure_closedArc`** (paper, first display of (3) ⟹ (4)). Let `ℓ = b-a`, `N ≥ 1`, `h = ℓ/N`, `I_k = circlePoint '' Ioo (a+kh) (a+(k+1)h)`, `0 ≤ k < N`. `IsArc I_k h`. The windows `window I_k h` are pairwise disjoint (`circlePoint` is injective on `[a, a+2π)`) and measurable, and are contained in `window (circlePoint '' Icc a b) h`. So
`μ(window Ī h) ≥ Σ_k μ(window I_k h) ≥ N C h = Cℓ`.
The sets `window Ī (ℓ/N)` decrease to `⋂_N = {|z| = 1, z ∈ Ī} = Ī` (compact arc). `μ` is finite, so `μ(Ī) = lim μ(window Ī (ℓ/N)) ≥ Cℓ` (`tendsto_measure_iInter_atTop`).
*Difference with the paper*: the paper uses outer regularity and "for every open `O ⊇ I` there is `h` with `S_{I,h} ⊂ O`", which is false if `I` is not closed (`O` can become thin at an end point that is not in `I`). For closed arcs it is right. Continuity from above does the same in one step.
Measurability: `window I h` is the preimage of `I` under `z ↦ z/|z|` (measurable) intersected with an annulus. The arcs of `IsArc` are measurable: `Ioo`-image plus at most two points.

**`le_rnDeriv_of_le_window`.** By `Besicovitch.ae_tendsto_rnDeriv` (both measures are finite on `ℂ`), for `arcLength`-almost every `x`, `ν(closedBall x r)/arcLength(closedBall x r) → (dν/d arcLength)(x)` as `r → 0⁺`, `ν = μ.restrict (sphere 0 1)`. Almost every `x` is `e^{iθ}`, and for `0 < r < 1`, `closedBall x r ∩ sphere = circlePoint '' Icc (θ-δ) (θ+δ)` with `δ = 2 arcsin(r/2) < π`, so `arcLength(closedBall x r) = 2δ > 0` and `ν(closedBall x r) ≥ C·2δ` by the previous lemma. So all the quotients are at least `C`, and so is the limit.
Useful helper: `arcLength (circlePoint '' Icc a b) = ofReal (b-a)` for `a ≤ b ≤ a+2π`.

**`restrict_sphere_le_of_carleson`** (remark of the introduction). For a closed arc `Ī` of length `ℓ`, `ε>0`: `Ī ⊂ circlePoint '' Ioo (a-ε) (b+ε)` and so `μ(Ī) ≤ μ(window of that arc) ≤ C(ℓ+2ε)`; hence `μ(Ī) ≤ Cℓ` (for `ℓ` near `2π` split the arc in two). Points have measure zero. Then `ν ≤ C·arcLength`:
transport to `ℝ`: the measure `ν' (A) = ν(circlePoint '' (A ∩ Ioc 0 2π))` satisfies `ν'(Icc a b) ≤ C(b-a)` for all `a ≤ b`; an open set is a countable disjoint union of intervals, and both measures are outer regular. Alternative: Lebesgue decomposition: the quotients of balls are `≤ C` everywhere, so `ν` has no singular part (Besicovitch differentiation of `arcLength` with respect to `ν`: `arcLength(B)/ν(B) ≥ 1/C` `ν`-a.e., so `ν ≪ arcLength`) and the density is `≤ C`.

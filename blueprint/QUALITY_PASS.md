# Quality pass (Tau Ceti filters)

Pass of 23 and 24 December 2026 on the finished modules (tags `quality-base`, `quality-base2` and `proved`), with the guide `GUIDE_quality.md`: five agents on disjoint groups of modules, and the checks below on the merged tree.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `ReverseCarleson/`.
* The 29 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in ReverseCarleson` (14 linters): 0 errors in 345 declarations, plus 206 automatically generated ones.
* No line is longer than 100 characters. `scripts/long_proofs.py 60` lists eleven declarations, of 61 to 79 lines; the longest are `div_four_le_integral_of_le`, `integral_mul_rpow_le_of_eq_mul`, `intervalIntegral_kernel_le` and `exists_samplingEquiv`.
* `scripts/check_binders.py ReverseCarleson`: no binder to review. `NatBinders` on the 29 theorems: all the variables in `ℕ` or `ℤ` are indices and degrees.
* `scripts/check_statements.py scaffold-reviewed .`: the statements of the main theorems of the reviewed scaffold did not change. Two auxiliary statements write their hypothesis on the measure (`le_lintegral_balayage`, with the weaker `[SFinite μ]`, and `exists_le_window`), which was a variable of the section; three definitions are now `@[expose]`.
* `lake comparator` accepts the 29 theorems in one run (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by lemmas of Tau Ceti: `1 - conj a z ≠ 0`, the identity of the pseudohyperbolic distance for the Blaschke factors, the norm of the reproducing kernel, the solution of the Dirichlet problem in the disc, the integral of uniformly convergent functions for weakly convergent measures, the multiplication by a bounded continuous function in `L²`. By lemmas of Mathlib: the arcs of the circle (`circleMap`), the comparison of a subharmonic function with a harmonic one, elementary inequalities.
  `exact?` was tried on part of the general statements only, with five timeouts, and not at all in `Model/Clark` (search by name only). So other duplicates cannot be excluded. `InDiscAlgebra G` has the content of `DiffContOnCl ℂ G (ball 0 1)`; it was kept as a structure of two facts that the proofs use separately.
- **Q2, project duplicates.** One version each of: the facts on arcs and windows (new module `Hardy/Circle`), the regularity of the reproducing kernels, a weighted Hölder inequality, the Herglotz measure of `(1+g)/(1-g)`, the function `1 - θ` of `H²`, the convergence of the dilations in `H²`, the bounds of the Blaschke factors. Private lemmas of `Model/Dimension` and `Model/Origin` on products of inner functions look alike and were not compared.
- **Q3, hypotheses and imports.** `le_lintegral_balayage` needs only an s-finite measure (`SFinite`), and `le_lintegral_of_le_rnDeriv` no finiteness. Imports were removed after reading; they were not checked one by one.
- **Q4, proofs.** All the proofs of more than 80 lines were divided into steps with a mathematical meaning (the longest had 184 lines).
- **Q5, names and docstrings.** The module docstrings say what is proved, how, and where it is in the paper. The references that the agents wrote were compared with the paper: three docstrings that named another article, and two with a wrong title, were corrected.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.

# Reading Guide (`MPSHorseshoe`)

This guide maps the Lean 4 (`v4.35.0`) formalization of *The Miranda--Paolini--Stepanov (2006) Horseshoe Conjecture Is True* (`v1.10`, 37 pp.) to the sections and appendices of the paper.

## 1. Entry Points

- **`MPSHorseshoe/Paper/Statements.lean`** — All 29 numbered theorems, propositions, lemmas, and corollaries of the paper (`Sections 1--8` and `Appendix B`), with exact statement signatures and private imports of the proof modules.
- **`RegistryChallenge.lean` & `RegistrySolution.lean`** — Standalone 265-line Mathlib-only Palomar challenge and zero-hole solution comparing five 100%-unconditional core theorems (`thm_4_3_Fmaster_admissible`, `thm_5_2_R_elim`, `thm_5_3_lambda_star_props`, `thm_5_4_single_attach`, `thm_8_1_steiner_surplus`).
- **`CLAIM_MAP.tsv` & `AUDIT.md`** — Row-by-row map from TeX labels and line ranges to Lean declarations, together with the verified `#print axioms` audit table.

## 2. Pure Term-Mode Definition Layer (`MPSHorseshoe/Defs/`)

1. **`Defs/HorseshoeGeom.lean`** — Planar geometry in `ℂ`, 1D Hausdorff measure `H1`, covering competitors `IsCompetitor`, MDMs `IsMDM`, the optimal horseshoe `horseshoeSet` / `horseshoeLen`, universal exterior cover `Ω̃_1 = [1, ∞) × ℝ` with its exact intrinsic path metric `dExt`, global unit-norm involute calibrations `phiPlus1` / `phiMinus1` / `psiPlus1` / `psiMinus1`, covering disks `InDiskExt`, supporting half-planes `InHalfPlaneExt`, the radius-dependent end cost `Lend` (`L_end(u, v; R)`) and trapezoid `TrapezoidB`, and the radius-independent functionals (`Mfunc`, `LambdaTilde`, the radius-independent lower bound `LambdaStar` on the adjusted end cost `L_end(u, v; R) - u + G_1(R)/2`, `TrapezoidB0`, `xiElim`, `deltaStar`, `etaEnd`, `LambdaLoose`, `phiHalf`, `etaMid`, `Mdual`, `Ddual`, `pairing1Len`, `pairing2Len`, `pairing3Len`).
2. **`Defs/SteinerEngine.lean`** — Melzak--Ptolemy cherry barrier `melzakB`, admissibility conditions `(A1)--(A4)` (`AdmissibleW`), breakpoints `psi0` / `bSuper` / `uCap`, least concave majorant `Fmaster`, capped potentials `phi064` / `Phi064` / `c064` / `muBar`, the radius-dependent end-component deficit `deficitE` (`E(u, v; R)`), ordered circle terminal sets `CircleTerminals`, and planar embedded straight-line trees on `S¹` (`CircleSteinerTree`, whose `IsFull` and `IsPlanar` hypotheses cover both full length-minimizing Euclidean Steiner trees and stationary `120°` trivalent configurations without minimizing length).
3. **`Defs/PlanarForest.lean`** — Covered arcs `coveredArc`, combinatorial planar arc forests `PlanarArcForest`, finite exterior/interior forest approximations `FiniteForestApprox`, and quantitative uniform margins (`etaTwoComp`, `epsZero`, `etaChord`).
4. **`Defs/ExternalInputs.lean`** — Three minimal explicit `Prop` hypothesis records (`PlanarContinuumH1`, `PlanarJordanTopology`, `MDMExistenceAndSMT`) isolating classical 1D geometric measure theory, planar Jordan curve separation, and Blaschke/Gołąb/Gilbert--Pollak existence bridges (zero custom axioms; excluded from `RegistryChallenge.lean`).

## 3. Proof Architecture (`MPSHorseshoe/Proofs/`)

### Analytical Exterior & End/Middle Separation Track (`Proofs/*.lean`)

- **`CalibrationsBase.lean` & `Calibrations.lean`** — Exact intrinsic metric geometry of `dExt` on `Ω̃_1`, triangle inequality, involute gradient bounds, unique radial-gradient contact points `qStarMinus` / `qStarPlus`, exact disk-distance formula, and supporting half-plane bound (**Lemma 2.2**).
- **`TaylorBounds.lean`** — Kernel-checked polynomial Taylor enclosures for `sin`, `cos`, `tan`, `arcsin`, `arccos`, `arctan`, `sec`, and `√3` / `√5` / `π`.
- **`EndDualBase.lean` & `EndDualBounds.lean`** — Four-regime Cauchy--Schwarz dual lower bound for `M(α, β)` and dominance `c_{0.64} ≤ Λ̃` (**Lemma B.1**), exact `M(π/2, v) = 1 + Λ̃(v)` (**Lemma B.2**), zero-wrapping bound outside `ℬ(R)` (**Theorem B.3**), half-plane limit `R → 1⁺` (**Corollary B.4**), and closed-form dual lower bound `𝒟(v, ψ)` (**Lemma B.5**).
- **`EndRElim.lean`** — Multi-attachment end-component reduction (**Theorem 5.1**) and universal `R`-elimination `L_end(u, v; R) - u + G_1(R)/2 ≥ Λ_*(v)` (**Theorem 5.2**).
- **`LambdaStarProps.lean`** — Exactness of `Λ_*` on `[3π/8, π]`, uniform strictness `η_end(v) > 0` with strict monotonicity, and complete 6-row deficit certification `ℰ(u, v; R) < 0.03890` (**Theorem 5.3**).
- **`MiddleSingle.lean`** — Global uncapped separation `M(α, β) ≥ μ̄(α) + μ̄(β)` (**Corollary B.6**) and single-attachment middle separation `M(α, β) ≥ c_{0.64}(α) + c_{0.64}(β)` (**Theorem 5.4**).
- **`Pairing1AndLoose.lean`, `Pairing2Base.lean`, `Pairing2Sub4A.lean`, `MiddleMulti.lean`** — Crossing Pairing-3 elimination (**Lemma B.7**), global `Λ_loose` / `η_mid` bounds (**Lemma 5.6**), and complete 4-region Pairing-1 and Pairing-2 multi-attachment separation (`V`-tree Subcase 4A and `Y`-tree Subcase 4B, **Theorem 5.5**).

### Circle-Steiner Engine, Forest Combinatorics & Global Closure Track (`Proofs/Lane2/*.lean`)

- **`Lane2/TrigBounds.lean` & `Lane2/FmasterAdmissible.lean`** — Exact outward breakpoint enclosures (`ψ_0`, `b_super`, `u_C`, `ψ_a`, `ψ_b`, `m_ab`), three-piece characterization of `F_master` as the exact least concave majorant, and full `(A1)--(A4)` admissibility (**Theorem 4.3**).
- **`Lane2/SteinerSplit.lean`, `Lane2/PolygonalSeparation.lean`, `Lane2/SteinerCherry.lean`, `Lane2/MasterSteinerEngine.lean`** — Five-subcase non-full splitting (**Lemma 4.1**), Melzak--Ptolemy cherry contraction and full-component induction (**Theorem 4.2**).
- **`Lane2/SteinerSurplusBounds.lean` & `Lane2/SteinerSurplus.lean`** — Quantitative circle-Steiner surplus `H¹(T^*) - ∑ Φ_{0.64}(ψ_ℓ) > 0.0780 > 0.07780` (**Theorem 8.1**).
- **`Lane2/OuterDiskAndPockets.lean`** — 100%-unconditional outer-disk containment via Mathlib `hausdorffMeasure` (**Proposition 2.1**) and covered arcs / pocket exclusion (**Lemma 6.1**).
- **`Lane2/PlanarForestBijection.lean`** — Non-crossing annulus ordering (**Theorem 6.4**) and 100%-unconditional laminar-arc induction for the planar forest gap-assignment bijection and forest-to-single-tree lift (**Theorem 6.5**).
- **`Lane2/Closure.lean`** — Companion global classification results conditional on the three explicit project-specific `Prop` hypothesis records (`PlanarContinuumH1`, `PlanarJordanTopology`, `MDMExistenceAndSMT`) in `ExternalInputs.lean`: exterior rigidity (**Theorem 3.1**), two-component exclusion (**Lemma 6.2**), finite-forest reduction (**Theorem 6.3**), chord-only forest elimination (**Theorem 7.1**), `+0.00020` interior-penetration closure (**Theorem 8.2**), classification of all maximal distance minimizers for all `R > r > 0` (**Theorem 1.1**), and connected opaque-disk bound `ℋ¹(Γ) ≥ π + 2` (**Corollary 1.2**).

## 4. Verification Commands & Independent Check Summary

```sh
cd lean
bash scripts/check.sh
```

Pre-submission independent verification on a fresh Lean `v4.35.0` / Mathlib `v4.35.0` checkout confirmed:
- Cold build via `bash lean/scripts/check.sh` (`2,803` jobs, `0` errors, `0` warnings, exact `AUDIT.md` match across all `29` mapped declarations) plus `RegistrySolution` build and `leanchecker` check (`0` warnings, exit `0`).
- Independent `34`-declaration `#print axioms` probe covering all `29` `MPSHorseshoe` declarations and all `5` `MPSHorseshoeRegistry` declarations (`34/34` strictly `propext`, `Classical.choice`, `Quot.sound`).
- Whole-library kernel replay (`28` declaration-bearing modules replayed via `leanchecker`; `44,263`-record export accepted across all `6` toolchain export checkers — `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` with `44,260` declarations, bundled `nanoda` with `46,189` declarations, `con-leche --verified`, and `con-ron --verified` — plus standalone `nanoda 0.4.32` checking `46,189` declarations with `0` errors).
- Sandboxed `lake comparator` verification on both the `5`-target standalone `RegistryChallenge` / `RegistrySolution` pair (`lean/comparator.json`: standard, external `nanoda 0.4.32`, `--paranoid` across `6` kernels, and a mutated-definition negative control on `InOtildeOne` confirming rejection) and the full `29`-target companion library (`comparator/comparator.json`: standard, external `nanoda 0.4.32`, and `--paranoid` across `6` kernels), all passing with `0` errors.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

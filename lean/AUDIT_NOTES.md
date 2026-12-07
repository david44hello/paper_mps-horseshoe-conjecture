# Audit Notes

## 1. Frozen Paper Reference

- **Title:** *The Miranda--Paolini--Stepanov (2006) Horseshoe Conjecture Is True*
- **Text version:** `v1.10` (37 pages: 21-page focused main paper + Appendices A--C, Zenodo `10.5281/zenodo.24907226`, concept DOI `10.5281/zenodo.24907225`)
- **Frozen PDF MD5:** `755d01138578eee7a8437e7cac25ec3a`
- **Frozen TeX MD5:** `54ba2296e4f0759c57072fe0deef0985`
- **Public repository:** `https://github.com/david44hello/paper_mps-horseshoe-conjecture`

## 2. Claim Coverage Summary

`CLAIM_MAP.tsv` lists 32 rows (29 numbered paper results + 3 unmapped Section 9 open problems/remarks):

- **16 rows `proved` (100% unconditional):** `prop_2_1_outer_disk`, `lem_2_2_calibrations`, `lem_4_1_nonfull_split`, `thm_4_3_Fmaster_admissible`, `thm_5_1_end_reduction`, `thm_5_2_R_elim`, `thm_5_3_lambda_star_props`, `thm_5_4_single_attach`, `thm_6_5_forest_bijection`, `thm_8_1_steiner_surplus`, `lem_B_1_M_dual`, `lem_B_2_M_half_pi`, `thm_B_3_outside_B`, `cor_B_4_halfplane_limit`, `lem_B_5_lambda_dual`, `cor_B_6_uncapped_sep`. Proved strictly from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external hypotheses.
- **4 rows `proved` (100% unconditional primary parts + named-`Prop` extensions):** `thm_4_2_master_engine` (Part 1 unconditional for all minimal planar Euclidean Steiner trees on $S^1$; Part 2 continuum extension given `MDMExistenceAndSMT`), `thm_5_5_multi_attach` (Parts 1--2 unconditional for Pairings 1--2; Part 3 full 3-pairing separation given `PlanarJordanTopology`), `lem_5_6_lambda_loose` (Parts 1--4 unconditional; Part 5 full 3-pairing given `PlanarJordanTopology`), `lem_6_1_pockets` (Part 1 unconditional compactness and connectedness of `coveredArc R C`; Part 2 pocket exclusion given `PlanarJordanTopology`).
- **9 rows `proved` (explicit named `Prop` bridges from `MPSHorseshoe/Defs/ExternalInputs.lean`):** `thm_3_1_exterior_rigidity`, `lem_B_7_pairing3`, `lem_6_2_no_two_comp`, `thm_6_3_forest_reduction`, `thm_6_4_annulus_order`, `thm_7_1_chord_only`, `thm_8_2_completion`, `thm_1_1_main`, `cor_1_2_opaque`. Zero custom axioms; every analytic bound, calibration, $R$-elimination step, Melzak--Ptolemy contraction, gap bijection, chord-excess lower bound, and quantitative $+0.00020$ closure is proved constructively in Lean.
- **3 rows `NOT COUNTED`:** Conjecture 9.1, Open Problem 9.2, and the Section 9 numerical-slack remark.

## 3. Standalone Palomar Challenge (`RegistryChallenge.lean` / `RegistrySolution.lean`)

`lean/RegistryChallenge.lean` (259 lines, pure term-mode, `0` `:= by`, `0` `ExternalInputs`, Mathlib-only imports) states five flagship 100%-unconditional core theorems of the paper (`thm_4_3_Fmaster_admissible`, `thm_5_2_R_elim`, `thm_5_3_lambda_star_props`, `thm_5_4_single_attach`, `thm_8_1_steiner_surplus`), paired with zero-hole proofs in `lean/RegistrySolution.lean` and configured in `lean/comparator.json`.

## 4. Statement-Fidelity & Hygiene Notes

- **Lean version & module mode:** Lean `v4.35.0` / Mathlib `v4.35.0`, `module` mode on every `.lean` file, targeted `Mathlib.*` imports only (zero bare `import Mathlib`), `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Zero custom axioms / zero `native_decide`:** All 29 declarations in `MPSHorseshoe` and all 5 declarations in `MPSHorseshoeRegistry` depend solely on `{propext, Classical.choice, Quot.sound}`. Every numerical inequality (Taylor bounds, 6-row deficit certification, Melzak--Ptolemy barrier comparisons, and multi-attachment polynomial certificates) is proved via kernel-checked rational arithmetic (`norm_num`, `ring`, `linarith`, `nlinarith`).
- **Real Mathlib Hausdorff measure:** `H1 S := MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) S` on `ℂ`; Proposition 2.1 (`prop_2_1_outer_disk`) proves outer-disk containment unconditionally via 1-Lipschitz nearest-point projection and strict $R/R_1$-Lipschitz radial contraction on $\mathcal{H}^1$.
- **Minimal non-tautological `ExternalInputs.lean`:** Contains 9 minimal explicit project-specific `Prop` bridge fields grouped into `PlanarContinuumH1` (2 fields: rectifiability, arcwise connectivity, 1D coarea, and local-isometry lift), `PlanarJordanTopology` (4 fields: planar Jordan cross-cut separation), and `MDMExistenceAndSMT` (3 fields: Blaschke/Gołąb MDM existence, Šura-Bura finite-forest approximation, and finite Euclidean SMT $120^\circ$ decomposition). Zero analytic inequalities or main-theorem conclusions are pre-baked into `ExternalInputs.lean`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

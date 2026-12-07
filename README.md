# The Miranda--Paolini--Stepanov (2006) Horseshoe Conjecture Is True

**Author:** Dave Goel
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24907225
**Version 1.10 record:** https://doi.org/10.5281/zenodo.24907226

## What is in this repository

- [lean/](lean/) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of all 29 numbered mathematical results in the paper, with zero custom Lean axioms and zero proof holes in `lean/MPSHorseshoe/` and `lean/RegistrySolution.lean`:
  - **Standalone unconditional challenge (`lean/RegistryChallenge.lean`, `lean/RegistrySolution.lean`, `lean/comparator.json`):** 259-line Mathlib-only pure term-mode challenge and zero-hole solution comparing five flagship 100%-unconditional core theorems (`thm_4_3_Fmaster_admissible`, `thm_5_2_R_elim`, `thm_5_3_lambda_star_props`, `thm_5_4_single_attach`, `thm_8_1_steiner_surplus`) solely from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - **Complete 29-result library (`lean/MPSHorseshoe/`):** 16 results proved 100% unconditionally (including outer-disk containment `prop_2_1_outer_disk` via Mathlib's `hausdorffMeasure`, global involute calibrations `lem_2_2_calibrations`, non-full splitting `lem_4_1_nonfull_split`, `F_master` admissibility `thm_4_3_Fmaster_admissible`, end-component $R$-elimination and 6-row deficit certification `thm_5_1`--`thm_5_3` and `lem_B_1`--`lem_B_5`, single-attachment and uncapped middle separation `thm_5_4` and `cor_B_6`, planar forest gap-assignment bijection `thm_6_5_forest_bijection`, and the quantitative circle-Steiner surplus $> 0.0780$ `thm_8_1_steiner_surplus`), 4 results with 100%-unconditional primary parts (`thm_4_2_master_engine`, `thm_5_5_multi_attach`, `lem_5_6_lambda_loose`, `lem_6_1_pockets`), and 9 global geometric closure results (`thm_3_1`, `lem_B_7`, `lem_6_2`, `thm_6_3`, `thm_6_4`, `thm_7_1`, `thm_8_2`, `thm_1_1`, `cor_1_2`) proved constructively on top of three minimal named `Prop` hypothesis records (`PlanarContinuumH1`, `PlanarJordanTopology`, `MDMExistenceAndSMT`) in `lean/MPSHorseshoe/Defs/ExternalInputs.lean`.
  - Includes the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map ([lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv)), audit notes ([lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md)), kernel axiom report ([lean/AUDIT.md](lean/AUDIT.md)), Palomar metadata ([lean/formalization.yaml](lean/formalization.yaml)), and verification script ([lean/scripts/check.sh](lean/scripts/check.sh)).
- [comparator/](comparator/) — all 29 theorem statements with proofs left open (`Challenge.lean`) and configuration (`comparator.json`, `lakefile.toml`) for comparing them against `MPSHorseshoe` with `lake comparator`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

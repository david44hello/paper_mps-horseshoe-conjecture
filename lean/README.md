# The Miranda--Paolini--Stepanov (2006) Horseshoe Conjecture Is True

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mps-horseshoe-conjecture).

This directory provides a Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization comparing five unconditional analytic and circle-Steiner core theorems of the paper via `RegistryChallenge.lean` and mapping all 29 numbered mathematical results in `lean/MPSHorseshoe/`, with zero custom Lean axioms and zero proof holes in `lean/MPSHorseshoe/` and `lean/RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **16 of 29 mapped declarations** are proved 100% unconditionally without any external hypotheses — including outer-disk containment (`prop_2_1_outer_disk` via Mathlib's `MeasureTheory.Measure.hausdorffMeasure`), global involute calibrations (`lem_2_2_calibrations`), the non-full splitting lemma (`lem_4_1_nonfull_split`), admissibility and exact outward breakpoints of $F_{\mathrm{master}}$ (`thm_4_3_Fmaster_admissible`), the full end-component $R$-elimination and 6-row deficit certification (`thm_5_1_end_reduction`, `thm_5_2_R_elim`, `thm_5_3_lambda_star_props`, `lem_B_1_M_dual`, `lem_B_2_M_half_pi`, `thm_B_3_outside_B`, `cor_B_4_halfplane_limit`, `lem_B_5_lambda_dual`), single-attachment and uncapped middle-component separation (`thm_5_4_single_attach`, `cor_B_6_uncapped_sep`), planar forest gap-assignment bijection (`thm_6_5_forest_bijection`), and the quantitative circle-Steiner surplus $> 0.0780 > 0.07780$ (`thm_8_1_steiner_surplus`).
- **4 additional declarations** have 100%-unconditional primary parts (`thm_4_2_master_engine` Part 1 for minimal planar Euclidean Steiner trees, `thm_5_5_multi_attach` Parts 1–2 for Pairings 1–2, `lem_5_6_lambda_loose` Parts 1–4, `lem_6_1_pockets` Part 1 for connected covered arcs) and isolate classical geometric-measure / planar-topology bridges as explicit named `Prop` hypotheses in their remaining parts.
- **9 global geometric closure declarations** (including the companion classification of all minimizers `thm_1_1_main` and `cor_1_2_opaque`, alongside `thm_3_1_exterior_rigidity`, `lem_B_7_pairing3`, `lem_6_2_no_two_comp`, `thm_6_3_forest_reduction`, `thm_6_4_annulus_order`, `thm_7_1_chord_only`, `thm_8_2_completion`) are conditional on three explicit project-specific `Prop` hypothesis records (`PlanarContinuumH1`, `PlanarJordanTopology`, `MDMExistenceAndSMT`) in `MPSHorseshoe/Defs/ExternalInputs.lean` supplying finite-forest approximation, annulus ordering, and continuum/chord bounds while proving all quantitative inequalities, calibrations, $R$-elimination steps, Melzak–Ptolemy contractions, gap bijections, chord-excess bounds, and the $+0.00020$ closure constructively.
- **`RegistryChallenge.lean` and `RegistrySolution.lean`** provide a standalone Mathlib-only challenge/solution pair (`comparator.json`) comparing five 100%-unconditional core theorems (`thm_4_3_Fmaster_admissible`, `thm_5_2_R_elim`, `thm_5_3_lambda_star_props`, `thm_5_4_single_attach`, `thm_8_1_steiner_surplus`) with zero external hypotheses.

The [guide](WHAT_TO_READ.md) documents the exact scope of every mapped statement, the definitions, the proof architecture, and the verification commands.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

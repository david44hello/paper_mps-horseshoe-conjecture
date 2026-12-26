# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MPSHorseshoe.cor_1_2_opaque` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.cor_B_4_halfplane_limit` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.cor_B_6_uncapped_sep` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_2_2_calibrations` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_4_1_given_cut` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_4_1_nonfull_split` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_5_6_lambda_loose` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_6_1_pockets` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_6_2_no_two_comp` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_B_1_M_dual` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_B_2_M_half_pi` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_B_5_lambda_dual` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.lem_B_7_pairing3` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.prop_2_1_outer_disk` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_1_1_main` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_3_1_exterior_rigidity` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_4_2_master_engine` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_4_3_Fmaster_admissible` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_5_1_end_reduction` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_5_2_R_elim` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_5_3_lambda_star_props` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_5_4_single_attach` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_5_5_multi_attach` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_6_3_forest_reduction` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_6_4_annulus_order` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_6_5_forest_bijection` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_7_1_chord_only` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_8_1_steiner_surplus` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_8_2_completion` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MPSHorseshoe.thm_B_3_outside_B` | 27 | `Classical.choice`, `Quot.sound`, `propext` |

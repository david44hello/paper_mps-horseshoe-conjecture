# What to read

This guide explains what the Lean files prove about *The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True* and where to look.

## The short version

1. All definitions that the statements use are in one file, `MPSHorseshoe/Defs.lean`.
2. The 29 numbered results are stated in `MPSHorseshoe/Paper/Statements.lean`, each with a one-line proof that names the theorem behind it.
3. `RegistryChallenge.lean` repeats the definitions and the 30 statements with open proofs. The library proves them under the same names. To trust the results, read this one file. Lean checks the rest.
4. The 30 statements cover 29 numbered results. The proofs use no custom axioms and assume no result of the literature or step of the paper.

For Lemma 4.1, read `lem_4_1_given_cut` first. The two lists of terminals start at the cut and use the angles of the original list. The Boolean label records which piece contains each other vertex. In `Rows/CutDegree.lean`, a comparison with a network having one extra junction forces the incident directions to meet at angles of at least 120 degrees. All point strictly into the disk, so there are at most two. In `Rows/GivenCut.lean`, each piece needs an edge at the cut to reach its other terminals. The two branches cannot alternate around the circle, since the corresponding paths would cross. This gives the gap inequality for the supplied lists. The edge lengths add, giving the second inequality. The separate construction in `lem_4_1_nonfull_split` starts from degree two.

The main theorem is `thm_1_1_main`. For all $R > r > 0$ it says three things: the horseshoe is a maximal distance minimizer (`IsMDM`), its length is `horseshoeLen R r`, and every minimizer is a rotated copy of it.

In Lemma 2.2 Lean proves the boundary distance inside the proof and gives disk membership in the compared statement. In Theorem 6.4 the proof orders the lifted coverage intervals. The compared statement gives ordered attachment hulls, coverage, transition points and an upper bound on scaled lift length.

## The definitions to read first

| Lean | Meaning |
| --- | --- |
| `H1`, `H1Real` | one-dimensional Hausdorff measure on $\mathbb{C}$, Mathlib's `hausdorffMeasure 1`, and its value as a real number |
| `IsCompetitor R r S` | $S$ is compact and connected, and every point of $\partial B_R(0)$ is within distance $r$ of $S$ |
| `IsMDM R r S` | $S$ is a competitor of least length |
| `horseshoeSet R r`, `horseshoeLen R r` | the arc of $\partial B_{R-r}(0)$ with its two tangent segments, and the printed length |
| `rotSet φ S` | the set $S$ turned by the angle $\varphi$ |
| `dExt`, `H1Ext` | the path metric of the cover $[1, \infty) \times \mathbb{R}$ and its Hausdorff measure |
| `IsPathExt`, `IsTwoBranchTree` | a path in the cover, and a union of five paths pairing `a` with `b` and `c` with `d`, of length equal to the sum of the five lengths |
| `CircleTerminals`, `CircleSteinerTree` | points of the unit circle in cyclic order, and a straight-line tree in the closed unit disk that contains them |
| `IsFull`, `IsPlanar`, `IsMinimalPlanar` | local conditions on such a tree: every end has degree one and every inner node has three edges at $120^\circ$; no crossing; and the version with ends of degree one or two |
| `FiniteForest R` | finitely many disjoint outer parts that cover the circle together, joined by full trees in the inner disk, with a tree as incidence graph |

## The 29 results

| Paper | Lean | Where it is proved (`MPSHorseshoe/`) |
| --- | --- | --- |
| Theorem 1.1 | `thm_1_1_main` | `Rows/Main` |
| Corollary 1.2 | `cor_1_2_opaque` | `Rows/Main` |
| Proposition 2.1 | `prop_2_1_outer_disk` | `Rows/Main`, `Proofs/Lane2/OuterDiskAndPockets` |
| Lemma 2.2 | `lem_2_2_calibrations` | `Rows/Calibrations`, `Proofs/Calibrations` |
| Theorem 3.1 | `thm_3_1_exterior_rigidity` | `Rows/Main`, `Cover/Rigidity`, `Forest/LowerBound` |
| Lemma 4.1, prescribed split | `lem_4_1_given_cut` | `Rows/CutDegree`, `Rows/GivenCut` |
| Lemma 4.1, construction | `lem_4_1_nonfull_split` | `Rows/Splitting` |
| Theorem 4.2 | `thm_4_2_master_engine` | `Rows/Master`, `Proofs/Lane2/MasterSteinerEngine` |
| Theorem 4.3 | `thm_4_3_Fmaster_admissible` | `Rows/Bridge`, `Proofs/Lane2/FmasterAdmissible` |
| Theorem 5.1 | `thm_5_1_end_reduction` | `Rows/Components`, `Cover/Bounds` |
| Theorem 5.2 | `thm_5_2_R_elim` | `Proofs/EndRElim` |
| Theorem 5.3 | `thm_5_3_lambda_star_props` | `Proofs/LambdaStarProps` |
| Theorem 5.4 | `thm_5_4_single_attach` | `Proofs/MiddleSingle` |
| Theorem 5.5 | `thm_5_5_multi_attach` | `Rows/Components`, `Proofs/MiddleMulti` |
| Lemma 5.6 | `lem_5_6_lambda_loose` | `Rows/Components`, `Proofs/Pairing1AndLoose` |
| Lemma 6.1 | `lem_6_1_pockets` | `Rows/Reduction`, `Proofs/Lane2/OuterDiskAndPockets` |
| Lemma 6.2 | `lem_6_2_no_two_comp` | `Rows/Reduction`, `Forest/LowerBound` |
| Theorem 6.3 | `thm_6_3_forest_reduction` | `Rows/Reduction`, `Forest/Split`, `Forest/Build`, `Network/` |
| Theorem 6.4 | `thm_6_4_annulus_order` | `Rows/Annulus`, `Forest/Cyclic`, `Forest/Order` |
| Theorem 6.5 | `thm_6_5_forest_bijection` | `Forest/Gaps` |
| Theorem 7.1 | `thm_7_1_chord_only` | `Rows/Reduction`, `Forest/LowerBound` |
| Theorem 8.1 | `thm_8_1_steiner_surplus` | `Proofs/Lane2/SteinerSurplus` |
| Theorem 8.2 | `thm_8_2_completion` | `Rows/Main`, `Forest/Unique` |
| Lemma B.1 | `lem_B_1_M_dual` | `Rows/Dual`, `Proofs/EndDualBase` |
| Lemma B.2 | `lem_B_2_M_half_pi` | `Proofs/EndDualBase` |
| Theorem B.3 | `thm_B_3_outside_B` | `Proofs/EndDualBounds` |
| Corollary B.4 | `cor_B_4_halfplane_limit` | `Proofs/EndDualBounds` |
| Lemma B.5 | `lem_B_5_lambda_dual` | `Proofs/EndDualBounds` |
| Corollary B.6 | `cor_B_6_uncapped_sep` | `Proofs/MiddleSingle` |
| Lemma B.7 | `lem_B_7_pairing3` | `Rows/Components`, `Cover/Pairing`, `Cover/Paths` |

`CLAIM_MAP.tsv` lists the numbered results and summarizes their hypotheses.

## How the proof is organized

The calibrations, the bounds for one outer part, the function $F_{\mathrm{master}}$ and the surplus of Theorem 8.1 follow the paper (`Proofs/`). For plane topology and for sets of finite length the Lean proof goes its own way. It avoids the arcwise connectedness theorem for continua of finite length, the Jordan curve theorem and the coarea formula. It assumes no existence theorem for minimizers or Steiner minimal trees. For two or more nonempty compact terminal sets it proves that a shortest network exists and chooses one with the fewest free nodes.

| Step | Files |
| --- | --- |
| A compact connected set of finite length is covered by finitely many small pieces. The graph of the pieces that touch is connected, and paths in it give lower bounds for the length. | `Planar/Covers`, `Planar/Nerve`, `Planar/Pieces`, `Planar/Slices` |
| Two paths in a strip that cross in order have a common point. | `Planar/Crossing`, `Planar/NervePaths` |
| For $R > 1$, a compact connected set of finite length in the closed annulus of radii $R-1$ and $R$ that misses a ray from the origin has a compact connected lift. Its length in the path metric is at most the original length divided by $(R-1)$. There the bounds of Section 5 hold for sets. | `Cover/` |
| Between disjoint outer parts there is a shortest network of straight edges with free nodes. It has no crossing, its free nodes have three edges at $120^\circ$, and it falls apart into full Steiner trees. | `Network/` |
| So for every compact connected covering set of finite length in $\overline{B_R(0)}$ and every $\varepsilon > 0$ there is a finite forest that covers the circle, too, and is at most $\varepsilon$ longer. | `Forest/Split`, `Forest/Build` |
| The outer parts of a forest have a cyclic order. Hall's marriage theorem matches all but the last gap to the non-root gaps of the terminal sets. | `Forest/Cyclic`, `Forest/Order`, `Forest/Gaps` |
| Every finite forest has length at least $L_H(R)$. | `Forest/LowerBound` |
| Every compact connected covering set has length at least $L_H(R)$. If a shortest set entered the inner disk, removing a small disk, pushing the remaining components radially outward and joining selected components by short chords would give a shorter covering set. | `Forest/Unique` |
| By Theorem 3.1 a shortest set is then a rotated horseshoe. | `Cover/Rigidity`, `Rows/Main` |

## Not here

Section 9 of the paper (a conjecture on ellipses, an open problem on spheres, a remark on the numerical slack), the figures, and the history in the introduction.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

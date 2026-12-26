# The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True

Dave Goel · [Paper, version 4](https://doi.org/10.5281/zenodo.25565877) · [Proofs in this snapshot](lean/README.md)

## Lean 4 Verification

For the current version on the main branch, see the repository's Lean 4 source: https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/main/lean

The 30 statements checked with lake comparator using nanoda 0.4.32 cover all 29 numbered results of Sections 1–8 and Appendix B, including Theorem 1.1 for all R > r > 0 and Corollary 1.2. The proofs use only Lean's three standard axioms, with no external results or steps of the paper assumed. Section 9 is not formalized.

Lemma 4.1 has two statements. For a given cut of a shortest tree at a terminal, Lean proves that the terminal has degree two, with one edge in each piece, and proves both inequalities for those pieces. The second formulation constructs a split at a terminal of degree two under local conditions. The [v4 tag](https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v4/lean) and [Palomar version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000028&version=2) contain 29 statements and only the construction for Lemma 4.1. The main horseshoe proof handles the cases separately.

In Lemma 2.2 Lean proves the boundary distance inside the proof and gives disk membership in the compared statement. In Theorem 6.4 the proof orders the lifted coverage intervals. The compared statement gives ordered attachment hulls, coverage, transition points and an upper bound on scaled lift length.

The finite-length hypotheses in Theorems 5.1, 5.5 and Lemma 5.6 exclude only automatic infinite lower bounds. In Lemma 6.2 the covering set contains the interior bridge. See the [Lean guide](lean/README.md) for the precise conditions.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).

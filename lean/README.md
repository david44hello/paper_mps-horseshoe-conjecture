<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked these proofs. Comparator checked the statements against the proofs. The earlier proof is registered on Palomar as [PALOMAR-2026-12-08-000028](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000028&version=2).**

All 29 numbered results are proved using only Lean's three standard axioms, with no external results or steps of the paper assumed. The [v4 tag](https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v4/lean) and the earlier registration contain 29 statements. This folder adds a thirtieth statement for the given cut in Lemma 4.1.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | an independent proof checker agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | the earlier proof at the v4 tag was also checked by con-ron | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mps-horseshoe-conjecture/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mps-horseshoe-conjecture).

Theorem numbers as in version 4 of the paper.

The 30 statements cover all 29 numbered results of Sections 1–8 and Appendix B. Section 9 is not formalized.

- **Theorem 1.1.** For all $R > r > 0$ the horseshoe $\Sigma_H(R, r)$ is a shortest compact connected set whose closed $r$-neighborhood covers the circle $\partial B_R(0)$. Its length is $L_H(R, r) = 2(\pi - \alpha^*)\rho + 2(\sqrt{2Rr - r^2} - r)$ with $\rho = R - r$ and $\alpha^* = \arccos(\rho/R)$, and every shortest set is a rotated copy of it. That a shortest set exists is part of the result.
- **Corollary 1.2.** Every compact connected set whose convex hull contains the open unit disk has length at least $\pi + 2$.
- **Theorem 3.1.** Among the compact connected covering sets of finite length that stay outside $B_{R-1}(0)$ (for $r = 1$), the horseshoe is the shortest one, up to rotation.
- **Lemma 4.1.** For a given cut of a shortest embedded tree on the unit circle, number the terminals starting at the cut. Lean proves degree two there, one edge in each prescribed piece, and both inequalities for those pieces. Length is the sum of Euclidean edge lengths. A separate statement constructs a split from degree two under the local conditions `IsMinimalPlanar`.
- **Theorems 4.2 and 4.3.** A lower bound for every compact connected set that contains at least two given points of the unit circle, and the numbers of the function $F_{\mathrm{master}}$ in it.
- **Theorems 5.1 to 5.5 and Lemma 5.6.** Theorems 5.2 to 5.4 study cost functions. Theorems 5.1 and 5.5 and Lemma 5.6 bound costs for compact connected sets of finite length in the cover with its path metric. The reach to each required half-plane is at most π.
- **Theorems 6.3 to 6.5, 7.1 and 8.1.** For every compact connected covering set of finite length in $\overline{B_R(0)}$ and every $\varepsilon > 0$ there is a finite forest of outer parts and full Steiner trees that covers the circle, too, and is at most $\varepsilon$ longer. With at least two outer parts, their attachment hulls have a cyclic order. The gaps between the disjoint arcs, except the last gap, correspond one to one to the non-root gaps of the terminal sets. Each lies in its partner. A planar full tree with at least three ends exceeds the sum of `Phi064` on its half-gaps, omitting a largest one, by more than 0.0780.
- **Theorem 8.2.** Every compact connected covering set has length at least $L_H(R)$, and no shortest set enters $B_{R-1}(0)$.

In Lemma 2.2 Lean proves the boundary distance inside the proof and gives disk membership in the compared statement. In Theorem 6.4 the proof orders the lifted coverage intervals. The compared statement gives ordered attachment hulls, coverage, transition points and an upper bound on scaled lift length.

**What is assumed.** Nothing from the literature, and no custom axiom. All proofs use only Lean's three standard axioms. The lower bounds in Theorems 5.1, 5.5 and Lemma 5.6 use finite length, since infinite length makes the bounds automatic. In Lemma 6.2 the covering set contains the interior bridge. Earlier versions of this folder (tags `v2.00` to `v3`) passed nine statements to the theorems as inputs, and some of these were wrong as written. None of them is left. The notes on scope give details of the differences from the paper.

The one file with open proofs is `RegistryChallenge.lean`. It holds all definitions and the 30 statements for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

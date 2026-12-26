<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-08-000028](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000028&version=2).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed (Lemma 4.1 interface scope note below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mps-horseshoe-conjecture/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mps-horseshoe-conjecture).

This folder formalizes 29 numbered results of the paper, from the outer-disk containment to the main Theorem 1.1 and Corollary 1.2. No theorem has a result of the literature as a hypothesis. Scope note on Lemma 4.1: Lean proves the reversed direction (assuming degree two at a terminal under the local conditions `IsMinimalPlanar` and constructing an existential split), rather than deducing degree two from a given cut of a shortest tree; the main horseshoe proof in Lean handles the cases separately and has no missing step.

- **Theorem 1.1.** For all $R > r > 0$ the horseshoe $\Sigma_H(R, r)$ is a shortest compact connected set whose closed $r$-neighborhood covers the circle $\partial B_R(0)$. Its length is $L_H(R, r) = 2(\pi - \alpha^*)\rho + 2(\sqrt{2Rr - r^2} - r)$ with $\rho = R - r$ and $\alpha^* = \arccos(\rho/R)$, and every shortest set is a rotated copy of it. That a shortest set exists is part of the result.
- **Corollary 1.2.** Every compact connected set whose convex hull contains the open unit disk has length at least $\pi + 2$.
- **Theorem 3.1.** Among the compact connected covering sets of finite length that stay outside $B_{R-1}(0)$ (for $r = 1$), the horseshoe is the shortest one, up to rotation.
- **Theorems 4.2 and 4.3.** A lower bound for every compact connected set that contains given points of the unit circle, and the numbers of the function $F_{\mathrm{master}}$ in it.
- **Theorems 5.1 to 5.5 and Lemma 5.6.** The cost of one outer part, for compact connected sets in the cover $[1, \infty) \times \mathbb{R}$ with its path metric.
- **Theorems 6.3 to 6.5, 7.1 and 8.1.** For every compact connected covering set of finite length in $\overline{B_R(0)}$ and every $\varepsilon > 0$ there is a finite forest of outer parts and full Steiner trees that covers the circle, too, and is at most $\varepsilon$ longer. The outer parts have a cyclic order, each gap between them belongs to one gap of a tree, and trees with at least three ends have a surplus above $0.0780$.
- **Theorem 8.2.** Every compact connected covering set has length at least $L_H(R)$, and no shortest set enters $B_{R-1}(0)$.

**What is assumed.** Nothing from the literature, and no custom axiom. All proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). For Lemma 4.1, Lean proves the reversed direction (taking degree two at a terminal under `IsMinimalPlanar` to build an existential split rather than deducing degree two from a given cut of a shortest tree), while the main horseshoe proof splits into cases separately with no missing argument. Earlier versions of this folder (tags `v2.00` to `v3`) passed nine statements to the theorems as inputs, and some of these were wrong as written. None of them is left. [AUDIT_NOTES.md](AUDIT_NOTES.md) says more about this and about the places where a Lean statement differs from the printed one.

The one file with open proofs is `RegistryChallenge.lean`. It holds all definitions and the 29 statements for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

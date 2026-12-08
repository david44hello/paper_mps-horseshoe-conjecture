# The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True

**Author:** Dave Goel  
**Version:** 1.10 (December 6, 2026)  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24907225  
**Version 1.10 record:** https://doi.org/10.5281/zenodo.24907226  
**Hexagon Math:** https://hexagonmath.org/2612.00770

## Overview

This repository holds the standalone 37-page preprint proving that the 2006 Miranda–Paolini–Stepanov horseshoe conjecture is true: for every circle $\partial B_R(0)$ and every covering radius $0 < r < R$, every maximal distance minimizer (a compact connected set of minimal one-dimensional Hausdorff measure whose closed $r$-neighborhood covers $\partial B_R(0)$) is a horseshoe.

## Lean 4 Formalization and Palomar Registry

- **Palomar entry:** [`PALOMAR-2026-12-08-000028` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000028&version=1) — registered on commit `e145eacb` (tag `v2.02`, `high` trust / Mathlib-only challenge), comparing five 100%-unconditional analytic and circle-Steiner core theorems (`thm_4_3_Fmaster_admissible`, `thm_5_2_R_elim`, `thm_5_3_lambda_star_props`, `thm_5_4_single_attach`, and `thm_8_1_steiner_surplus`) directly in `lean/RegistryChallenge.lean` vs. `lean/RegistrySolution.lean` via `lake comparator` using `nanoda 0.4.32` (and `con-ron`). The `lean/` and `comparator/` trees on `main` (tag `v2.00`) are byte-identical to registered tag `v2.02`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `MPSHorseshoe`, Mathlib `v4.35.0`): maps all 29 numbered results in `MPSHorseshoe.Paper.Statements` (16 proved 100% unconditionally including the 5 Palomar flagships, 4 with unconditional primary parts, and the companion minimizer classification taking three explicit project-specific `Prop` hypothesis records `PlanarContinuumH1`, `PlanarJordanTopology`, and `MDMExistenceAndSMT` in `MPSHorseshoe/Defs/ExternalInputs.lean`, excluded from `RegistryChallenge.lean`), all proved from Lean's three standard kernel axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `native_decide`, and zero `sorry` in `lean/MPSHorseshoe/` and `lean/RegistrySolution.lean`. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — Full 29-target `lake comparator` challenge and configuration for `MPSHorseshoe.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Contents

- `paper/Goel_MPS_Horseshoe_Conjecture_v1.10.pdf` — Preprint PDF (37 pages, v1.10; `MD5: 755d01138578eee7a8437e7cac25ec3a`; Zenodo https://doi.org/10.5281/zenodo.24907226).
- `tex/mps_horseshoe.tex` — Single-source LaTeX file compiling identically to the PDF above.
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 29-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`paper/Goel_MPS_Horseshoe_Conjecture_v1.10.pdf`, `tex/mps_horseshoe.tex`):** Copyright (C) 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

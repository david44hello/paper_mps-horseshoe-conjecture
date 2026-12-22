# The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/HBXKE.RROLB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25542763  
**Hexagon Math:** https://hexagonmath.org/2612.00770  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24907225

## Overview

This repository holds the standalone 37-page preprint proving that the 2006 Miranda–Paolini–Stepanov horseshoe conjecture is true: for every circle $`\partial B_R(0)`$ and every covering radius $`0 < r < R`$, every maximal distance minimizer (a compact connected set of minimal one-dimensional Hausdorff measure whose closed $`r`$-neighborhood covers $`\partial B_R(0)`$) is a horseshoe.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-08-000028` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000028&version=1 registers 5 selected statements, Theorems 4.3, 5.2, 5.3, 5.4, and 8.1, on tag https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v2.02/lean ). 14 of 29 checked statements are proved unconditionally (Proposition 2.1, Lemmas 2.2, B.1, B.2, and B.5, Lemma 4.1 for a split inside one gap, Theorems 4.3, 5.2–5.4, 8.1, and B.3, and Corollaries B.4 and B.6), and 15 (including Theorem 1.1, Corollary 1.2, Theorem 3.1, Theorem 4.2 for general continua, and Theorems 5.1, 5.5, 6.3–6.5, 7.1, and 8.2) are proved from facts on planar continua, Jordan curves, and Steiner trees that this paper proves by hand or cites, among them Theorem 6.3, Lemmas 6.1(2) and B.7, and most of Theorem 6.4 themselves, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Corollary 1.2, the other 13 statements proved from such facts, parts of Lemmas 2.2 and B.1, and the uniqueness in Theorem 4.3 are not formalized as stated.

Start with [lean/README.md](lean/README.md).

## Contents

- `paper/Goel_MPS_Horseshoe_Conjecture_v3.pdf` — Preprint PDF (v3, 37 pages, 5 figures).
- `tex/Goel_MPS_Horseshoe_Conjecture_v3.tex` — Single-source LaTeX file.
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 29-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`paper/Goel_MPS_Horseshoe_Conjecture_v3.pdf`, `tex/Goel_MPS_Horseshoe_Conjecture_v3.tex`):** Copyright (C) 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

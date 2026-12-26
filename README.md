# The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/HBXKE.RROLB  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25565877  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24907225  
**Hexagon Math:** https://hexagonmath.org/2612.00770

## Abstract

We prove the Miranda–Paolini–Stepanov (2006) horseshoe conjecture. For every planar circle and every covering radius strictly smaller than its radius, the unique compact connected set of minimal one-dimensional Hausdorff measure whose closed neighborhood of that radius covers the circle is, up to rotation, the symmetric horseshoe formed by a concentric circular arc and two tangent line segments. This closes the twenty-year open range where the circle's radius is at most 4.98 times the covering radius, and in the degenerate limit yields an independent elementary proof of the Faber–Mycielski–Pedersen lower bound for connected opaque sets of the unit disk.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v4/lean. 29 numbered theorems, propositions, lemmas and corollaries of Sections 1–8 and Appendix B — including the main Theorem 1.1 for all R > r > 0 and Corollary 1.2 — are formalized from Mathlib using only Lean's three standard axioms, with no result of the literature assumed, and are checked with lake comparator using nanoda 0.4.32 (Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000028&version=2). Scope note on Lemma 4.1: Lean proves the reversed direction (assuming degree two at a terminal under the local conditions `IsMinimalPlanar` and constructing an existential split), rather than deducing degree two from a given cut of a shortest tree; the main horseshoe proof in Lean handles the cases separately and has no missing step. Finite-length hypotheses in Theorems 5.1, 5.5 and Lemma 5.6 eliminate only automatic infinite lower bounds; Lemma 6.2 takes the interior bridge T contained in the covering set. The Lean files of versions 2 and 3 passed nine statements as inputs to 13 of the 29 theorems, among them Theorem 1.1, and two of the nine were false as written. This concerned the Lean files, not the proof in the paper. Not formalized: Section 9.

## Contents

- `paper/Goel_MPS_Horseshoe_Conjecture_v4.pdf`: the paper (v4, 37 pages).
- `paper/Goel_MPS_Horseshoe_Conjecture_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 17:41:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

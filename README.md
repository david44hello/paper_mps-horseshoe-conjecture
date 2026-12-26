# The Miranda–Paolini–Stepanov (2006) Horseshoe Conjecture Is True

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/HBXKE.RROLB  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25663216  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24907225  
**Hexagon Math:** https://hexagonmath.org/2612.00770

## Abstract

We prove the Miranda–Paolini–Stepanov (2006) horseshoe conjecture. For every planar circle and every covering radius strictly smaller than its radius, the unique compact connected set of minimal one-dimensional Hausdorff measure whose closed neighborhood of that radius covers the circle is, up to rotation, the symmetric horseshoe formed by a concentric circular arc and two tangent line segments. This closes the twenty-year open range where the circle's radius is at most 4.98 times the covering radius, and in the degenerate limit yields an independent elementary proof of the Faber–Mycielski–Pedersen lower bound for connected opaque sets of the unit disk.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/main/lean

The 30 statements checked with lake comparator using nanoda 0.4.32 cover all 29 numbered results of Sections 1–8 and Appendix B, including Theorem 1.1 for all R > r > 0 and Corollary 1.2. The proofs use only Lean's three standard axioms, with no external results or steps of the paper assumed. Section 9 is not formalized.

Lemma 4.1 has two statements. For a given cut of a shortest tree at a terminal, Lean proves that the terminal has degree two, with one edge in each piece, and proves both inequalities for those pieces. The second formulation constructs a split at a terminal of degree two under local conditions. The [v4 tag](https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v4/lean) and [Palomar version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000028&version=2) contain 29 statements and only the construction for Lemma 4.1. The main horseshoe proof handles the cases separately.

In Lemma 2.2 Lean proves the boundary distance inside the proof and gives disk membership in the compared statement. In Theorem 6.4 the proof orders the lifted coverage intervals. The compared statement gives ordered attachment hulls, coverage, transition points and an upper bound on scaled lift length.

The finite-length hypotheses in Theorems 5.1, 5.5 and Lemma 5.6 exclude only automatic infinite lower bounds. In Lemma 6.2 the covering set contains the interior bridge. See the [Lean guide](lean/README.md) for the precise conditions.

The Lean files of versions 2 and 3 passed nine statements as inputs to 13 of the 29 theorems, among them Theorem 1.1, and two of the nine were false as written. This affected the Lean files. The proof in the paper was unchanged.

Theorem numbers as in version 5 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mps-horseshoe-conjecture/

## Contents

- `paper/Goel_MPS_Horseshoe_Conjecture_v5.pdf`: the paper (v5, 37 pages).
- `paper/Goel_MPS_Horseshoe_Conjecture_v5.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 17:41:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_mps-horseshoe-conjecture/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 17:55:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981714** (`2026-12-26 18:16:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

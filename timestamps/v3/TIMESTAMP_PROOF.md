# Cryptographic Timestamp Proof — paper_mps-horseshoe-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mps-horseshoe-conjecture (v3)`
- **Proof Package Generated:** `2026-12-22 20:49:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `183097ae2fc4e3970eb4d45be10c8d6445de13179d5aafe076e45c966a69fad8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:38 UTC** (signed by DigiCert, serial `0xE8E31039022FAEF43371290D7E3F1AA6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_MPS_Horseshoe_Conjecture_v3.pdf` | 1,010,777 | `ca7bb6d74e5377453571c12f8281a6256262c66869c9e090dadd48539075a64e` |
| `Goel_MPS_Horseshoe_Conjecture_v3.tex` | 270,936 | `6ee8d61b6e9b11cbd0098106bd7f27e0455baf03814f092db3e3a9d06efb26b5` |
| `Goel_MPS_Horseshoe_Conjecture_v3_source.zip` | 76,738 | `1d71685d68cd452fefd807fe6e713b90bb308ee2f7de5455ec9fb6df6b723793` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `183097ae2fc4e3970eb4d45be10c8d6445de13179d5aafe076e45c966a69fad8`) at **`2026-12-22 20:49:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_MPS_Horseshoe_Conjecture_v3.pdf.tsr` certifies `Goel_MPS_Horseshoe_Conjecture_v3.pdf` (SHA-256 `ca7bb6d74e5377453571c12f8281a6256262c66869c9e090dadd48539075a64e`) at **`2026-12-22 20:49:39 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `183097ae2fc4e3970eb4d45be10c8d6445de13179d5aafe076e45c966a69fad8`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_MPS_Horseshoe_Conjecture_v3.pdf.ots` certifies `Goel_MPS_Horseshoe_Conjecture_v3.pdf` (SHA-256 `ca7bb6d74e5377453571c12f8281a6256262c66869c9e090dadd48539075a64e`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542763
- **GitHub:** https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542763`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_mps-horseshoe-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mps-horseshoe-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_MPS_Horseshoe_Conjecture_v3.pdf` and `Goel_MPS_Horseshoe_Conjecture_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

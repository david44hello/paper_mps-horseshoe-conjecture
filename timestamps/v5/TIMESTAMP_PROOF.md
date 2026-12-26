# Cryptographic Timestamp Proof — paper_mps-horseshoe-conjecture (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mps-horseshoe-conjecture (v5)`
- **Proof Package Generated:** `2026-12-26 17:56:02 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `adf7ac5580c2bba616aab4cd44889f27bbd3b0df5e5b9eff5bd094e4576c3a08`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 17:55:56 UTC** (signed by DigiCert, serial `0x05C60991C652E9C3D47DFD1C0B8FC30A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 17:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_MPS_Horseshoe_Conjecture_v5.pdf` | 1,006,999 | `803f38543645bf41b0fe7b92148142e412a5b2b751d7ca7c466a4fc824a29c6b` |
| `Goel_MPS_Horseshoe_Conjecture_v5.tex` | 270,200 | `f8281fbc51942c4951eb60869c00c72de4bf406887b6f48b05c5f9cc2fb99075` |
| `Goel_MPS_Horseshoe_Conjecture_v5_source.zip` | 76,360 | `70d1b75173167ff552319b4d02513bd60bbedbd8cb67a84ce1cb1d1915854e57` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `adf7ac5580c2bba616aab4cd44889f27bbd3b0df5e5b9eff5bd094e4576c3a08`) at **`2026-12-26 17:55:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_MPS_Horseshoe_Conjecture_v5.pdf.tsr` certifies `Goel_MPS_Horseshoe_Conjecture_v5.pdf` (SHA-256 `803f38543645bf41b0fe7b92148142e412a5b2b751d7ca7c466a4fc824a29c6b`) at **`2026-12-26 17:55:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `adf7ac5580c2bba616aab4cd44889f27bbd3b0df5e5b9eff5bd094e4576c3a08`) — **Pending Bitcoin confirmation — submitted 2026-12-26 17:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_MPS_Horseshoe_Conjecture_v5.pdf.ots` certifies `Goel_MPS_Horseshoe_Conjecture_v5.pdf` (SHA-256 `803f38543645bf41b0fe7b92148142e412a5b2b751d7ca7c466a4fc824a29c6b`) — **Pending Bitcoin confirmation — submitted 2026-12-26 17:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25663216
- **GitHub:** https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25663216`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mps-horseshoe-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mps-horseshoe-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_MPS_Horseshoe_Conjecture_v5.pdf` and `Goel_MPS_Horseshoe_Conjecture_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

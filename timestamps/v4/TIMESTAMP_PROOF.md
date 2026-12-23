# Cryptographic Timestamp Proof — paper_mps-horseshoe-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mps-horseshoe-conjecture (v4)`
- **Proof Package Generated:** `2026-12-23 17:41:48 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d752c29946f754256790e5917b756cd464db998e10864fd9055a5cd2cf090660`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 17:41:36 UTC** (signed by DigiCert, serial `0x6F7BAAD16316DA43718D9617663DE657`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 17:41 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_MPS_Horseshoe_Conjecture_v4.pdf` | 1,011,225 | `8e5f9c2a95e15a9bef3f538341f7c7a75b374448af046213a706f0f12c64f0cc` |
| `Goel_MPS_Horseshoe_Conjecture_v4.tex` | 270,680 | `f4312df0469c3cf285ff7e5688e1bae1c40e652bbfc912f7adcf14a55d6ac2db` |
| `Goel_MPS_Horseshoe_Conjecture_v4_source.zip` | 76,660 | `e55caa506af95528de1690565b4bd5ef790a8113e5d609a8109c74b660741796` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d752c29946f754256790e5917b756cd464db998e10864fd9055a5cd2cf090660`) at **`2026-12-23 17:41:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_MPS_Horseshoe_Conjecture_v4.pdf.tsr` certifies `Goel_MPS_Horseshoe_Conjecture_v4.pdf` (SHA-256 `8e5f9c2a95e15a9bef3f538341f7c7a75b374448af046213a706f0f12c64f0cc`) at **`2026-12-23 17:41:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d752c29946f754256790e5917b756cd464db998e10864fd9055a5cd2cf090660`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_MPS_Horseshoe_Conjecture_v4.pdf.ots` certifies `Goel_MPS_Horseshoe_Conjecture_v4.pdf` (SHA-256 `8e5f9c2a95e15a9bef3f538341f7c7a75b374448af046213a706f0f12c64f0cc`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25565877
- **GitHub:** https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25565877`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_mps-horseshoe-conjecture/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_mps-horseshoe-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mps-horseshoe-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_MPS_Horseshoe_Conjecture_v4.pdf` and `Goel_MPS_Horseshoe_Conjecture_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

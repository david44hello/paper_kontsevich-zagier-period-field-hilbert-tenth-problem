# Cryptographic Timestamp Proof — paper_kontsevich-zagier-period-field-hilbert-tenth-problem (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kontsevich-zagier-period-field-hilbert-tenth-problem (v3)`
- **Proof Package Generated:** `2026-12-23 10:26:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8a84eece7653283b98905703249ab4624996bff4e204c452ac1a9ac482f5279d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:26:40 UTC** (signed by DigiCert, serial `0x98212A8D6E863D0CFF3616DE3A43FDE1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:26 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kontsevich_zagier_period_field_h10_v3_frozen.pdf` | 923,182 | `d20a315ab4ba75ef908e8b7015a418fa4c99b1d9dbdb4c362f3d513a83019c1f` |
| `kontsevich_zagier_period_field_h10_v3.tex` | 177,510 | `aa398ec53afbc3f73b9ea03c7252b29a387beceabd2594d04e2768b6f10880e6` |
| `kontsevich_zagier_period_field_h10_v3_source.zip` | 52,677 | `7fe58d4c206aaa47bfba2fbf5b1f26d65b58e0b224e091672142b5c7040b32c0` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8a84eece7653283b98905703249ab4624996bff4e204c452ac1a9ac482f5279d`) at **`2026-12-23 10:26:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kontsevich_zagier_period_field_h10_v3_frozen.pdf.tsr` certifies `kontsevich_zagier_period_field_h10_v3_frozen.pdf` (SHA-256 `d20a315ab4ba75ef908e8b7015a418fa4c99b1d9dbdb4c362f3d513a83019c1f`) at **`2026-12-23 10:26:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8a84eece7653283b98905703249ab4624996bff4e204c452ac1a9ac482f5279d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kontsevich_zagier_period_field_h10_v3_frozen.pdf.ots` certifies `kontsevich_zagier_period_field_h10_v3_frozen.pdf` (SHA-256 `d20a315ab4ba75ef908e8b7015a418fa4c99b1d9dbdb4c362f3d513a83019c1f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25561200
- **GitHub:** https://github.com/david44hello/paper_kontsevich-zagier-period-field-hilbert-tenth-problem/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25561200`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kontsevich-zagier-period-field-hilbert-tenth-problem/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kontsevich-zagier-period-field-hilbert-tenth-problem`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_kontsevich-zagier-period-field-hilbert-tenth-problem (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kontsevich_zagier_period_field_h10_v3_frozen.pdf` and `kontsevich_zagier_period_field_h10_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

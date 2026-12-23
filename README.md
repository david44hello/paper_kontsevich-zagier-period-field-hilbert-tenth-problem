# Kontsevich-Zagier's (2001) Period Field Is Purely Transcendental and Pinpoints Where Hilbert's Tenth Problem Breaks

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/DMKLI.IOGTZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25561200  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25182068  
**Hexagon:** https://hexagonmath.org/2612.01990  

## Contents

- `paper/kontsevich_zagier_period_field_h10_v3.pdf` — Standalone manuscript (`v3`, 33 pages).
- `paper/kontsevich_zagier_period_field_h10_v3.tex` — Standalone public LaTeX source (`v3`).
- Tagged Lean 4 companion: [`tree/v2.01/lean`](https://github.com/david44hello/paper_kontsevich-zagier-period-field-hilbert-tenth-problem/tree/v2.01/lean) (Apache License 2.0).
- Earlier release: tag [`v1.08`](https://github.com/david44hello/paper_kontsevich-zagier-period-field-hilbert-tenth-problem/tree/v1.08).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kontsevich-zagier-period-field-hilbert-tenth-problem/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). The one checked statement (the uniform exponent-4 Laurent two-Pell single-fold definability of the integers and natural numbers, nonsquareness of the Pell discriminant, and lossless equation conjunction of Theorem 1.3 part 1 and Theorem 5.1 (equations (5.1)–(5.2) and (5.7)) over any characteristic-zero integral domain whose finite subsets containing the chosen element embed into univariate Laurent polynomial rings over an algebraically closed field of characteristic zero with a nonconstant image) is proved unconditionally using only Lean's three standard axioms. Absorbing extra variables from multi-variable Laurent rings into the coefficient field, the single-fold encoding of recursively enumerable sets and the undecidable polynomial family of Theorem 5.1, the affine-curve and finitely-generated-domain extensions of Theorem 1.3 parts 2–3, Theorem 5.2, and Corollary 5.3, Theorems 1.1, 1.2, 1.4, and 1.5, and Appendices A–B are not formalized as stated.

The Lean folder at tag `v2.01` also holds 18 supporting declarations listed in `lean/CLAIM_MAP.tsv`, separate from this single checked comparison.

## Rights

The manuscript is copyright Dave Goel, all rights reserved. The Lean 4 formalization at tag `v2.01` is licensed under the Apache License 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:26:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

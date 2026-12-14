# Reading the uniform exponent-4 Laurent two-Pell single-fold definability theorem

[TwoPell.laurent_two_pell_single_fold_Z_and_N](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the unconditional pure-algebraic core of Theorem 1.3(1) and Theorem 5.1 in [*Kontsevich–Zagier's (2001) Period Field Is Purely Transcendental and Pinpoints Where Hilbert's Tenth Problem Breaks*](https://doi.org/10.5281/zenodo.25182068). See the [public v1.08 source](https://github.com/david44hello/paper_kontsevich-zagier-period-field-hilbert-tenth-problem/blob/6257b4e876e8dcdc6a1ea130e1d4eb1bb9d08620/P_125A_v1.08.tex), line 338 (Theorem 1.3(1)), lines 993–1009 (Theorem 5.1 and explicit two-Pell systems `I_{a,M}` eq. (5.1) and `N_{a,M}` eq. (5.2)), lines 1011–1055 (forward witnesses, width/differential bound `6d < 7d`, Chebyshev exclusion `q = 1`, sign fixing, and `ℕ` test), and lines 1063–1067 (nonsquareness of `a^8 - 1` and lossless equation conjunction eq. (5.7)).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Algebra.Polynomial.Laurent`, `Mathlib.FieldTheory.IsAlgClosed.Basic`, `Mathlib.RingTheory.Localization.FractionRing`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms: every concept is expressed directly via `LaurentPolynomial`, `FractionRing`, `Subring`, `Finset`, `IsAlgClosed`, `CharZero`, `IsDomain`, and `IsSquare`.

The [proof](RegistrySolution.lean) uses the same Mathlib public imports and privately imports only the unconditional pure-Mathlib Laurent engine `PeriodFieldH10.Laurent.TwoPellConverse` (which depends solely on `PeriodFieldH10.Defs.Core`, `PeriodFieldH10.Laurent.PellForward`, `PeriodFieldH10.Laurent.WidthAndNonsquare`, and `PeriodFieldH10.Laurent.Chebyshev`, with zero imports of `Inputs.lean` or any conditional module).

## Structure of the theorem and proof

For any characteristic-zero integral domain `R` and `a : R` such that every finite subset `S ⊆ R` containing `a` lies in a unital subring `A ≤ R` admitting an injective ring homomorphism `φ : A →+* LaurentPolynomial K` over an algebraically closed field `K` of characteristic zero with `φ ⟨a, ha⟩` nonconstant, the single compared theorem proves three coupled statements:

1. **Single-fold definability of `ℤ` by `I_{a,4}` (eq. (5.1), lines 1001–1004).**
   - *Forward direction (`PeriodFieldH10.Laurent.PellForward`):* Recursive Pell polynomials `X_n(b), Y_n(b) ∈ ℤ[b]` satisfy `X_n^2 - (b^2 - 1) Y_n^2 = 1`, `(b - 1) ∣ (X_n - 1)`, and `(b^2 - 1) ∣ (b X_n Y_n - n)`, yielding explicit polynomial witnesses in `ℤ[a]` solving `I_{a,4}(k)` for every `k : ℤ`.
   - *Converse and uniqueness (`WidthAndNonsquare`, `Chebyshev`, `TwoPellConverse`):* Embedding the finite tuple `{a, n, X₁, …, J₂}` into `K[ξ, ξ⁻¹]` gives `width(c^8 - 1) ≥ 7 deg(c)` for any nonconstant `c`, whereas formal logarithmic-derivative bounds via `HahnSeries ℤ K` bound the width of `R₀ = D(X Y' - Y X') + b'(b X Y - n)` by `4 deg(c) + deg(n)`. For nonconstant `n`, choosing the test (`c = a` or `c = a + n`) of maximal pole order gives `6d < 7d`, forcing `R₀ = 0`, constancy of `n`, residue rationality `n = p/q`, Chebyshev relations `T_q(f) = ±c^4`, `l U_{q-1}(f) = ±1`, hence `q = 1` by separability of `U_{q-1}`, positive sign at a root of `b - 1`, and uniqueness of all 8 witness coordinates.
2. **Single-fold definability of `ℕ` by `N_{a,4}` (eqs. (5.1)–(5.2), lines 1005–1009).**
   - Forward witnesses over `ℤ[b]` satisfy `(4 b - 5) ∣ (4 X_n + 3 Y_n - 4 · 2^n)` for `n ≥ 0`; conversely, evaluating `4 X₁ + 3 Y₁ - 4 m = (4 a^4 - 5) Z` at a root of `4 a^4 - 5` forces `m = 2^n ∈ ℤ`, hence `n ≥ 0` and unique `(wn, m, wm, Z)`.
3. **Nonsquareness of `a^8 - 1` and lossless equation conjunction (eq. (5.7), lines 1028 and 1063–1067).**
   - `a^8 - 1` is not a square in `FractionRing R` (via `laurent_pow_sub_one_not_square` at `M = 4`), immediately yielding `u^2 - (a^8 - 1) v^2 = 0 ↔ u = 0 ∧ v = 0` for all `u, v : R`.

## Scope boundary and supporting library

This comparison covers the unconditional `M = 4` Laurent two-Pell theorem under the finite-subset univariate-Laurent embedding hypothesis (`L338`, `L993–1009`, `L1011–1055`, and eq. (5.7) `L1063–1067`). Absorbing extra variables from multi-variable Laurent rings into `K` (line 1022), single-fold Diophantine representation of arbitrary recursively enumerable subsets of `ℕ^n` and the resulting undecidable polynomial family `H(a, j, W) = 0` (lines 994–998 and 1057–1067), affine-curve and finitely-generated-domain extensions (Theorem 1.3(2)–(3), Theorem 5.2, Corollary 5.3), Theorems 1.1, 1.2, 1.4, 1.5, and Appendices A–B (motivic/Tannakian period torsors, CM-period factorizations, period-ring dichotomy, and field Hilbert's tenth problem) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 18 separate supporting declarations in `PeriodFieldH10`: 11 unconditional pure-Mathlib engines (`C01`–`C11`), 2 concrete non-vacuity consistency witnesses (`C12`–`C13`), and 5 conditional headline reductions (`C14`–`C18`) parameterized by explicit external interfaces in `PeriodFieldH10/Defs/Inputs.lean`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 68 / line 96) and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 16 proof modules (`PeriodFieldH10`, its 14 submodules, and `RegistrySolution`; 15 replayed modules and 1 confirmed declaration-free parent `PeriodFieldH10`). All 1,303 requested safe names (1,303 distinct safe names; 683 private) were covered with 0 missing and 0 skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (28,615 declarations), `con-leche` (28,618 declarations), `con-ron` (28,618 declarations), and bundled NanoDa (29,958 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `PeriodFieldH10_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `f898abbe7f4aeb5fa2523e15f677cd8002161da3b0926c63b30fd7e2a7c9732d` (28,618 declaration records, 210,524,640 bytes). Both versions of NanoDa reported 29,958 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`19` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

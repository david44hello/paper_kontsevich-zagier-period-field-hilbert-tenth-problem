# Uniform exponent-4 Laurent two-Pell single-fold definability of `ℤ` and `ℕ`

The [single compared theorem](RegistryChallenge.lean) proves that for every characteristic-zero integral domain `R` and `a : R` such that every finite subset containing `a` lies in a unital subring embedding into `LaurentPolynomial K` (`K` algebraically closed of characteristic zero) with `a` nonconstant, the explicit `M = 4` two-Pell system `I_{a,4}` defines `ℤ` single-fold inside `R`, `N_{a,4}` defines `ℕ` single-fold inside `R`, `a^8 - 1` is nonsquare in `FractionRing R`, and `u^2 - (a^8 - 1) v^2 = 0 ↔ u = 0 ∧ v = 0`, formalizing the unconditional pure-algebraic core of [Theorem 1.3(1) and Theorem 5.1 (line 338, lines 993–1009, 1011–1055, and eq. (5.7) lines 1063–1067)](https://doi.org/10.5281/zenodo.25182068).

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional pure-Mathlib Laurent engine `PeriodFieldH10.Laurent.TwoPellConverse` (which depends only on `Core`, `PellForward`, `WidthAndNonsquare`, and `Chebyshev`, with zero imports of `Inputs.lean` or any conditional module). The [guide](WHAT_TO_READ.md) explains the forward Pell polynomial witnesses, the Laurent width bound `6d < 7d`, the formal Hahn-series logarithmic-derivative residue argument, Chebyshev separability (`q = 1`), and the `b = 5/4` natural-number test, and lists the [18 separate supporting declarations](CLAIM_MAP.tsv) in `PeriodFieldH10` (11 unconditional pure-Mathlib engines, 2 non-vacuity consistency witnesses, and 5 conditional formal reductions). The comparison excludes multi-variable Laurent variable absorption into `K` (line 1022), r.e. single-fold encodings and the undecidable family `H(a, j, W) = 0`, affine-curve and finitely-generated-domain extensions (Theorem 1.3(2)–(3), Theorem 5.2, Corollary 5.3), Theorems 1.1, 1.2, 1.4, 1.5, and Appendices A–B.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 19 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

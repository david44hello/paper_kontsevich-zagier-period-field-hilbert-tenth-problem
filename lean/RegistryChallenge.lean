-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Uniform exponent-4 Laurent two-Pell single-fold definability of `ℤ` and `ℕ`

This standalone formalization target captures the unconditional pure-algebraic
heart of Theorem 1.3(1) (line 338) and Theorem 5.1 (lines 993–1009, proof
lines 1011–1055 and eq. (5.7) lines 1063–1067; public `v1.08` TeX
`P_125A_v1.08.tex` at `main` / `v1.08` commit
`6257b4e876e8dcdc6a1ea130e1d4eb1bb9d08620`, 1,334 lines) of *Kontsevich–Zagier's
(2001) Period Field Is Purely Transcendental and Pinpoints Where Hilbert's Tenth
Problem Breaks*.

The compared statement uses only Mathlib definitions, zero custom definitions,
zero custom interface structures, and zero custom axioms. For any integral
domain `R` of characteristic zero and `a : R` such that every finite subset
`S ⊆ R` containing `a` lies in a unital subring `A ≤ R` admitting an injective
ring homomorphism into a univariate Laurent polynomial ring `K[ξ, ξ⁻¹]` over an
algebraically closed field `K` of characteristic zero sending `a` to a
nonconstant Laurent polynomial:

1. **Single-fold definability of `ℤ` by `I_{a,4}` (eq. (5.1), lines 1001–1004):**
   taking `b = c^4` and `D = c^8 - 1` at both `c = a` and `c = a + n` in
   `X^2 - D Y^2 = 1`, `X - 1 = (b - 1) H₀`, `b X Y - n = D J`, every `k : ℤ`
   admits a unique 8-tuple witness `((X₁, Y₁, H₁, J₁), (X₂, Y₂, H₂, J₂))` in
   `R`, and conversely any `n : R` admitting a witness lies in `ℤ`.
2. **Single-fold definability of `ℕ` by `N_{a,4}` (eqs. (5.1)–(5.2), lines 1005–1009):**
   imposing `I_{a,4}(n)`, `I_{a,4}(m)`, and `4 X₁ + 3 Y₁ - 4 m = (4 a^4 - 5) Z`,
   every `k : ℕ` admits a unique witness tuple `(wn, m, wm, Z)` in `R`, and
   conversely any `n : R` admitting a witness lies in `ℕ`.
3. **Nonsquareness of `a^8 - 1` and lossless equation conjunction (eq. (5.7),
   lines 1028 and 1063–1067):** `a^8 - 1` is not a square in `FractionRing R`,
   and consequently `u^2 - (a^8 - 1) v^2 = 0 ↔ u = 0 ∧ v = 0` for all `u, v : R`.

Outside this comparison: absorbing extra variables from multi-variable Laurent
rings into `K` (line 1022), single-fold Diophantine representation of arbitrary
recursively enumerable subsets of `ℕ^n` and the resulting undecidable polynomial
family `H(a, j, W) = 0` (lines 994–998 and 1057–1067), affine-curve and
finitely-generated-domain extensions (Theorem 1.3(2)–(3), Theorem 5.2,
Corollary 5.3), Theorems 1.1, 1.2, 1.4, 1.5, Appendices A–B (motivic/Tannakian
period torsors, CM-period factorizations, period-ring dichotomy, and field
Hilbert's tenth problem), and the 18 separate declarations in `PeriodFieldH10`
(`11` unconditional engines, `2` non-vacuity consistency witnesses, and `5`
conditional headline theorem reductions) remain outside this comparison.
-/

@[expose] public section

namespace TwoPell

universe u

/-- Uniform Exponent-4 Laurent Two-Pell Theorem (Theorem 1.3(1) and Theorem 5.1,
eqs. (5.1)–(5.2) and (5.7)): for every characteristic-zero integral domain `R`
and `a : R` such that every finite subset containing `a` lies in a unital
subring embedding into `LaurentPolynomial K` (`K` algebraically closed of
characteristic zero) with `a` nonconstant:
1. `I_{a,4}` defines `ℤ` single-fold inside `R` (unique 8-tuple witness per
   integer, no solutions outside `ℤ`);
2. `N_{a,4}` defines `ℕ` single-fold inside `R` (unique witness tuple per
   natural number, no solutions outside `ℕ`);
3. `a ^ 8 - 1` is not a square in `FractionRing R`, so
   `u ^ 2 - (a ^ 8 - 1) * v ^ 2 = 0 ↔ u = 0 ∧ v = 0` for all `u, v : R`. -/
theorem laurent_two_pell_single_fold_Z_and_N :
    ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] (a : R),
      (∀ S : Finset R, a ∈ S →
        ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
          (A : Subring R) (φ : A →+* LaurentPolynomial K) (ha : a ∈ A),
          (∀ x ∈ S, x ∈ A) ∧
          Function.Injective φ ∧
          ∀ c : K, φ ⟨a, ha⟩ ≠ LaurentPolynomial.C c) →
      let pellSingle : R → R → R × R × R × R → Prop := fun c n w =>
        w.1 ^ 2 - (c ^ 8 - 1) * w.2.1 ^ 2 = 1 ∧
        w.1 - 1 = (c ^ 4 - 1) * w.2.2.1 ∧
        c ^ 4 * w.1 * w.2.1 - n = (c ^ 8 - 1) * w.2.2.2
      let pellInt : R → (R × R × R × R) × (R × R × R × R) → Prop := fun n w =>
        pellSingle a n w.1 ∧ pellSingle (a + n) n w.2
      let pellNat : R →
          ((R × R × R × R) × (R × R × R × R)) ×
          R ×
          ((R × R × R × R) × (R × R × R × R)) ×
          R → Prop := fun n w =>
        pellInt n w.1 ∧
        pellInt w.2.1 w.2.2.1 ∧
        4 * w.1.1.1 + 3 * w.1.1.2.1 - 4 * w.2.1 = (4 * a ^ 4 - 5) * w.2.2.2
      ((∀ k : ℤ, ∃! w, pellInt (k : R) w) ∧
       (∀ n : R, (∃ w, pellInt n w) → ∃ k : ℤ, n = (k : R))) ∧
      ((∀ k : ℕ, ∃! w, pellNat (k : R) w) ∧
       (∀ n : R, (∃ w, pellNat n w) → ∃ k : ℕ, n = (k : R))) ∧
      (¬ IsSquare (algebraMap R (FractionRing R) (a ^ 8 - 1)) ∧
       ∀ u v : R, u ^ 2 - (a ^ 8 - 1) * v ^ 2 = 0 ↔ u = 0 ∧ v = 0) := by
  sorry

end TwoPell

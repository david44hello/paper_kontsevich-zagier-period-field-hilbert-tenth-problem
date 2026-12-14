-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PeriodFieldH10.Laurent.TwoPellConverse

/-! # Uniform exponent-4 Laurent two-Pell single-fold definability of `ℤ` and `ℕ`

This formalization proves `TwoPell.laurent_two_pell_single_fold_Z_and_N`,
capturing the unconditional pure-algebraic heart of Theorem 1.3(1) (line 338)
and Theorem 5.1 (lines 993–1009, proof lines 1011–1055 and eq. (5.7) lines
1063–1067; public `v1.08` TeX `P_125A_v1.08.tex` at `main` / `v1.08` commit
`6257b4e876e8dcdc6a1ea130e1d4eb1bb9d08620`, 1,334 lines) of *Kontsevich–Zagier's
(2001) Period Field Is Purely Transcendental and Pinpoints Where Hilbert's Tenth
Problem Breaks*.

The compared statement uses only Mathlib definitions, zero custom definitions,
zero custom interface structures, and zero custom axioms. The proof privately
imports only the unconditional pure-Mathlib Laurent engine
`PeriodFieldH10.Laurent.TwoPellConverse` (which depends solely on
`PeriodFieldH10.Defs.Core`, `PeriodFieldH10.Laurent.PellForward`,
`PeriodFieldH10.Laurent.WidthAndNonsquare`, and
`PeriodFieldH10.Laurent.Chebyshev`, with zero imports of `Inputs.lean` or any
conditional module).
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
  intro R _ _ _ a hEmb
  have hEmb' : PeriodFieldH10.LaurentEmbeddable R a := by
    intro S haS
    obtain ⟨K, hF, hCZ, hAC, A, φ, haA, hSA, hφ_inj, hφ_nc⟩ := hEmb S haS
    exact ⟨K, hF, hCZ, hAC, A, φ, haA, hSA, hφ_inj, hφ_nc⟩
  obtain ⟨⟨hIntEx, hIntConv⟩, ⟨hNatEx, hNatConv⟩, hNonsq⟩ :=
    PeriodFieldH10.thm_laurent_two_pell_single_fold_Z_and_N a hEmb'
  dsimp only
  let toIntW : (R × R × R × R) × (R × R × R × R) → PeriodFieldH10.PellIntWitness R :=
    fun w => ⟨w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2⟩
  let fromIntW : PeriodFieldH10.PellIntWitness R → (R × R × R × R) × (R × R × R × R) :=
    fun w => ((w.X1, w.Y1, w.H1, w.J1), (w.X2, w.Y2, w.H2, w.J2))
  have hIntLR : ∀ w, fromIntW (toIntW w) = w := by
    rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl
  have hIntRL : ∀ w, toIntW (fromIntW w) = w := by
    intro w; cases w; rfl
  let toNatW :
      ((R × R × R × R) × (R × R × R × R)) ×
      R ×
      ((R × R × R × R) × (R × R × R × R)) ×
      R → PeriodFieldH10.PellNatWitness R :=
    fun w => ⟨toIntW w.1, w.2.1, toIntW w.2.2.1, w.2.2.2⟩
  let fromNatW :
      PeriodFieldH10.PellNatWitness R →
      ((R × R × R × R) × (R × R × R × R)) ×
      R ×
      ((R × R × R × R) × (R × R × R × R)) ×
      R :=
    fun w => (fromIntW w.wn, w.m, fromIntW w.wm, w.Z)
  have hNatLR : ∀ w, fromNatW (toNatW w) = w := by
    rintro ⟨⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩, _, ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩, _⟩; rfl
  have hNatRL : ∀ w, toNatW (fromNatW w) = w := by
    intro w; cases w with
    | mk wn m wm Z => cases wn; cases wm; rfl
  have hSingleIff : ∀ (c n : R) (w : R × R × R × R),
      PeriodFieldH10.PellSingleEq 4 c n w.1 w.2.1 w.2.2.1 w.2.2.2 ↔
      (w.1 ^ 2 - (c ^ 8 - 1) * w.2.1 ^ 2 = 1 ∧
       w.1 - 1 = (c ^ 4 - 1) * w.2.2.1 ∧
       c ^ 4 * w.1 * w.2.1 - n = (c ^ 8 - 1) * w.2.2.2) := by
    intro c n w
    have hpow : (c ^ 4) ^ 2 = c ^ 8 := by ring
    simp only [PeriodFieldH10.PellSingleEq, hpow]
  have hIntIff : ∀ (n : R) (w : (R × R × R × R) × (R × R × R × R)),
      PeriodFieldH10.PellIntSystem 4 a n (toIntW w) ↔
      ((w.1.1 ^ 2 - (a ^ 8 - 1) * w.1.2.1 ^ 2 = 1 ∧
        w.1.1 - 1 = (a ^ 4 - 1) * w.1.2.2.1 ∧
        a ^ 4 * w.1.1 * w.1.2.1 - n = (a ^ 8 - 1) * w.1.2.2.2) ∧
       (w.2.1 ^ 2 - ((a + n) ^ 8 - 1) * w.2.2.1 ^ 2 = 1 ∧
        w.2.1 - 1 = ((a + n) ^ 4 - 1) * w.2.2.2.1 ∧
        (a + n) ^ 4 * w.2.1 * w.2.2.1 - n = ((a + n) ^ 8 - 1) * w.2.2.2.2)) := by
    intro n w
    exact and_congr (hSingleIff a n w.1) (hSingleIff (a + n) n w.2)
  have hNatIff : ∀ (n : R) (w :
      ((R × R × R × R) × (R × R × R × R)) ×
      R ×
      ((R × R × R × R) × (R × R × R × R)) ×
      R),
      PeriodFieldH10.PellNatSystem 4 a n (toNatW w) ↔
      (((w.1.1.1 ^ 2 - (a ^ 8 - 1) * w.1.1.2.1 ^ 2 = 1 ∧
         w.1.1.1 - 1 = (a ^ 4 - 1) * w.1.1.2.2.1 ∧
         a ^ 4 * w.1.1.1 * w.1.1.2.1 - n = (a ^ 8 - 1) * w.1.1.2.2.2) ∧
        (w.1.2.1 ^ 2 - ((a + n) ^ 8 - 1) * w.1.2.2.1 ^ 2 = 1 ∧
         w.1.2.1 - 1 = ((a + n) ^ 4 - 1) * w.1.2.2.2.1 ∧
         (a + n) ^ 4 * w.1.2.1 * w.1.2.2.1 - n = ((a + n) ^ 8 - 1) * w.1.2.2.2.2)) ∧
       ((w.2.2.1.1.1 ^ 2 - (a ^ 8 - 1) * w.2.2.1.1.2.1 ^ 2 = 1 ∧
         w.2.2.1.1.1 - 1 = (a ^ 4 - 1) * w.2.2.1.1.2.2.1 ∧
         a ^ 4 * w.2.2.1.1.1 * w.2.2.1.1.2.1 - w.2.1 = (a ^ 8 - 1) * w.2.2.1.1.2.2.2) ∧
        (w.2.2.1.2.1 ^ 2 - ((a + w.2.1) ^ 8 - 1) * w.2.2.1.2.2.1 ^ 2 = 1 ∧
         w.2.2.1.2.1 - 1 = ((a + w.2.1) ^ 4 - 1) * w.2.2.1.2.2.2.1 ∧
         (a + w.2.1) ^ 4 * w.2.2.1.2.1 * w.2.2.1.2.2.1 - w.2.1 =
           ((a + w.2.1) ^ 8 - 1) * w.2.2.1.2.2.2.2)) ∧
       4 * w.1.1.1 + 3 * w.1.1.2.1 - 4 * w.2.1 = (4 * a ^ 4 - 5) * w.2.2.2) := by
    intro n w
    exact and_congr (hIntIff n w.1) (and_congr (hIntIff w.2.1 w.2.2.1) Iff.rfl)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hNonsq, ?_⟩
  · intro k
    obtain ⟨w, hw, huniq⟩ := hIntEx k
    refine ⟨fromIntW w, (hIntIff (k : R) (fromIntW w)).mp (by rwa [hIntRL]), ?_⟩
    intro y hy
    have hy' : toIntW y = w := huniq (toIntW y) ((hIntIff (k : R) y).mpr hy)
    rw [← hIntLR y, hy']
  · rintro n ⟨w, hw⟩
    exact hIntConv n ⟨toIntW w, (hIntIff n w).mpr hw⟩
  · intro k
    obtain ⟨w, hw, huniq⟩ := hNatEx k
    refine ⟨fromNatW w, (hNatIff (k : R) (fromNatW w)).mp (by rwa [hNatRL]), ?_⟩
    intro y hy
    have hy' : toNatW y = w := huniq (toNatW y) ((hNatIff (k : R) y).mpr hy)
    rw [← hNatLR y, hy']
  · rintro n ⟨w, hw⟩
    exact hNatConv n ⟨toNatW w, (hNatIff n w).mpr hw⟩
  · intro u v
    constructor
    · intro h
      have hv0 : v = 0 := by
        by_contra hvne
        apply hNonsq
        let ι := algebraMap R (FractionRing R)
        have hι_inj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
        have hιv : ι v ≠ 0 := fun h0 => hvne (hι_inj (by rw [h0, map_zero]))
        refine ⟨ι u / ι v, ?_⟩
        have hsq : (ι u) ^ 2 = ι (a ^ 8 - 1) * (ι v) ^ 2 := by
          have h1 : u ^ 2 = (a ^ 8 - 1) * v ^ 2 := sub_eq_zero.mp h
          have h2 := congrArg ι h1
          simpa [map_pow, map_mul] using h2
        field_simp [hιv]
        exact hsq.symm
      have hu0 : u = 0 := by
        have h1 : u ^ 2 = 0 := by rw [hv0] at h; simpa using h
        exact eq_zero_of_pow_eq_zero h1
      exact ⟨hu0, hv0⟩
    · rintro ⟨rfl, rfl⟩
      ring

end TwoPell

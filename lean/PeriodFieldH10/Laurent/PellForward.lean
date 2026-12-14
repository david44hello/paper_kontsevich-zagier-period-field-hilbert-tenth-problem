/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Forward Pell Polynomial Witnesses in `ℤ[b]` (Section 5.1)

Unconditional pure-Mathlib construction and verification of the explicit integer-polynomial
Pell witnesses `X_n, Y_n, H_{0,n}, J_n, Z_n ∈ ℤ[b]` satisfying:
1. `X_n^2 - (b^2 - 1) Y_n^2 = 1`,
2. `X_n - 1 = (b - 1) H_{0,n}`,
3. `b X_n Y_n - n = (b^2 - 1) J_n`,
4. `4 X_n + 3 Y_n - 4 · 2^n = (4 b - 5) Z_n` for all `n : ℕ`,
5. exact evaluation at `(b, w) = (5/4, 3/4)` over `ℚ` for all `n : ℤ`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open Polynomial

/-- Exact Pell norm identity for nonnegative indices. -/
theorem pellPairNat_norm (n : ℕ) :
    (pellPairNat n).1 ^ 2 - (X ^ 2 - 1) * (pellPairNat n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [pellPairNat]
  | succ n ih =>
    simp only [pellPairNat]
    linear_combination ih

/-- Exact Pell norm identity for all `n : ℤ`. -/
theorem pellX_sq_sub_pellY_sq (n : ℤ) :
    pellX n ^ 2 - (X ^ 2 - 1) * pellY n ^ 2 = 1 := by
  cases n with
  | ofNat n => exact pellPairNat_norm n
  | negSucc n =>
    simp only [pellX, pellY, neg_sq]
    exact pellPairNat_norm (n + 1)

/-- Explicit quotient polynomial `H_{0,n} ∈ ℤ[X]` with `(pellPairNat n).1 - 1 = (X - 1) * H_{0,n}`. -/
noncomputable def pellH0Nat : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
      let p := pellPairNat n
      X * pellH0Nat n + (X + 1) * p.2 + 1

theorem pellPairNat_sub_one_eq (n : ℕ) :
    (pellPairNat n).1 - 1 = (X - 1) * pellH0Nat n := by
  induction n with
  | zero => simp [pellPairNat, pellH0Nat]
  | succ n ih =>
    simp only [pellPairNat, pellH0Nat]
    linear_combination X * ih

/-- Explicit quotient polynomial `H_{0,n} ∈ ℤ[X]` for all `n : ℤ`. -/
noncomputable def pellH0 : ℤ → Polynomial ℤ
  | Int.ofNat n => pellH0Nat n
  | Int.negSucc n => pellH0Nat (n + 1)

theorem pellX_sub_one_eq (n : ℤ) :
    pellX n - 1 = (X - 1) * pellH0 n := by
  cases n with
  | ofNat n => exact pellPairNat_sub_one_eq n
  | negSucc n => exact pellPairNat_sub_one_eq (n + 1)

/-- Explicit quotient polynomial `J_n ∈ ℤ[X]` with `X * X_n * Y_n - n = (X^2 - 1) * J_n` for `n : ℕ`. -/
noncomputable def pellJNat : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
      let p := pellPairNat n
      pellJNat n + 1 + 2 * X ^ 2 * p.2 ^ 2 + 2 * X * p.1 * p.2

theorem pellPairNat_mod_D_eq (n : ℕ) :
    X * (pellPairNat n).1 * (pellPairNat n).2 - (n : Polynomial ℤ) =
      (X ^ 2 - 1) * pellJNat n := by
  induction n with
  | zero => simp [pellPairNat, pellJNat]
  | succ n ih =>
    have hnorm := pellPairNat_norm n
    simp only [pellPairNat, pellJNat, Nat.cast_add, Nat.cast_one]
    linear_combination ih + X ^ 2 * hnorm

/-- Explicit quotient polynomial `J_n ∈ ℤ[X]` for all `n : ℤ`. -/
noncomputable def pellJ : ℤ → Polynomial ℤ
  | Int.ofNat n => pellJNat n
  | Int.negSucc n => -pellJNat (n + 1)

theorem pellXY_sub_n_eq (n : ℤ) :
    X * pellX n * pellY n - (n : Polynomial ℤ) = (X ^ 2 - 1) * pellJ n := by
  cases n with
  | ofNat n =>
    simpa [pellX, pellY, pellJ] using pellPairNat_mod_D_eq n
  | negSucc n =>
    have h := pellPairNat_mod_D_eq (n + 1)
    simp only [pellX, pellY, pellJ, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h ⊢
    linear_combination -h

/-- Explicit quotient polynomial `Z_n ∈ ℤ[X]` satisfying
`4 * X_n + 3 * Y_n - 4 * 2^n = (4 * X - 5) * Z_n` in `ℤ[X]` for all `n : ℕ`. -/
noncomputable def pellZNat : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
      let p := pellPairNat n
      p.1 + (X + 2) * p.2 + 2 * pellZNat n

theorem pellPairNat_four_five_eq (n : ℕ) :
    4 * (pellPairNat n).1 + 3 * (pellPairNat n).2 - 4 * ((2 ^ n : ℕ) : Polynomial ℤ) =
      (4 * X - 5) * pellZNat n := by
  induction n with
  | zero => simp [pellPairNat, pellZNat]
  | succ n ih =>
    simp only [pellPairNat, pellZNat, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination 2 * ih

/-- Evaluation of `pellX n` and `pellY n` at `1`. -/
theorem pellX_eval_one (n : ℤ) : (pellX n).eval 1 = 1 := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (pellX_sub_one_eq n)
  simp at h
  linarith

/-- Evaluation of `4 X_n + 3 Y_n` at `5/4` over `ℚ` equals `4 * 2^n` for every `n : ℤ`. -/
theorem pellPairNat_eval_five_fourths (n : ℕ) :
    (Polynomial.aeval (5 / 4 : ℚ) (pellPairNat n).1 +
      (3 / 4 : ℚ) * Polynomial.aeval (5 / 4 : ℚ) (pellPairNat n).2 = (2 : ℚ) ^ n) ∧
    (Polynomial.aeval (5 / 4 : ℚ) (pellPairNat n).1 -
      (3 / 4 : ℚ) * Polynomial.aeval (5 / 4 : ℚ) (pellPairNat n).2 = ((2 : ℚ) ^ n)⁻¹) := by
  induction n with
  | zero => simp [pellPairNat]
  | succ n ih =>
    simp only [pellPairNat, map_add, map_mul, map_sub, map_pow, map_one, aeval_X, pow_succ]
    constructor
    · linear_combination 2 * ih.1
    · rw [mul_inv]
      linear_combination (2 : ℚ)⁻¹ * ih.2

theorem pell_eval_five_fourths_int (n : ℤ) :
    4 * Polynomial.aeval (5 / 4 : ℚ) (pellX n) +
      3 * Polynomial.aeval (5 / 4 : ℚ) (pellY n) = 4 * (2 : ℚ) ^ n := by
  cases n with
  | ofNat n =>
    have h := (pellPairNat_eval_five_fourths n).1
    simp only [pellX, pellY, Int.ofNat_eq_natCast, zpow_natCast]
    linear_combination 4 * h
  | negSucc n =>
    have h := (pellPairNat_eval_five_fourths (n + 1)).2
    simp only [pellX, pellY, map_neg, zpow_negSucc]
    linear_combination 4 * h

/-- Explicit polynomial witness evaluation for `PellSingleEq M c (k : R)` in any commutative ring `R`. -/
theorem pellSingleEq_forward {R : Type*} [CommRing R] (M : ℕ) (c : R) (k : ℤ) :
    PellSingleEq M c (k : R)
      (Polynomial.aeval (c ^ M) (pellX k))
      (Polynomial.aeval (c ^ M) (pellY k))
      (Polynomial.aeval (c ^ M) (pellH0 k))
      (Polynomial.aeval (c ^ M) (pellJ k)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (Polynomial.aeval (c ^ M)) (pellX_sq_sub_pellY_sq k)
    simpa [map_sub, map_mul, map_pow, map_one] using h
  · have h := congrArg (Polynomial.aeval (c ^ M)) (pellX_sub_one_eq k)
    simpa [map_sub, map_mul, map_one] using h
  · have h := congrArg (Polynomial.aeval (c ^ M)) (pellXY_sub_n_eq k)
    simpa [map_sub, map_mul, map_pow, map_one, map_intCast] using h

/-- Canonical forward witness for `PellIntSystem M a (k : R)` in `ℤ[a]`. -/
noncomputable def pellIntWitnessOf {R : Type*} [CommRing R] (M : ℕ) (a : R) (k : ℤ) :
    PellIntWitness R where
  X1 := Polynomial.aeval (a ^ M) (pellX k)
  Y1 := Polynomial.aeval (a ^ M) (pellY k)
  H1 := Polynomial.aeval (a ^ M) (pellH0 k)
  J1 := Polynomial.aeval (a ^ M) (pellJ k)
  X2 := Polynomial.aeval ((a + (k : R)) ^ M) (pellX k)
  Y2 := Polynomial.aeval ((a + (k : R)) ^ M) (pellY k)
  H2 := Polynomial.aeval ((a + (k : R)) ^ M) (pellH0 k)
  J2 := Polynomial.aeval ((a + (k : R)) ^ M) (pellJ k)

theorem pellIntSystem_forward {R : Type*} [CommRing R] (M : ℕ) (a : R) (k : ℤ) :
    PellIntSystem M a (k : R) (pellIntWitnessOf M a k) :=
  ⟨pellSingleEq_forward M a k, pellSingleEq_forward M (a + (k : R)) k⟩

/-- Canonical forward witness for `PellNatSystem M a (k : R)` in `ℤ[a]`. -/
noncomputable def pellNatWitnessOf {R : Type*} [CommRing R] (M : ℕ) (a : R) (k : ℕ) :
    PellNatWitness R where
  wn := pellIntWitnessOf M a (k : ℤ)
  m := ((2 ^ k : ℕ) : R)
  wm := pellIntWitnessOf M a ((2 ^ k : ℕ) : ℤ)
  Z := Polynomial.aeval (a ^ M) (pellZNat k)

theorem pellNatSystem_forward {R : Type*} [CommRing R] (M : ℕ) (a : R) (k : ℕ) :
    PellNatSystem M a (k : R) (pellNatWitnessOf M a k) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pellNatWitnessOf] using pellIntSystem_forward M a (k : ℤ)
  · simpa [pellNatWitnessOf] using pellIntSystem_forward M a ((2 ^ k : ℕ) : ℤ)
  · have h := congrArg (Polynomial.aeval (a ^ M)) (pellPairNat_four_five_eq k)
    simpa [pellNatWitnessOf, pellIntWitnessOf, pellX, pellY, map_add, map_sub, map_mul,
      map_ofNat, map_natCast] using h

/-- Addition law for `pellPairNat` (used in polynomial Pell descent and Laurent converse). -/
theorem pellPairNat_add (m n : ℕ) :
    (pellPairNat (m + n)).1 =
      (pellPairNat m).1 * (pellPairNat n).1 + (X ^ 2 - 1) * (pellPairNat m).2 * (pellPairNat n).2 ∧
    (pellPairNat (m + n)).2 =
      (pellPairNat m).1 * (pellPairNat n).2 + (pellPairNat m).2 * (pellPairNat n).1 := by
  induction n with
  | zero => simp [pellPairNat]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [pellPairNat, ih.1, ih.2]
    constructor <;> ring

/-- Section 5.1 forward Pell polynomial witnesses theorem (`CLAIM_MAP.tsv` declaration 1). -/
theorem pell_forward_polynomial_witnesses :
    (∀ n : ℤ, pellX n ^ 2 - (Polynomial.X ^ 2 - 1) * pellY n ^ 2 = 1) ∧
    (∀ n : ℤ, (Polynomial.X - 1) ∣ (pellX n - 1)) ∧
    (∀ n : ℤ, (Polynomial.X ^ 2 - 1) ∣ (Polynomial.X * pellX n * pellY n - (n : Polynomial ℤ))) ∧
    (∀ n : ℕ, (4 * Polynomial.X - 5) ∣
      (4 * pellX (n : ℤ) + 3 * pellY (n : ℤ) - 4 * ((2 ^ n : ℕ) : Polynomial ℤ))) ∧
    (∀ {R : Type u} [CommRing R] (M : ℕ) (a : R) (k : ℤ),
      ∃ w : PellIntWitness R, PellIntSystem M a (k : R) w) ∧
    (∀ {R : Type u} [CommRing R] (M : ℕ) (a : R) (k : ℕ),
      ∃ w : PellNatWitness R, PellNatSystem M a (k : R) w) := by
  refine ⟨pellX_sq_sub_pellY_sq, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨pellH0 n, pellX_sub_one_eq n⟩
  · intro n
    exact ⟨pellJ n, pellXY_sub_n_eq n⟩
  · intro n
    exact ⟨pellZNat n, pellPairNat_four_five_eq n⟩
  · intro R _ M a k
    exact ⟨pellIntWitnessOf M a k, pellIntSystem_forward M a k⟩
  · intro R _ M a k
    exact ⟨pellNatWitnessOf M a k, pellNatSystem_forward M a k⟩

end PeriodFieldH10

/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith

/-!
# Single-Fold Signed Encoding, Nonsquare Conjunction, and Sharp Quantitative Thresholds

Unconditional pure-Mathlib proofs of the algebraic encoding and arithmetic threshold lemmas
underlying the uniform single-fold two-Pell theorems over Laurent rings, punctured affine
curves, and finite complex adjunctions:
- unique signed decomposition `x = p - q` with `p * q = 0` in `ℕ × ℕ`;
- nonsquare conjunction `combinePolys D ps = 0 ↔ ∀ p ∈ ps, p = 0`;
- exact sharpness of `M = 4` (`M + 2 < 2 M - 1 ↔ 4 ≤ M`);
- punctured-curve canonical-divisor and Chebyshev multiplicity inequalities for `M > 2 s + 2 g`;
- finite-adjunction Riemann--Hurwitz bound `M(z) = 3 n B + 3 > 2 s + 2 g`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open scoped BigOperators

private lemma combinePolys_eq_zero_iff {R : Type u} [CommRing R] [IsDomain R] {σ : Type u}
    (D : MvPolynomial σ ℤ) (v : σ → R)
    (hD : ¬ IsSquare (algebraMap R (FractionRing R) (MvPolynomial.aeval v D))) :
    ∀ ps : List (MvPolynomial σ ℤ),
      MvPolynomial.aeval v (combinePolys D ps) = 0 ↔ ∀ p ∈ ps, MvPolynomial.aeval v p = 0 := by
  intro ps
  induction ps with
  | nil =>
    simp [combinePolys]
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp [combinePolys]
    | cons q tl =>
      simp only [combinePolys, map_sub, map_pow, map_mul, List.mem_cons, forall_eq_or_imp]
      have ih' : MvPolynomial.aeval v (combinePolys D (q :: tl)) = 0 ↔
          MvPolynomial.aeval v q = 0 ∧ ∀ r ∈ tl, MvPolynomial.aeval v r = 0 := by
        simpa [List.mem_cons, forall_eq_or_imp] using ih
      constructor
      · intro hcomb
        set u : R := MvPolynomial.aeval v p
        set d : R := MvPolynomial.aeval v D
        set w : R := MvPolynomial.aeval v (combinePolys D (q :: tl))
        have hw0 : w = 0 := by
          by_contra hwne
          apply hD
          let ι := algebraMap R (FractionRing R)
          have hι_inj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
          have hιw : ι w ≠ 0 := fun h0 => hwne (hι_inj (by rw [h0, map_zero]))
          refine ⟨ι u / ι w, ?_⟩
          have hsq : (ι u) ^ 2 = ι d * (ι w) ^ 2 := by
            have h1 : u ^ 2 = d * w ^ 2 := sub_eq_zero.mp hcomb
            have h2 := congrArg ι h1
            simpa [map_pow, map_mul] using h2
          field_simp [hιw]
          exact hsq.symm
        have hu0 : u = 0 := by
          have h1 : u ^ 2 = 0 := by rw [hw0] at hcomb; simpa using hcomb
          exact eq_zero_of_pow_eq_zero h1
        exact ⟨hu0, (ih'.mp hw0).1, (ih'.mp hw0).2⟩
      · rintro ⟨hp0, hq0, htl0⟩
        have hw0 : MvPolynomial.aeval v (combinePolys D (q :: tl)) = 0 :=
          ih'.mpr ⟨hq0, htl0⟩
        rw [hp0, hw0]
        ring

/-- Sections 5.1--5.2 and Appendix A (Single-fold signed integer encoding, nonsquare equation
conjunction, and sharp quantitative thresholds). -/
theorem single_fold_int_encoding_and_nonsquare_conjunction :
    (∀ x : ℤ, ∃! pq : ℕ × ℕ, (pq.1 : ℤ) - (pq.2 : ℤ) = x ∧ pq.1 * pq.2 = 0) ∧
    (∀ {R : Type u} [CommRing R] [IsDomain R] {σ : Type u}
      (D : MvPolynomial σ ℤ) (ps : List (MvPolynomial σ ℤ)) (v : σ → R),
      ¬ IsSquare (algebraMap R (FractionRing R) (MvPolynomial.aeval v D)) →
      (MvPolynomial.aeval v (combinePolys D ps) = 0 ↔ ∀ p ∈ ps, MvPolynomial.aeval v p = 0)) ∧
    (∀ M : ℕ, 1 ≤ M → (M + 2 < 2 * M - 1 ↔ 4 ≤ M)) ∧
    (∀ s g M d : ℕ, 1 ≤ s → 1 ≤ d → 2 * s + 2 * g < M →
      ((M : ℤ) + 2) * d + s + 2 * g - 2 < (2 * (M : ℤ) - s) * d) ∧
    (∀ s g M q : ℕ, 2 * s + 2 * g < M → 2 ≤ q → s * q < 2 * (q - 1) * M) ∧
    (∀ m n B s g : ℕ, 1 ≤ m → m ≤ n → 2 ≤ B → s ≤ m * B →
      2 * (g : ℤ) - 2 ≤ -2 * (m : ℤ) + (m : ℤ) * (B : ℤ) →
      2 * s + 2 * g < 3 * n * B + 3 ∧ 4 ≤ 3 * n * B + 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : 0 ≤ x
    · refine ⟨(x.toNat, 0), ⟨by omega, by simp⟩, ?_⟩
      rintro ⟨p, q⟩ ⟨hsub, hmul⟩
      rcases mul_eq_zero.mp hmul with rfl | rfl
      · ext <;> omega
      · ext <;> omega
    · refine ⟨(0, (-x).toNat), ⟨by omega, by simp⟩, ?_⟩
      rintro ⟨p, q⟩ ⟨hsub, hmul⟩
      rcases mul_eq_zero.mp hmul with rfl | rfl
      · ext <;> omega
      · ext <;> omega
  · intro R _ _ σ D ps v hD
    exact combinePolys_eq_zero_iff D v hD ps
  · intro M hM
    omega
  · intro s g M d hs hd hM
    have hsZ : (1 : ℤ) ≤ s := by exact_mod_cast hs
    have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have hMZ : 2 * (s : ℤ) + 2 * (g : ℤ) < (M : ℤ) := by exact_mod_cast hM
    have hgap : (s : ℤ) + 2 * (g : ℤ) - 1 ≤ (M : ℤ) - (s : ℤ) - 2 := by omega
    have hpos : (0 : ℤ) ≤ (M : ℤ) - (s : ℤ) - 2 := by omega
    nlinarith
  · intro s g M q hM hq
    have hq2 : q ≤ 2 * (q - 1) := by omega
    have hMpos : 1 ≤ M := by omega
    have hlt : s * q < M * q := by
      have : s < M := by omega
      exact Nat.mul_lt_mul_of_pos_right this (by omega)
    have hle : M * q ≤ M * (2 * (q - 1)) := Nat.mul_le_mul_left M hq2
    calc s * q < M * q := hlt
      _ ≤ M * (2 * (q - 1)) := hle
      _ = 2 * (q - 1) * M := by ring
  · intro m n B s g hm hmn hB hs hg
    have hmB : m * B ≤ n * B := Nat.mul_le_mul_right B hmn
    have h1 : 2 * (s : ℤ) ≤ 2 * ((m : ℤ) * (B : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left 2 hs
    have h2 : 2 * (s : ℤ) + 2 * (g : ℤ) ≤ 3 * ((m : ℤ) * (B : ℤ)) - 2 * (m : ℤ) + 2 := by linarith
    have h3 : (3 * ((m : ℤ) * (B : ℤ)) : ℤ) ≤ 3 * ((n : ℤ) * (B : ℤ)) := by
      exact_mod_cast Nat.mul_le_mul_left 3 hmB
    have h4 : 2 * (s : ℤ) + 2 * (g : ℤ) < 3 * (n : ℤ) * (B : ℤ) + 3 := by
      have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      linarith
    refine ⟨by exact_mod_cast h4, ?_⟩
    have hn1 : 1 ≤ n := le_trans hm hmn
    nlinarith

end PeriodFieldH10

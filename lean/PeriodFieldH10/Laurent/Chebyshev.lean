/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Laurent.WidthAndNonsquare
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Chebyshev Separability and Exclusion of `q ≥ 2` Laurent Solutions (Sections 5.1--5.2)

Unconditional pure-Mathlib proofs of:
1. Recurrence identities `T_{q+1} = X T_q + (X^2 - 1) U_{q-1}`, `U_q = T_q + X U_{q-1}`,
   `T_q^2 - 1 = (X^2 - 1) U_{q-1}^2`, `T'_q = q U_{q-1}`, and
   `(X^2 - 1) U'_{q-1} = q T_q - X U_{q-1}`.
2. Separability of `U_{q-1}` over any characteristic-zero field `K`.
3. Complete exclusion of `q ≥ 2` Laurent-polynomial solutions to `T_q(f) = ± c^4` and
   `ℓ * U_{q-1}(f) = ± 1` over `IsAlgClosed K`, `CharZero K`.
4. Algebraic power formula for `(f + w ℓ)^q = T_q(f) + w ℓ U_{q-1}(f)` when `f^2 - D ℓ^2 = 1`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open LaurentPolynomial

/-! ### 1. Fundamental Chebyshev Identities in `ℤ[X]` -/

theorem chebT_succ_and_chebU_succ (k : ℕ) :
    chebT (k + 2) = Polynomial.X * chebT (k + 1) + (Polynomial.X ^ 2 - 1) * chebU k ∧
    chebU (k + 1) = chebT (k + 1) + Polynomial.X * chebU k := by
  induction k with
  | zero =>
    simp only [chebT, chebU]
    constructor <;> ring
  | succ m ih =>
    have hT2 : chebT (m + 3) = 2 * Polynomial.X * chebT (m + 2) - chebT (m + 1) := rfl
    have hU2 : chebU (m + 2) = 2 * Polynomial.X * chebU (m + 1) - chebU m := rfl
    constructor
    · rw [hT2]
      linear_combination Polynomial.X * ih.1 - (Polynomial.X ^ 2 - 1) * ih.2
    · rw [hU2]
      linear_combination -ih.1 + Polynomial.X * ih.2

theorem chebT_sq_sub_one (q : ℕ) (hq : 1 ≤ q) :
    chebT q ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * chebU (q - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  induction k with
  | zero =>
    simp [chebT, chebU]
  | succ k ih =>
    have hrec := chebT_succ_and_chebU_succ k
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [hrec.1, hrec.2]
    linear_combination ih

theorem cheb_deriv_identities (q : ℕ) (hq : 1 ≤ q) :
    Polynomial.derivative (chebT q) = (q : Polynomial ℤ) * chebU (q - 1) ∧
    (Polynomial.X ^ 2 - 1) * Polynomial.derivative (chebU (q - 1)) =
      (q : Polynomial ℤ) * chebT q - Polynomial.X * chebU (q - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  induction k with
  | zero =>
    simp [chebT, chebU]
  | succ k ih =>
    have hrec := chebT_succ_and_chebU_succ k
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hT' : Polynomial.derivative (chebT (k + 2)) =
        ((k + 2 : ℕ) : Polynomial ℤ) * chebU (k + 1) := by
      have hd := congrArg Polynomial.derivative hrec.1
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_one,
        sub_zero] at hd
      rw [hd, ih.1, ih.2, hrec.2]
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
      push_cast
      ring
    refine ⟨hT', ?_⟩
    have hd2 := congrArg Polynomial.derivative hrec.2
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      one_mul] at hd2
    rw [show ((k + 1 + 1 : ℕ) : Polynomial ℤ) = ((k + 1 : ℕ) : Polynomial ℤ) + 1 by push_cast; ring]
    linear_combination (Polynomial.X ^ 2 - 1) * hd2 + (Polynomial.X ^ 2 - 1) * ih.1 +
      Polynomial.X * ih.2 - (((k + 1 : ℕ) : Polynomial ℤ) + 1) * hrec.1 + Polynomial.X * hrec.2

theorem chebU_natDegree (m : ℕ) :
    (chebU m).natDegree = m ∧ (chebU m).leadingCoeff = 2 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebU]
    | 1 =>
      have h : chebU 1 = Polynomial.C 2 * Polynomial.X := by simp [chebU]
      rw [h, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X]
      simp
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hne : chebU (k + 1) ≠ 0 := by
        intro hz
        have := ih1.2
        rw [hz, Polynomial.leadingCoeff_zero] at this
        exact pow_ne_zero (k + 1) (by norm_num) this.symm
      have h2X_eq : 2 * Polynomial.X * chebU (k + 1) =
          Polynomial.C 2 * (Polynomial.X * chebU (k + 1)) := by
        rw [map_ofNat]; ring
      have h2X : (2 * Polynomial.X * chebU (k + 1)).natDegree = k + 2 := by
        rw [h2X_eq, Polynomial.natDegree_C_mul (by norm_num),
          Polynomial.natDegree_X_mul hne, ih1.1]
      have hlt : (chebU k).natDegree < (2 * Polynomial.X * chebU (k + 1)).natDegree := by
        rw [h2X, ih0.1]; omega
      simp only [chebU]
      constructor
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h2X]
      · rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
          h2X_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, ih1.2]
        ring

/-- Separability of `U_{q-1}` in any characteristic-zero field `K`. -/
theorem chebU_separable_charZero {K : Type*} [Field K] [CharZero K]
    (q : ℕ) (hq : 1 ≤ q) (α : K) (hroot : Polynomial.aeval α (chebU (q - 1)) = 0) :
    Polynomial.aeval α (Polynomial.derivative (chebU (q - 1))) ≠ 0 := by
  intro hderiv
  have h1 := congrArg (Polynomial.aeval α) (cheb_deriv_identities q hq).2
  simp only [map_mul, map_sub, map_pow, map_one, map_natCast, Polynomial.aeval_X, hroot, hderiv,
    mul_zero, sub_zero] at h1
  have hTq0 : Polynomial.aeval α (chebT q) = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have h2 := congrArg (Polynomial.aeval α) (chebT_sq_sub_one q hq)
  simp only [map_sub, map_pow, map_one, map_mul, hTq0, hroot, zero_pow two_ne_zero,
    mul_zero, zero_sub] at h2
  exact neg_ne_zero.mpr one_ne_zero h2

/-! ### 2. Algebraic Power Formula `(f + w ℓ)^q = T_q(f) + w ℓ U_{q-1}(f)` -/

theorem cheb_pow_formula {R : Type*} [CommRing R] (f l w D : R)
    (hw : w ^ 2 = D) (hnorm : f ^ 2 - D * l ^ 2 = 1) (q : ℕ) (hq : 1 ≤ q) :
    (f + w * l) ^ q =
      Polynomial.aeval f (chebT q) + w * l * Polynomial.aeval f (chebU (q - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  induction k with
  | zero =>
    simp [chebT, chebU]
  | succ k ih =>
    have hrec := chebT_succ_and_chebU_succ k
    have h1 := congrArg (Polynomial.aeval f) hrec.1
    have h2 := congrArg (Polynomial.aeval f) hrec.2
    simp only [Nat.add_sub_cancel, map_add, map_mul, map_sub, map_pow, map_one,
      Polynomial.aeval_X] at h1 h2 ih ⊢
    rw [pow_succ, ih, h1, h2]
    linear_combination (l ^ 2 * Polynomial.aeval f (chebU k)) * hw -
      (Polynomial.aeval f (chebU k)) * hnorm

/-! ### 3. Exclusion of `q ≥ 2` Laurent Solutions to `T_q(f) = ± c^4, ℓ U_{q-1}(f) = ± 1` -/

theorem chebU_exists_two_distinct_roots {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (q : ℕ) (hq : 3 ≤ q) :
    ∃ α₁ α₂ : K, α₁ ≠ α₂ ∧
      Polynomial.aeval α₁ (chebU (q - 1)) = 0 ∧
      Polynomial.aeval α₂ (chebU (q - 1)) = 0 := by
  set p : Polynomial K := (chebU (q - 1)).map (algebraMap ℤ K)
  have hp_deg : p.natDegree = q - 1 := by
    rw [Polynomial.natDegree_map_eq_iff.mpr (Or.inl (by
      rw [(chebU_natDegree (q - 1)).2, map_pow, map_ofNat]
      exact pow_ne_zero _ two_ne_zero)), (chebU_natDegree (q - 1)).1]
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_nc : p.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨α₁, hα₁⟩ := IsAlgClosed.exists_root p hp_nc
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hα₁
  have hr_deg : r.natDegree = q - 2 := by
    have hXα : (Polynomial.X - Polynomial.C α₁).natDegree = 1 := Polynomial.natDegree_X_sub_C α₁
    have hr_ne : r ≠ 0 := fun h => hp_ne (by rw [hr, h, mul_zero])
    have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α₁) hr_ne
    rw [← hr, hp_deg, hXα] at hmul
    omega
  have hr_nc : r.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨α₂, hα₂⟩ := IsAlgClosed.exists_root r hr_nc
  have hα₁_eval : Polynomial.aeval α₁ (chebU (q - 1)) = 0 := by
    simpa [p, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα₁
  have hα₂_eval : Polynomial.aeval α₂ (chebU (q - 1)) = 0 := by
    have h2 : p.eval α₂ = 0 := by rw [hr, Polynomial.eval_mul, hα₂, mul_zero]
    simpa [p, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h2
  have hne : α₁ ≠ α₂ := by
    intro heq
    subst heq
    have hderiv := congrArg Polynomial.derivative hr
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hderiv
    have hpe : (Polynomial.derivative p).eval α₁ = 0 := by
      rw [hderiv, Polynomial.eval_add, hα₂, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
    have hmap_deriv : Polynomial.derivative p =
        (Polynomial.derivative (chebU (q - 1))).map (algebraMap ℤ K) := by
      simp [p, Polynomial.derivative_map]
    rw [hmap_deriv] at hpe
    exact chebU_separable_charZero q (by omega) α₁ hα₁_eval
      (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hpe)
  exact ⟨α₁, α₂, hne, hα₁_eval, hα₂_eval⟩

theorem laurent_const_ne_monomial_sub_monomial {K : Type*} [Field K]
    {δ α₁ α₂ : K} {j₁ j₂ : ℤ} (hδ : δ ≠ 0) (hα₁ : α₁ ≠ 0) (hj₁ : j₁ ≠ 0) :
    C δ ≠ C α₁ * T j₁ - C α₂ * T j₂ := by
  intro heq
  by_cases hj : j₁ = j₂
  · subst hj
    have hcoeff := congrArg (fun p : LaurentPolynomial K => p.coeff 0) heq
    rw [laurent_coeff_sub, LaurentPolynomial.C_apply, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T] at hcoeff
    simp [hj₁.symm] at hcoeff
    exact hδ hcoeff
  · have hcoeff := congrArg (fun p : LaurentPolynomial K => p.coeff j₁) heq
    rw [laurent_coeff_sub, LaurentPolynomial.C_apply, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T] at hcoeff
    simp [hj₁, hj] at hcoeff
    exact hα₁ hcoeff.symm

theorem laurent_q2_impossible {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c : LaurentPolynomial K) (s₁ : Bool) (lam : K) (j : ℤ)
    (hlam : lam ≠ 0) (hj : j ≠ 0)
    (heq : 2 * (C lam * T j) ^ 2 - 1 = (if s₁ then (1 : LaurentPolynomial K) else -1) * c ^ 4) :
    False := by
  suffices hpos : ∀ (c' : LaurentPolynomial K) (lam' : K) (j' : ℕ),
      lam' ≠ 0 → 0 < j' →
      2 * (C lam' * T (j' : ℤ)) ^ 2 - 1 =
        (if s₁ then (1 : LaurentPolynomial K) else -1) * c' ^ 4 → False by
    by_cases hjp : 0 < j
    · lift j to ℕ using le_of_lt hjp
      exact hpos c lam j hlam (by omega) heq
    · have hjneg : 0 < -j := by omega
      lift -j to ℕ using le_of_lt hjneg with j' hj'
      have hflip := congrArg laurentFlip heq
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, laurentFlip_C, laurentFlip_T] at hflip
      rw [← hj'] at hflip
      have hsign : laurentFlip (if s₁ then (1 : LaurentPolynomial K) else -1) =
          (if s₁ then (1 : LaurentPolynomial K) else -1) := by
        cases s₁ <;> simp
      rw [hsign] at hflip
      exact hpos (laurentFlip c) lam j' hlam (by omega) hflip
  intro c' lam' j' hlam' hj' heq'
  have hL_eq : (2 * (C lam' * T (j' : ℤ)) ^ 2 - 1 : LaurentPolynomial K) =
      C (2 * lam' ^ 2) * T (2 * (j' : ℤ)) - C 1 := by
    rw [mul_pow, ← map_pow, T_pow, show ((2 : ℕ) : ℤ) * (j' : ℤ) = 2 * (j' : ℤ) by ring,
      show (2 : LaurentPolynomial K) = C (2 : K) from (map_ofNat C 2).symm,
      ← mul_assoc, ← map_mul, map_one]
  have hRHS_ne : 2 * (C lam' * T (j' : ℤ)) ^ 2 - 1 ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : LaurentPolynomial K => p.coeff 0) h0
    have h2j : (0 : ℤ) ≠ 2 * (j' : ℤ) := by omega
    rw [hL_eq, laurent_coeff_sub, laurent_coeff_C_mul_T, LaurentPolynomial.C_apply] at hcoeff
    simp [h2j] at hcoeff
  have hc'0 : c' ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at heq'
    exact hRHS_ne heq'
  have hmin_lhs : laurentMinExp (2 * (C lam' * T (j' : ℤ)) ^ 2 - 1) = 0 := by
    set L := 2 * (C lam' * T (j' : ℤ)) ^ 2 - 1
    apply le_antisymm
    · apply laurentMinExp_le_of_mem_support
      rw [Finsupp.mem_support_iff, hL_eq, laurent_coeff_sub, laurent_coeff_C_mul_T,
        LaurentPolynomial.C_apply]
      have h2j : (0 : ℤ) ≠ 2 * (j' : ℤ) := by omega
      simp [h2j]
    · have hmem := laurentMinExp_mem_support hRHS_ne
      rw [Finsupp.mem_support_iff] at hmem
      have hL_coeff : L.coeff (laurentMinExp L) =
          (C (2 * lam' ^ 2) * T (2 * (j' : ℤ)) - C 1).coeff (laurentMinExp L) := by
        rw [hL_eq]
      rw [hL_coeff, laurent_coeff_sub, laurent_coeff_C_mul_T, LaurentPolynomial.C_apply] at hmem
      by_contra hlt
      have h1 : laurentMinExp L ≠ 2 * (j' : ℤ) := by omega
      have h2 : laurentMinExp L ≠ 0 := by omega
      simp [h1, h2] at hmem
  have hsign_ne : (if s₁ then (1 : LaurentPolynomial K) else -1) ≠ 0 := by
    cases s₁ <;> simp
  have hmin_sign : laurentMinExp (if s₁ then (1 : LaurentPolynomial K) else -1) = 0 := by
    cases s₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (-1 : LaurentPolynomial K) = C (-1) * T 0 := by simp
      rw [this]
      simp [laurentMinExp]
    · simp only [↓reduceIte]
      have : (1 : LaurentPolynomial K) = C 1 * T 0 := by simp
      rw [this]
      simp [laurentMinExp]
  have hmin_c' : laurentMinExp c' = 0 := by
    have h := congrArg laurentMinExp heq'
    rw [hmin_lhs, laurentMinExp_mul hsign_ne (pow_ne_zero 4 hc'0), hmin_sign, zero_add,
      laurentMinExp_pow hc'0 4] at h
    omega
  obtain ⟨P, hP, _, _⟩ := laurent_shift_to_poly hc'0
  rw [hmin_c', neg_zero, T_zero, one_mul] at hP
  have hpoly : Polynomial.C (2 * lam' ^ 2) * Polynomial.X ^ (2 * j') - 1 =
      (if s₁ then (1 : Polynomial K) else -1) * P ^ 4 := by
    apply Polynomial.toLaurent_injective
    have hsign_toL : (if s₁ then (1 : Polynomial K) else -1).toLaurent =
        (if s₁ then (1 : LaurentPolynomial K) else -1) := by
      cases s₁ <;> simp
    have hLHS : (Polynomial.C (2 * lam' ^ 2) * Polynomial.X ^ (2 * j') - 1).toLaurent =
        C (2 * lam' ^ 2) * T (2 * (j' : ℤ)) - C 1 := by
      rw [map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, map_one, map_one]
      push_cast; rfl
    have hRHS : ((if s₁ then (1 : Polynomial K) else -1) * P ^ 4).toLaurent =
        (if s₁ then (1 : LaurentPolynomial K) else -1) * c' ^ 4 := by
      rw [map_mul, hsign_toL, map_pow, hP]
    rw [hLHS, hRHS, ← heq', hL_eq]
  set Q : Polynomial K := Polynomial.C (2 * lam' ^ 2) * Polynomial.X ^ (2 * j') - 1
  have hQdeg : Q.natDegree = 2 * j' := by
    have hc2 : 2 * lam' ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam')
    have h1 : (Polynomial.C (2 * lam' ^ 2) * Polynomial.X ^ (2 * j')).natDegree = 2 * j' := by
      rw [Polynomial.natDegree_C_mul_X_pow _ _ hc2]
    have hlt : (1 : Polynomial K).natDegree < (Polynomial.C (2 * lam' ^ 2) * Polynomial.X ^ (2 * j')).natDegree := by
      rw [Polynomial.natDegree_one, h1]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
  have hQnc : Q.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root Q hQnc
  have hβ0 : β ≠ 0 := by
    intro h0
    subst h0
    have : Q.eval 0 = -1 := by
      simp [Q, zero_pow (by omega : 2 * j' ≠ 0)]
    rw [Polynomial.IsRoot, this] at hβ
    exact neg_ne_zero.mpr one_ne_zero hβ
  have hPβ : P.eval β = 0 := by
    have h := congrArg (Polynomial.eval β) hpoly
    rw [show Q.eval β = 0 from hβ] at h
    rw [Polynomial.eval_mul, Polynomial.eval_pow] at h
    have hsne : (if s₁ then (1 : Polynomial K) else -1).eval β ≠ 0 := by
      cases s₁ <;> simp
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h.symm).resolve_left hsne)
  have hderiv := congrArg (fun f => (Polynomial.derivative f).eval β) hpoly
  have hRHS_d : (Polynomial.derivative ((if s₁ then (1 : Polynomial K) else -1) * P ^ 4)).eval β = 0 := by
    cases s₁ <;> simp [Polynomial.derivative_pow, hPβ]
  have hLHS_d : (Polynomial.derivative Q).eval β =
      2 * lam' ^ 2 * ((2 * j' : ℕ) : K) * β ^ (2 * j' - 1) := by
    simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_one, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [hLHS_d, hRHS_d] at hderiv
  have hne : 2 * lam' ^ 2 * ((2 * j' : ℕ) : K) * β ^ (2 * j' - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam'))
      (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hβ0)
  exact hne hderiv

theorem chebyshev_laurent_root_exclusion {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c f l : LaurentPolynomial K) (q : ℕ) (s₁ s₂ : Bool)
    (hc : IsNonconstantLaurent c) (hq : 2 ≤ q)
    (hT : Polynomial.aeval f (chebT q) = (if s₁ then (1 : LaurentPolynomial K) else -1) * c ^ 4)
    (hU : l * Polynomial.aeval f (chebU (q - 1)) = (if s₂ then (1 : LaurentPolynomial K) else -1)) :
    False := by
  have hf_nc : IsNonconstantLaurent f := by
    intro a hfa
    subst hfa
    have hc_ne : c ≠ 0 := fun h0 => hc 0 (by simp [h0])
    have hmax : laurentMaxExp (c ^ 4) = 4 * laurentMaxExp c := laurentMaxExp_pow hc_ne 4
    have hmin : laurentMinExp (c ^ 4) = 4 * laurentMinExp c := laurentMinExp_pow hc_ne 4
    have hTconst : ∃ γ : K, Polynomial.aeval (C a) (chebT q) = C γ :=
      ⟨Polynomial.aeval a (chebT q), by
        rw [Polynomial.aeval_def, Polynomial.aeval_def]
        exact (Polynomial.hom_eval₂ (chebT q) (algebraMap ℤ K) C a).symm⟩
    obtain ⟨γ, hγ⟩ := hTconst
    have hγ' : c ^ 4 = C (if s₁ then γ else -γ) := by
      cases s₁
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, map_neg] at hT ⊢
        rw [hγ] at hT
        linear_combination hT
      · simp only [↓reduceIte, one_mul] at hT ⊢
        rw [hγ] at hT
        exact hT.symm
    have hγne : (if s₁ then γ else -γ) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hγ'; exact pow_ne_zero 4 hc_ne hγ'
    have hs0 : (c ^ 4).coeff.support = {0} := by
      rw [hγ']
      simpa using LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero hγne 0
    have hmax0 : laurentMaxExp (c ^ 4) = 0 := by simp [laurentMaxExp, hs0]
    have hmin0 : laurentMinExp (c ^ 4) = 0 := by simp [laurentMinExp, hs0]
    have hdeg0 : laurentDeg c = 0 := by
      unfold laurentDeg laurentPoleZero laurentPoleInf; omega
    have := laurentDeg_pos_of_nonconstant hc
    omega
  have hU_unit : IsUnit (Polynomial.aeval f (chebU (q - 1))) := by
    have hsign_u : IsUnit (if s₂ then (1 : LaurentPolynomial K) else -1) := by
      cases s₂
      · exact isUnit_one.neg
      · exact isUnit_one
    rw [← hU] at hsign_u
    exact isUnit_of_mul_isUnit_right hsign_u
  by_cases hq2 : q = 2
  · subst hq2
    have h2f : Polynomial.aeval f (chebU 1) = 2 * f := by
      simp [chebU, map_mul, map_ofNat]
    rw [show (2 - 1 : ℕ) = 1 from rfl, h2f] at hU_unit
    have hf_unit : IsUnit f := isUnit_of_mul_isUnit_right hU_unit
    obtain ⟨lam, j, hlam, rfl⟩ := (laurent_isUnit_iff f).mp hf_unit
    have hj : j ≠ 0 := by
      intro h0
      subst h0
      exact hf_nc lam (by simp)
    have hT2 : Polynomial.aeval (C lam * T j) (chebT 2) = 2 * (C lam * T j) ^ 2 - 1 := by
      simp only [chebT, map_sub, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
      ring
    rw [hT2] at hT
    exact laurent_q2_impossible c s₁ lam j hlam hj hT
  · have hq3 : 3 ≤ q := by omega
    obtain ⟨α₁, α₂, hne, hα₁, hα₂⟩ := chebU_exists_two_distinct_roots (K := K) q hq3
    have hdvd_unit : ∀ α : K, Polynomial.aeval α (chebU (q - 1)) = 0 →
        IsUnit (f - C α) := by
      intro α hα
      have hroot : ((chebU (q - 1)).map (algebraMap ℤ K)).IsRoot α := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hmap := congrArg (Polynomial.eval₂ C f) hr
      have hLHS : Polynomial.eval₂ C f ((chebU (q - 1)).map (algebraMap ℤ K)) =
          Polynomial.aeval f (chebU (q - 1)) := by
        rw [Polynomial.eval₂_map, Polynomial.aeval_def]
        congr 1
      rw [hLHS, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at hmap
      rw [hmap] at hU_unit
      exact isUnit_of_mul_isUnit_left hU_unit
    obtain ⟨lam₁, j₁, hlam₁, hf₁⟩ := (laurent_isUnit_iff _).mp (hdvd_unit α₁ hα₁)
    obtain ⟨lam₂, j₂, hlam₂, hf₂⟩ := (laurent_isUnit_iff _).mp (hdvd_unit α₂ hα₂)
    have hj₁ : j₁ ≠ 0 := by
      intro h0; subst h0
      apply hf_nc (lam₁ + α₁)
      have : f = C lam₁ * T 0 + C α₁ := eq_add_of_sub_eq hf₁
      simpa [map_add] using this
    have hdiff : C (α₂ - α₁) = C lam₁ * T j₁ - C lam₂ * T j₂ := by
      rw [← hf₁, ← hf₂, map_sub]
      ring
    exact laurent_const_ne_monomial_sub_monomial (sub_ne_zero.mpr hne.symm) hlam₁ hj₁ hdiff

/-- Sections 5.1--5.2 Chebyshev separability and Laurent root-exclusion theorem
(`CLAIM_MAP.tsv` declaration 3). -/
theorem chebyshev_separability_and_root_exclusion :
    (∀ q : ℕ, 1 ≤ q →
      chebT q ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * chebU (q - 1) ^ 2) ∧
    (∀ q : ℕ, 1 ≤ q →
      (Polynomial.X ^ 2 - 1) * Polynomial.derivative (chebU (q - 1)) =
        (q : Polynomial ℤ) * chebT q - Polynomial.X * chebU (q - 1)) ∧
    (∀ {K : Type u} [Field K] [CharZero K] (q : ℕ) (α : K), 1 ≤ q →
      Polynomial.aeval α (chebU (q - 1)) = 0 →
      Polynomial.aeval α (Polynomial.derivative (chebU (q - 1))) ≠ 0) ∧
    (∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
      (c f l : LaurentPolynomial K) (q : ℕ) (s₁ s₂ : Bool),
      IsNonconstantLaurent c → 2 ≤ q →
      Polynomial.aeval f (chebT q) = (if s₁ then (1 : LaurentPolynomial K) else -1) * c ^ 4 →
      l * Polynomial.aeval f (chebU (q - 1)) = (if s₂ then (1 : LaurentPolynomial K) else -1) →
      False) := by
  refine ⟨fun q hq => chebT_sq_sub_one q hq,
          fun q hq => (cheb_deriv_identities q hq).2,
          fun q α hq hroot => chebU_separable_charZero q hq α hroot,
          fun c f l q s₁ s₂ hc hq hT hU =>
            chebyshev_laurent_root_exclusion c f l q s₁ s₂ hc hq hT hU⟩

end PeriodFieldH10

/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Zify

/-!
# Laurent Polynomial Width Bounds and Nonsquareness of `c^(2M) - 1` (Section 5.1)

Unconditional pure-Mathlib proofs of:
1. Additivity of `laurentMinExp`, `laurentMaxExp`, and `laurentWidth` on nonzero products,
   divisibility monotonicity of width, and characterization of Laurent units (`C α * T k`).
2. Existence of a nonzero root `α ∈ Kˣ` for any `f : LaurentPolynomial K` of positive width
   over an algebraically closed field `K`.
3. Sharp width lower bound `(N - 1) * laurentDeg c ≤ laurentWidth (C α * c ^ N - C β)` for
   nonconstant `c`, yielding `width (c^(2M) - 1) ≥ (2M - 1) * deg c`, `width (c^4 - 1) > 0`,
   and `width (4 c^4 - 5) > 0`.
4. Elementary Wronskian-derivative proof that `c ^ (2 * M) - 1` is not a square in
   `FractionRing (LaurentPolynomial K)` for every nonconstant `c` and every `M ≥ 3`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open LaurentPolynomial

/-! ### 0. Elementary Coefficient Helpers for `LaurentPolynomial` -/

theorem laurent_coeff_C_mul_T {K : Type*} [Semiring K] (a : K) (n k : ℤ) :
    (C a * T n).coeff k = if k = n then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single n a) k = _
  rw [Finsupp.single_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem laurent_coeff_add {K : Type*} [Semiring K] (f g : LaurentPolynomial K) (k : ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem laurent_coeff_sub {K : Type*} [Ring K] (f g : LaurentPolynomial K) (k : ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

theorem laurent_coeff_neg {K : Type*} [Ring K] (f : LaurentPolynomial K) (k : ℤ) :
    (-f).coeff k = -(f.coeff k) := by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

theorem laurent_coeff_C_mul {K : Type*} [Semiring K] (a : K) (f : LaurentPolynomial K) (k : ℤ) :
    (C a * f).coeff k = a * f.coeff k := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, laurent_coeff_add, laurent_coeff_add, hp, hq, mul_add]
  | C_mul_T n b =>
    rw [← mul_assoc, ← map_mul, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
    split_ifs <;> simp

theorem laurent_coeff_T_mul {K : Type*} [CommSemiring K] (m : ℤ) (f : LaurentPolynomial K) (k : ℤ) :
    (T m * f).coeff k = f.coeff (k - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, laurent_coeff_add, laurent_coeff_add, hp, hq]
  | C_mul_T n a =>
    have hcomm : T m * (C a * T n) = C a * T (m + n) := by
      rw [T_add]; ring
    rw [hcomm, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
    by_cases h : k = m + n
    · simp [h]
    · have h' : k - m ≠ n := by omega
      simp [h, h']

theorem laurent_coeff_sum {K ι : Type*} [Semiring K] (s : Finset ι)
    (f : ι → LaurentPolynomial K) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laurent_coeff_add, ih]

theorem laurent_coeff_trunc {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) (n : ℕ) :
    (LaurentPolynomial.trunc f).coeff n = f.coeff (n : ℤ) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, laurent_coeff_add, hp, hq]
  | C_mul_T m a =>
    rw [LaurentPolynomial.trunc_C_mul_T, laurent_coeff_C_mul_T]
    split_ifs with hm hmn
    · subst hmn; simp
    · simp only [Polynomial.coeff_monomial]
      split_ifs with h1
      · exfalso; apply hmn; omega
      · rfl
    · exfalso; omega
    · simp

theorem laurent_coeff_toLaurent {K : Type*} [Semiring K] (p : Polynomial K) (k : ℤ) :
    p.toLaurent.coeff k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, laurent_coeff_add, Polynomial.coeff_add, ha, hb]
    split_ifs <;> simp
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      laurent_coeff_C_mul_T]
    split_ifs with h1 h2
    · subst h1; simp
    · exfalso; omega
    · simp only [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h3
      · exfalso; apply h1; omega
      · rfl
    · rfl

theorem laurent_T_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K] (n : ℤ) :
    (T n : LaurentPolynomial K) ≠ 0 :=
  (LaurentPolynomial.isUnit_T n).ne_zero

/-! ### 1. Basic Support, Min/Max Exponent, and Width Lemmas -/

theorem laurent_support_nonempty {K : Type*} [Semiring K] {f : LaurentPolynomial K}
    (hf : f ≠ 0) : f.coeff.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  apply hf
  ext n
  have hn : n ∉ f.coeff.support := by simp [h]
  simpa [Finsupp.mem_support_iff] using hn

theorem laurentMinExp_mem_support {K : Type*} [Semiring K] {f : LaurentPolynomial K}
    (hf : f ≠ 0) : laurentMinExp f ∈ f.coeff.support := by
  have hne := laurent_support_nonempty hf
  simpa [laurentMinExp, hne] using Finset.min'_mem f.coeff.support hne

theorem laurentMaxExp_mem_support {K : Type*} [Semiring K] {f : LaurentPolynomial K}
    (hf : f ≠ 0) : laurentMaxExp f ∈ f.coeff.support := by
  have hne := laurent_support_nonempty hf
  simpa [laurentMaxExp, hne] using Finset.max'_mem f.coeff.support hne

theorem laurentMinExp_le_of_mem_support {K : Type*} [Semiring K] {f : LaurentPolynomial K}
    {n : ℤ} (hn : n ∈ f.coeff.support) : laurentMinExp f ≤ n := by
  have hne : f.coeff.support.Nonempty := ⟨n, hn⟩
  simpa [laurentMinExp, hne] using Finset.min'_le f.coeff.support n hn

theorem le_laurentMaxExp_of_mem_support {K : Type*} [Semiring K] {f : LaurentPolynomial K}
    {n : ℤ} (hn : n ∈ f.coeff.support) : n ≤ laurentMaxExp f := by
  have hne : f.coeff.support.Nonempty := ⟨n, hn⟩
  simpa [laurentMaxExp, hne] using Finset.le_max' f.coeff.support n hn

theorem laurent_coeff_eq_zero_of_lt_min {K : Type*} [Semiring K] {f : LaurentPolynomial K}
    {n : ℤ} (hn : n < laurentMinExp f) : f.coeff n = 0 := by
  by_contra h
  have hmem : n ∈ f.coeff.support := Finsupp.mem_support_iff.mpr h
  exact (not_le_of_gt hn) (laurentMinExp_le_of_mem_support hmem)

theorem laurent_coeff_eq_zero_of_gt_max {K : Type*} [Semiring K] {f : LaurentPolynomial K}
    {n : ℤ} (hn : laurentMaxExp f < n) : f.coeff n = 0 := by
  by_contra h
  have hmem : n ∈ f.coeff.support := Finsupp.mem_support_iff.mpr h
  exact (not_le_of_gt hn) (le_laurentMaxExp_of_mem_support hmem)

theorem laurentMinExp_le_laurentMaxExp {K : Type*} [Semiring K] (f : LaurentPolynomial K) :
    laurentMinExp f ≤ laurentMaxExp f := by
  by_cases hf : f = 0
  · simp [hf, laurentMinExp, laurentMaxExp]
  · exact laurentMinExp_le_of_mem_support (laurentMaxExp_mem_support hf)

theorem laurentWidth_coe {K : Type*} [Semiring K] (f : LaurentPolynomial K) :
    (laurentWidth f : ℤ) = laurentMaxExp f - laurentMinExp f := by
  unfold laurentWidth
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (laurentMinExp_le_laurentMaxExp f))

theorem laurent_coeff_mul {K : Type*} [CommSemiring K] (f g : LaurentPolynomial K) (k : ℤ) :
    (f * g).coeff k =
      ∑ p ∈ f.coeff.support ×ˢ g.coeff.support with p.1 + p.2 = k,
        f.coeff p.1 * g.coeff p.2 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_filter, Finset.sum_product]
  simp only [Finsupp.sum]

theorem laurentMinExp_mul {K : Type*} [Field K] {f g : LaurentPolynomial K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    laurentMinExp (f * g) = laurentMinExp f + laurentMinExp g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hle : laurentMinExp f + laurentMinExp g ≤ laurentMinExp (f * g) := by
    have hmem := laurentMinExp_mem_support hfg
    rw [Finsupp.mem_support_iff] at hmem
    rw [laurent_coeff_mul] at hmem
    obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have h1 := laurentMinExp_le_of_mem_support hp.1.1
    have h2 := laurentMinExp_le_of_mem_support hp.1.2
    omega
  have hge : laurentMinExp (f * g) ≤ laurentMinExp f + laurentMinExp g := by
    apply laurentMinExp_le_of_mem_support
    rw [Finsupp.mem_support_iff, laurent_coeff_mul]
    have huniq :
        (f.coeff.support ×ˢ g.coeff.support).filter
          (fun p : ℤ × ℤ => p.1 + p.2 = laurentMinExp f + laurentMinExp g) =
        {(laurentMinExp f, laurentMinExp g)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        have h1 := laurentMinExp_le_of_mem_support hi
        have h2 := laurentMinExp_le_of_mem_support hj
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨laurentMinExp_mem_support hf, laurentMinExp_mem_support hg⟩, rfl⟩
    rw [huniq, Finset.sum_singleton]
    exact mul_ne_zero
      (Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hf))
      (Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hg))
  exact le_antisymm hge hle

theorem laurentMaxExp_mul {K : Type*} [Field K] {f g : LaurentPolynomial K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    laurentMaxExp (f * g) = laurentMaxExp f + laurentMaxExp g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hge : laurentMaxExp (f * g) ≤ laurentMaxExp f + laurentMaxExp g := by
    have hmem := laurentMaxExp_mem_support hfg
    rw [Finsupp.mem_support_iff] at hmem
    rw [laurent_coeff_mul] at hmem
    obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have h1 := le_laurentMaxExp_of_mem_support hp.1.1
    have h2 := le_laurentMaxExp_of_mem_support hp.1.2
    omega
  have hle : laurentMaxExp f + laurentMaxExp g ≤ laurentMaxExp (f * g) := by
    apply le_laurentMaxExp_of_mem_support
    rw [Finsupp.mem_support_iff, laurent_coeff_mul]
    have huniq :
        (f.coeff.support ×ˢ g.coeff.support).filter
          (fun p : ℤ × ℤ => p.1 + p.2 = laurentMaxExp f + laurentMaxExp g) =
        {(laurentMaxExp f, laurentMaxExp g)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        have h1 := le_laurentMaxExp_of_mem_support hi
        have h2 := le_laurentMaxExp_of_mem_support hj
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨laurentMaxExp_mem_support hf, laurentMaxExp_mem_support hg⟩, rfl⟩
    rw [huniq, Finset.sum_singleton]
    exact mul_ne_zero
      (Finsupp.mem_support_iff.mp (laurentMaxExp_mem_support hf))
      (Finsupp.mem_support_iff.mp (laurentMaxExp_mem_support hg))
  exact le_antisymm hge hle

theorem laurentWidth_mul {K : Type*} [Field K] {f g : LaurentPolynomial K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    laurentWidth (f * g) = laurentWidth f + laurentWidth g := by
  zify
  rw [laurentWidth_coe, laurentWidth_coe, laurentWidth_coe,
    laurentMaxExp_mul hf hg, laurentMinExp_mul hf hg]
  ring

theorem laurentWidth_le_of_dvd {K : Type*} [Field K] {f g : LaurentPolynomial K}
    (hdvd : f ∣ g) (hg : g ≠ 0) : laurentWidth f ≤ laurentWidth g := by
  rcases hdvd with ⟨q, rfl⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  rw [laurentWidth_mul hf hq]
  exact Nat.le_add_right _ _

theorem laurentMinExp_pow {K : Type*} [Field K] {f : LaurentPolynomial K}
    (hf : f ≠ 0) (n : ℕ) : laurentMinExp (f ^ n) = (n : ℤ) * laurentMinExp f := by
  induction n with
  | zero =>
    have h1 : (1 : LaurentPolynomial K) = C 1 * T 0 := by simp
    rw [pow_zero, h1]
    simp [laurentMinExp]
  | succ n ih =>
    rw [pow_succ, laurentMinExp_mul (pow_ne_zero n hf) hf, ih]
    push_cast
    ring

theorem laurentMaxExp_pow {K : Type*} [Field K] {f : LaurentPolynomial K}
    (hf : f ≠ 0) (n : ℕ) : laurentMaxExp (f ^ n) = (n : ℤ) * laurentMaxExp f := by
  induction n with
  | zero =>
    have h1 : (1 : LaurentPolynomial K) = C 1 * T 0 := by simp
    rw [pow_zero, h1]
    simp [laurentMaxExp]
  | succ n ih =>
    rw [pow_succ, laurentMaxExp_mul (pow_ne_zero n hf) hf, ih]
    push_cast
    ring

theorem laurentWidth_eq_zero_iff {K : Type*} [Field K] {f : LaurentPolynomial K} (hf : f ≠ 0) :
    laurentWidth f = 0 ↔ ∃ (α : K) (k : ℤ), α ≠ 0 ∧ f = C α * T k := by
  constructor
  · intro hw
    have hcoe := laurentWidth_coe f
    rw [hw] at hcoe
    have heq : laurentMaxExp f = laurentMinExp f := by omega
    refine ⟨f.coeff (laurentMinExp f), laurentMinExp f,
      Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hf), ?_⟩
    ext n
    by_cases hn : n = laurentMinExp f
    · subst hn
      simp [laurent_coeff_C_mul_T]
    · have h0 : f.coeff n = 0 := by
        by_contra hne
        have hmem : n ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
        have h1 := laurentMinExp_le_of_mem_support hmem
        have h2 := le_laurentMaxExp_of_mem_support hmem
        omega
      simp [h0, laurent_coeff_C_mul_T, hn]
  · rintro ⟨α, k, hα, rfl⟩
    have hsupp : (C α * T k).coeff.support = {k} :=
      LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero hα k
    simp [laurentWidth, laurentMinExp, laurentMaxExp, hsupp]

theorem laurent_isUnit_iff {K : Type*} [Field K] (u : LaurentPolynomial K) :
    IsUnit u ↔ ∃ (α : K) (k : ℤ), α ≠ 0 ∧ u = C α * T k := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hu : u ≠ 0 := by intro h0; simp [h0] at huv
    have hv : v ≠ 0 := by intro h0; simp [h0] at huv
    have hw : laurentWidth (u * v) = laurentWidth u + laurentWidth v := laurentWidth_mul hu hv
    rw [huv] at hw
    have hw1 : laurentWidth (1 : LaurentPolynomial K) = 0 := by
      have h1 : (1 : LaurentPolynomial K) = C 1 * T 0 := by simp
      rw [h1]
      exact (laurentWidth_eq_zero_iff (by simp)).mpr ⟨1, 0, one_ne_zero, rfl⟩
    rw [hw1] at hw
    exact (laurentWidth_eq_zero_iff hu).mp (by omega)
  · rintro ⟨α, k, hα, rfl⟩
    refine ⟨⟨C α * T k, C α⁻¹ * T (-k), ?_, ?_⟩, rfl⟩
    · calc
        C α * T k * (C α⁻¹ * T (-k)) = (C α * C α⁻¹) * (T k * T (-k)) := by ring
        _ = C (α * α⁻¹) * T (k + -k) := by rw [← map_mul, ← T_add]
        _ = 1 := by simp [mul_inv_cancel₀ hα]
    · calc
        C α⁻¹ * T (-k) * (C α * T k) = (C α⁻¹ * C α) * (T (-k) * T k) := by ring
        _ = C (α⁻¹ * α) * T (-k + k) := by rw [← map_mul, ← T_add]
        _ = 1 := by simp [inv_mul_cancel₀ hα]

/-! ### 2. Nonzero Root Existence for Positive-Width Laurent Polynomials over `IsAlgClosed K` -/

/-- Evaluation of a Laurent polynomial at a nonzero scalar `α ∈ Kˣ` via `LaurentPolynomial.eval₂`. -/
noncomputable def laurentEvalUnit {K : Type*} [Field K] (α : Kˣ) : LaurentPolynomial K →+* K :=
  LaurentPolynomial.eval₂ (RingHom.id K) α

@[simp] theorem laurentEvalUnit_C {K : Type*} [Field K] (α : Kˣ) (c : K) :
    laurentEvalUnit α (C c) = c := by
  simp [laurentEvalUnit]

@[simp] theorem laurentEvalUnit_T {K : Type*} [Field K] (α : Kˣ) (k : ℤ) :
    laurentEvalUnit α (T k) = (α : K) ^ k := by
  simp [laurentEvalUnit]

/-- Shift a nonzero Laurent polynomial `f` by `T (-laurentMinExp f)` into `Polynomial K`
with nonzero constant term and degree `laurentWidth f`. -/
theorem laurent_shift_to_poly {K : Type*} [Field K] {f : LaurentPolynomial K} (hf : f ≠ 0) :
    ∃ P : Polynomial K,
      P.toLaurent = T (-laurentMinExp f) * f ∧
      P.coeff 0 ≠ 0 ∧
      P.natDegree = laurentWidth f := by
  set m := laurentMinExp f
  set g := T (-m) * f
  have hg_coeff : ∀ k : ℤ, g.coeff k = f.coeff (k + m) := by
    intro k
    simp only [g, laurent_coeff_T_mul, sub_neg_eq_add]
  refine ⟨LaurentPolynomial.trunc g, ?_, ?_, ?_⟩
  · ext k
    rw [laurent_coeff_toLaurent]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, laurent_coeff_trunc, Int.toNat_of_nonneg hk]
    · simp only [hk, ↓reduceIte, hg_coeff]
      exact (laurent_coeff_eq_zero_of_lt_min (by omega)).symm
  · rw [laurent_coeff_trunc, Nat.cast_zero, hg_coeff, zero_add]
    exact Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hf)
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [laurent_coeff_trunc, hg_coeff]
      apply laurent_coeff_eq_zero_of_gt_max
      have hcoe := laurentWidth_coe f
      omega
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [laurent_coeff_trunc, hg_coeff]
      have hcoe := laurentWidth_coe f
      have heq : (laurentWidth f : ℤ) + m = laurentMaxExp f := by omega
      rw [heq]
      exact Finsupp.mem_support_iff.mp (laurentMaxExp_mem_support hf)

theorem laurent_exists_unit_root_of_pos_width {K : Type*} [Field K] [IsAlgClosed K]
    {f : LaurentPolynomial K} (hw : 0 < laurentWidth f) :
    ∃ α : Kˣ, laurentEvalUnit α f = 0 := by
  have hf : f ≠ 0 := by
    intro h0
    simp [h0, laurentWidth, laurentMinExp, laurentMaxExp] at hw
  obtain ⟨P, hP, hP0, hdeg⟩ := laurent_shift_to_poly hf
  have hPdeg : 0 < P.natDegree := by omega
  have hPnc : P.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hPnc
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hr
    exact hP0 hr
  refine ⟨Units.mk0 r hr0, ?_⟩
  have h0 : laurentEvalUnit (Units.mk0 r hr0) (T (-laurentMinExp f) * f) = 0 := by
    rw [← hP, laurentEvalUnit, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id]
    exact hr
  rw [map_mul, laurentEvalUnit_T] at h0
  exact (mul_eq_zero.mp h0).resolve_left (zpow_ne_zero _ hr0)

/-! ### 3. Degree and Width Lower Bound for `C α * c ^ N - C β` -/

theorem laurentDeg_pos_of_nonconstant {K : Type*} [Field K] {c : LaurentPolynomial K}
    (hc : IsNonconstantLaurent c) : 0 < laurentDeg c := by
  by_contra h0
  have hdeg : laurentDeg c = 0 := Nat.eq_zero_of_not_pos h0
  unfold laurentDeg laurentPoleZero laurentPoleInf at hdeg
  have h1 : (-laurentMinExp c).toNat = 0 := by omega
  have h2 : (laurentMaxExp c).toNat = 0 := by omega
  have hmin : 0 ≤ laurentMinExp c := by omega
  have hmax : laurentMaxExp c ≤ 0 := by omega
  apply hc (c.coeff 0)
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LaurentPolynomial.C_apply]
    simp only [hn, ↓reduceIte]
    by_cases hlt : n < 0
    · exact laurent_coeff_eq_zero_of_lt_min (by omega)
    · exact laurent_coeff_eq_zero_of_gt_max (by omega)

/-- The `ξ ↦ ξ⁻¹` ring involution on `LaurentPolynomial K` via `LaurentPolynomial.invert`. -/
noncomputable def laurentFlip {K : Type*} [CommSemiring K] :
    LaurentPolynomial K →+* LaurentPolynomial K :=
  (LaurentPolynomial.invert : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K).toRingHom

@[simp] theorem laurentFlip_C {K : Type*} [CommSemiring K] (a : K) :
    laurentFlip (C a : LaurentPolynomial K) = C a :=
  LaurentPolynomial.invert_C a

@[simp] theorem laurentFlip_T {K : Type*} [CommSemiring K] (k : ℤ) :
    laurentFlip (T k : LaurentPolynomial K) = T (-k) :=
  LaurentPolynomial.invert_T k

theorem laurentFlip_coeff {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) (k : ℤ) :
    (laurentFlip f).coeff k = f.coeff (-k) :=
  LaurentPolynomial.invert_apply f k

theorem laurentFlip_involutive {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) :
    laurentFlip (laurentFlip f) = f := by
  ext k
  simp [laurentFlip_coeff]

theorem laurentFlip_ne_zero {K : Type*} [CommSemiring K] {f : LaurentPolynomial K}
    (hf : f ≠ 0) : laurentFlip f ≠ 0 := by
  intro h0
  apply hf
  rw [← laurentFlip_involutive f, h0, map_zero]

theorem laurentMinExp_flip {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) :
    laurentMinExp (laurentFlip f) = -laurentMaxExp f := by
  by_cases hf : f = 0
  · simp [hf, laurentMinExp, laurentMaxExp]
  · have hff := laurentFlip_ne_zero hf
    apply le_antisymm
    · apply laurentMinExp_le_of_mem_support
      rw [Finsupp.mem_support_iff, laurentFlip_coeff, neg_neg]
      exact Finsupp.mem_support_iff.mp (laurentMaxExp_mem_support hf)
    · have hmem := laurentMinExp_mem_support hff
      rw [Finsupp.mem_support_iff, laurentFlip_coeff] at hmem
      have hle := le_laurentMaxExp_of_mem_support (Finsupp.mem_support_iff.mpr hmem)
      omega

theorem laurentMaxExp_flip {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) :
    laurentMaxExp (laurentFlip f) = -laurentMinExp f := by
  have h := laurentMinExp_flip (laurentFlip f)
  rw [laurentFlip_involutive] at h
  omega

theorem laurentWidth_flip {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) :
    laurentWidth (laurentFlip f) = laurentWidth f := by
  zify
  rw [laurentWidth_coe, laurentWidth_coe, laurentMaxExp_flip, laurentMinExp_flip]
  ring

theorem laurentDeg_flip {K : Type*} [CommSemiring K] (f : LaurentPolynomial K) :
    laurentDeg (laurentFlip f) = laurentDeg f := by
  unfold laurentDeg laurentPoleZero laurentPoleInf
  rw [laurentMinExp_flip, laurentMaxExp_flip, neg_neg]
  omega

theorem laurentFlip_nonconstant {K : Type*} [CommSemiring K] {f : LaurentPolynomial K}
    (hf : IsNonconstantLaurent f) : IsNonconstantLaurent (laurentFlip f) := by
  intro c hc
  apply hf c
  have := congrArg laurentFlip hc
  simpa [laurentFlip_involutive, laurentFlip_C] using this

/-- Core Case 2 width bound when `0 ≤ laurentMinExp c` (`c` is a nonconstant polynomial in `T`). -/
theorem laurentWidth_pow_sub_of_nonneg_min {K : Type*} [Field K] [CharZero K]
    {c : LaurentPolynomial K} (hc : IsNonconstantLaurent c)
    (hmin : 0 ≤ laurentMinExp c) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (N - 1) * laurentDeg c ≤ laurentWidth (C α * c ^ N - C β) := by
  have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h])
  have hdeg_pos : 0 < laurentDeg c := laurentDeg_pos_of_nonconstant hc
  have hp0 : laurentPoleZero c = 0 := by unfold laurentPoleZero; omega
  have hM_eq : laurentMaxExp c = (laurentDeg c : ℤ) := by
    unfold laurentDeg laurentPoleInf at *
    have hle := laurentMinExp_le_laurentMaxExp c
    omega
  set M := laurentMaxExp c
  have hM_pos : 0 < M := by omega
  set D := C α * c ^ N - C β
  have hmax_cN : laurentMaxExp (c ^ N) = (N : ℤ) * M := laurentMaxExp_pow hc0 N
  have hNM_pos : 0 < (N : ℤ) * M := mul_pos (by exact_mod_cast hN) hM_pos
  have hD_top : D.coeff ((N : ℤ) * M) ≠ 0 := by
    have h1 : (C α * c ^ N).coeff ((N : ℤ) * M) = α * (c ^ N).coeff ((N : ℤ) * M) :=
      laurent_coeff_C_mul α (c ^ N) _
    have h2 : (C β : LaurentPolynomial K).coeff ((N : ℤ) * M) = 0 := by
      rw [LaurentPolynomial.C_apply, ite_eq_right_iff]
      intro h; exact absurd h (ne_of_gt hNM_pos)
    rw [show D = C α * c ^ N - C β from rfl, laurent_coeff_sub, h1, h2, sub_zero]
    exact mul_ne_zero hα (by
      rw [← hmax_cN]
      exact Finsupp.mem_support_iff.mp (laurentMaxExp_mem_support (pow_ne_zero N hc0)))
  have hD_max : (N : ℤ) * M ≤ laurentMaxExp D :=
    le_laurentMaxExp_of_mem_support (Finsupp.mem_support_iff.mpr hD_top)
  suffices hlow : ∃ k : ℤ, k ≤ M ∧ D.coeff k ≠ 0 by
    obtain ⟨k, hkM, hDk⟩ := hlow
    have hDmin : laurentMinExp D ≤ k :=
      laurentMinExp_le_of_mem_support (Finsupp.mem_support_iff.mpr hDk)
    have hw := laurentWidth_coe D
    zify [hN]
    rw [hw]
    rw [hM_eq] at hD_max hkM
    nlinarith
  have hpow0 : ∀ (f : LaurentPolynomial K), 0 ≤ laurentMinExp f → ∀ m : ℕ,
      (f ^ m).coeff 0 = (f.coeff 0) ^ m := by
    intro f hfmin m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      change (C (1 : K)).coeff 0 = 1
      rw [LaurentPolynomial.C_apply]
      simp
    | succ m ih =>
      rw [pow_succ, pow_succ, laurent_coeff_mul, ← ih]
      by_cases hf0 : f = 0
      · subst hf0; simp
      · by_cases hfm : (f ^ m).coeff 0 = 0 ∨ f.coeff 0 = 0
        · have hsub : ((f ^ m).coeff.support ×ˢ f.coeff.support).filter
              (fun p : ℤ × ℤ => p.1 + p.2 = 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ⟨i, j⟩ hp
            rw [Finset.mem_filter, Finset.mem_product] at hp
            have hi : 0 ≤ i := le_trans (by rw [laurentMinExp_pow hf0]; positivity)
              (laurentMinExp_le_of_mem_support hp.1.1)
            have hj : 0 ≤ j := le_trans hfmin (laurentMinExp_le_of_mem_support hp.1.2)
            have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            subst hi0; subst hj0
            rcases hfm with h1 | h2
            · exact (Finsupp.mem_support_iff.mp hp.1.1) h1
            · exact (Finsupp.mem_support_iff.mp hp.1.2) h2
          rw [hsub, Finset.sum_empty]
          rcases hfm with h1 | h2
          · rw [h1, zero_mul]
          · rw [h2, mul_zero]
        · push Not at hfm
          have huniq : ((f ^ m).coeff.support ×ˢ f.coeff.support).filter
              (fun p : ℤ × ℤ => p.1 + p.2 = 0) = {(0, 0)} := by
            ext ⟨i, j⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hi, hj⟩, hij⟩
              have h1 : 0 ≤ i := le_trans (by rw [laurentMinExp_pow hf0]; positivity)
                (laurentMinExp_le_of_mem_support hi)
              have h2 : 0 ≤ j := le_trans hfmin (laurentMinExp_le_of_mem_support hj)
              omega
            · rintro ⟨rfl, rfl⟩
              exact ⟨⟨Finsupp.mem_support_iff.mpr hfm.1, Finsupp.mem_support_iff.mpr hfm.2⟩, rfl⟩
          rw [huniq, Finset.sum_singleton]
  by_cases hconst : α * (c.coeff 0) ^ N ≠ β
  · refine ⟨0, le_of_lt hM_pos, ?_⟩
    rw [show D = C α * c ^ N - C β from rfl, laurent_coeff_sub, laurent_coeff_C_mul,
      LaurentPolynomial.C_apply, hpow0 c hmin N]
    simp only [↓reduceIte]
    exact sub_ne_zero.mpr hconst
  · push Not at hconst
    have hc0_ne : c.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega : N ≠ 0), mul_zero] at hconst
      exact hβ hconst.symm
    set c0 := c.coeff 0
    set r := c - C c0
    have hr0 : r ≠ 0 := fun h => hc c0 (sub_eq_zero.mp h)
    have hr_coeff0 : r.coeff 0 = 0 := by
      rw [show r = c - C c0 from rfl, laurent_coeff_sub, LaurentPolynomial.C_apply]
      simp [c0]
    have hr_min_pos : 1 ≤ laurentMinExp r := by
      have hmem := laurentMinExp_mem_support hr0
      rw [Finsupp.mem_support_iff] at hmem
      have hne0 : laurentMinExp r ≠ 0 := fun h => hmem (by rw [h]; exact hr_coeff0)
      have hge0 : 0 ≤ laurentMinExp r := by
        by_contra hlt
        have h1 : c.coeff (laurentMinExp r) = 0 := laurent_coeff_eq_zero_of_lt_min (by omega)
        have h2 : (C c0 : LaurentPolynomial K).coeff (laurentMinExp r) = 0 := by
          rw [LaurentPolynomial.C_apply, ite_eq_right_iff]; intro h; exact absurd h hne0
        apply hmem
        rw [show r = c - C c0 from rfl, laurent_coeff_sub, h1, h2, sub_self]
      omega
    have hr_max_le : laurentMaxExp r ≤ M := by
      have hmem := laurentMaxExp_mem_support hr0
      rw [Finsupp.mem_support_iff] at hmem
      by_contra hgt
      have h1 : c.coeff (laurentMaxExp r) = 0 := laurent_coeff_eq_zero_of_gt_max (by omega)
      have h2 : (C c0 : LaurentPolynomial K).coeff (laurentMaxExp r) = 0 := by
        rw [LaurentPolynomial.C_apply, ite_eq_right_iff]; intro h; omega
      apply hmem
      rw [show r = c - C c0 from rfl, laurent_coeff_sub, h1, h2, sub_self]
    set k := laurentMinExp r
    have hk_le_M : k ≤ M := le_trans (laurentMinExp_le_laurentMaxExp r) hr_max_le
    refine ⟨k, hk_le_M, ?_⟩
    have hc_eq : c = C c0 + r := by simp [r]
    have hD_exp : D = C α * (∑ j ∈ Finset.range (N + 1),
        C ((N.choose j : K) * c0 ^ (N - j)) * r ^ j) - C β := by
      dsimp only [D]
      conv_lhs => rw [hc_eq]
      rw [add_comm, add_pow]
      congr 1; congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_mul, map_pow, map_natCast C]
      ring
    have hcoeff_sum :
        (∑ j ∈ Finset.range (N + 1), C ((N.choose j : K) * c0 ^ (N - j)) * r ^ j).coeff k =
          (N : K) * c0 ^ (N - 1) * r.coeff k := by
      rw [laurent_coeff_sum]
      rw [Finset.sum_eq_single 1]
      · rw [laurent_coeff_C_mul, Nat.choose_one_right, pow_one]
      · intro j hj hj1
        rw [laurent_coeff_C_mul]
        by_cases hj0 : j = 0
        · subst hj0
          have hk0 : k ≠ 0 := by omega
          have h1 : (1 : LaurentPolynomial K).coeff k = 0 := by
            change (C (1 : K)).coeff k = 0
            rw [LaurentPolynomial.C_apply, ite_eq_right_iff]; intro h; exact absurd h hk0
          rw [pow_zero, h1, mul_zero]
        · have hj2 : 2 ≤ j := by omega
          have hlt : k < laurentMinExp (r ^ j) := by
            rw [laurentMinExp_pow hr0 j]
            nlinarith
          rw [laurent_coeff_eq_zero_of_lt_min hlt, mul_zero]
      · intro h1
        exfalso
        exact h1 (Finset.mem_range.mpr (by omega))
    have hβ0 : (C β : LaurentPolynomial K).coeff k = 0 := by
      rw [LaurentPolynomial.C_apply, ite_eq_right_iff]; intro h; omega
    rw [hD_exp, laurent_coeff_sub, hβ0, sub_zero, laurent_coeff_C_mul, hcoeff_sum]
    have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrk_ne : r.coeff k ≠ 0 := Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hr0)
    exact mul_ne_zero hα (mul_ne_zero (mul_ne_zero hN_ne (pow_ne_zero _ hc0_ne)) hrk_ne)

/-- General sharp width lower bound for `C α * c ^ N - C β` over any char-0 field `K`. -/
theorem laurentWidth_pow_sub_ge {K : Type*} [Field K] [CharZero K]
    {c : LaurentPolynomial K} (hc : IsNonconstantLaurent c)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (N - 1) * laurentDeg c ≤ laurentWidth (C α * c ^ N - C β) := by
  have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h])
  by_cases hmin : 0 ≤ laurentMinExp c
  · exact laurentWidth_pow_sub_of_nonneg_min hc hmin hα hβ hN
  · by_cases hmax : laurentMaxExp c ≤ 0
    · have hmin_flip : 0 ≤ laurentMinExp (laurentFlip c) := by
        rw [laurentMinExp_flip]; omega
      have h := laurentWidth_pow_sub_of_nonneg_min (laurentFlip_nonconstant hc) hmin_flip hα hβ hN
      rw [laurentDeg_flip] at h
      have hflip_eq : C α * (laurentFlip c) ^ N - C β = laurentFlip (C α * c ^ N - C β) := by
        simp [map_sub, map_mul, map_pow, laurentFlip_C]
      rw [hflip_eq, laurentWidth_flip] at h
      exact h
    · push Not at hmin hmax
      set D := C α * c ^ N - C β
      have hminN : laurentMinExp (c ^ N) = (N : ℤ) * laurentMinExp c := laurentMinExp_pow hc0 N
      have hmaxN : laurentMaxExp (c ^ N) = (N : ℤ) * laurentMaxExp c := laurentMaxExp_pow hc0 N
      have hminN_neg : (N : ℤ) * laurentMinExp c < 0 :=
        mul_neg_of_pos_of_neg (by exact_mod_cast hN) hmin
      have hmaxN_pos : 0 < (N : ℤ) * laurentMaxExp c :=
        mul_pos (by exact_mod_cast hN) hmax
      have hD_min_ne : D.coeff ((N : ℤ) * laurentMinExp c) ≠ 0 := by
        have hβ0 : (C β : LaurentPolynomial K).coeff ((N : ℤ) * laurentMinExp c) = 0 := by
          rw [LaurentPolynomial.C_apply, ite_eq_right_iff]; intro h; exact absurd h (ne_of_lt hminN_neg)
        rw [show D = C α * c ^ N - C β from rfl, laurent_coeff_sub, laurent_coeff_C_mul, hβ0, sub_zero]
        exact mul_ne_zero hα (by
          rw [← hminN]
          exact Finsupp.mem_support_iff.mp (laurentMinExp_mem_support (pow_ne_zero N hc0)))
      have hD_max_ne : D.coeff ((N : ℤ) * laurentMaxExp c) ≠ 0 := by
        have hβ0 : (C β : LaurentPolynomial K).coeff ((N : ℤ) * laurentMaxExp c) = 0 := by
          rw [LaurentPolynomial.C_apply, ite_eq_right_iff]; intro h; exact absurd h (ne_of_gt hmaxN_pos)
        rw [show D = C α * c ^ N - C β from rfl, laurent_coeff_sub, laurent_coeff_C_mul, hβ0, sub_zero]
        exact mul_ne_zero hα (by
          rw [← hmaxN]
          exact Finsupp.mem_support_iff.mp (laurentMaxExp_mem_support (pow_ne_zero N hc0)))
      have hDmin : laurentMinExp D ≤ (N : ℤ) * laurentMinExp c :=
        laurentMinExp_le_of_mem_support (Finsupp.mem_support_iff.mpr hD_min_ne)
      have hDmax : (N : ℤ) * laurentMaxExp c ≤ laurentMaxExp D :=
        le_laurentMaxExp_of_mem_support (Finsupp.mem_support_iff.mpr hD_max_ne)
      have hdeg_eq : (laurentDeg c : ℤ) = laurentMaxExp c - laurentMinExp c := by
        unfold laurentDeg laurentPoleZero laurentPoleInf
        omega
      have hw := laurentWidth_coe D
      zify [hN]
      rw [hw, hdeg_eq]
      nlinarith

/-! ### 4. Nonsquareness of `c^(2M) - 1` in `FractionRing (LaurentPolynomial K)` for `M ≥ 3` -/

/-- Degree lower bound `(N - 1) * max(deg P, deg Q) ≤ deg(P^N - Q^N)` for coprime
polynomials `P, Q` over a char-0 field not both constant. -/
theorem poly_pow_sub_natDegree_ge {K : Type*} [Field K] [CharZero K]
    {P Q : Polynomial K} (hcop : IsCoprime P Q) {N : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ max P.natDegree Q.natDegree) :
    (N - 1) * max P.natDegree Q.natDegree ≤ (P ^ N - Q ^ N).natDegree := by
  suffices hmain : ∀ A B : Polynomial K, IsCoprime A B → B.natDegree ≤ A.natDegree →
      1 ≤ A.natDegree → (N - 1) * A.natDegree ≤ (A ^ N - B ^ N).natDegree by
    by_cases hle : Q.natDegree ≤ P.natDegree
    · rw [max_eq_left hle]
      exact hmain P Q hcop hle (by rwa [max_eq_left hle] at hd)
    · have hle' : P.natDegree ≤ Q.natDegree := le_of_not_ge hle
      rw [max_eq_right hle']
      have hneg : (P ^ N - Q ^ N).natDegree = (Q ^ N - P ^ N).natDegree := by
        rw [← Polynomial.natDegree_neg, neg_sub]
      rw [hneg]
      exact hmain Q P hcop.symm hle' (by rwa [max_eq_right hle'] at hd)
  intro A B hcopAB hBA hA1
  have hA0 : A ≠ 0 := by intro h; simp [h] at hA1
  by_cases hlt : B.natDegree < A.natDegree
  · have hdeg : (B ^ N).natDegree < (A ^ N).natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]
      exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_right _ (Nat.sub_le N 1)
  · have hEq : B.natDegree = A.natDegree := le_antisymm hBA (le_of_not_gt hlt)
    have hB0 : B ≠ 0 := by intro h; simp [h] at hEq; omega
    by_cases hlc : A.leadingCoeff ^ N ≠ B.leadingCoeff ^ N
    · have hdeg : (A ^ N - B ^ N).natDegree = N * A.natDegree := by
        apply le_antisymm
        · exact le_trans (Polynomial.natDegree_sub_le _ _)
            (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hEq, max_self])
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [Polynomial.coeff_sub]
          have h1 : (A ^ N).coeff (N * A.natDegree) = A.leadingCoeff ^ N := by
            rw [← Polynomial.natDegree_pow, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
          have h2 : (B ^ N).coeff (N * A.natDegree) = B.leadingCoeff ^ N := by
            rw [← hEq, ← Polynomial.natDegree_pow, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
          rw [h1, h2]
          exact sub_ne_zero.mpr hlc
      rw [hdeg]
      exact Nat.mul_le_mul_right _ (Nat.sub_le N 1)
    · push Not at hlc
      set γ := A.leadingCoeff / B.leadingCoeff
      have hB_lc : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
      have hA_lc : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
      have hγ0 : γ ≠ 0 := div_ne_zero hA_lc hB_lc
      have hγN : γ ^ N = 1 := by
        rw [div_pow, hlc, div_self (pow_ne_zero N hB_lc)]
      set R := A - Polynomial.C γ * B
      have hR0 : R ≠ 0 := by
        intro h0
        have hAB : A = Polynomial.C γ * B := sub_eq_zero.mp h0
        rcases hcopAB with ⟨u, v, huv⟩
        rw [hAB] at huv
        have hBdvd : B ∣ 1 := ⟨u * Polynomial.C γ + v, by linear_combination huv.symm⟩
        have hBdeg0 : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hBdvd)
        omega
      have hRlt : R.natDegree < A.natDegree := by
        have hdeg_le : R.natDegree ≤ A.natDegree := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          rw [Polynomial.natDegree_C_mul hγ0, hEq, max_self]
        refine lt_of_le_of_ne hdeg_le ?_
        intro hReq
        have hcoeff : R.coeff A.natDegree = 0 := by
          simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree]
          rw [← hEq, Polynomial.coeff_natDegree]
          simp [γ, div_mul_cancel₀ _ hB_lc]
        have hne : R.coeff A.natDegree ≠ 0 := by
          rw [← hReq]
          exact Polynomial.leadingCoeff_ne_zero.mpr hR0
        exact hne hcoeff
      have hAeq : A = R + Polynomial.C γ * B := by simp [R]
      have hexp : A ^ N - B ^ N =
          ∑ j ∈ Finset.Ico 1 (N + 1),
            Polynomial.C (N.choose j : K) * R ^ j * (Polynomial.C γ * B) ^ (N - j) := by
        rw [hAeq, add_pow]
        have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem]
        have hterm0 : R ^ 0 * (Polynomial.C γ * B) ^ (N - 0) * ↑(N.choose 0) = B ^ N := by
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
            mul_one, mul_pow, ← map_pow, hγN, map_one, one_mul]
        rw [hterm0, add_sub_cancel_left]
        have herase : (Finset.range (N + 1)).erase 0 = Finset.Ico 1 (N + 1) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
        rw [herase]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Polynomial.C_eq_natCast]
        ring
      set dtop := (N - 1) * A.natDegree + R.natDegree
      have htop_ne : (A ^ N - B ^ N).coeff dtop ≠ 0 := by
        rw [hexp, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single 1]
        · rw [Nat.choose_one_right, pow_one, mul_pow, ← map_pow]
          have h1 : Polynomial.C (N : K) * R * (Polynomial.C (γ ^ (N - 1)) * B ^ (N - 1)) =
              Polynomial.C ((N : K) * γ ^ (N - 1)) * (R * B ^ (N - 1)) := by
            rw [map_mul]; ring
          rw [h1, Polynomial.coeff_C_mul]
          have hdegRB : (R * B ^ (N - 1)).natDegree = dtop := by
            rw [Polynomial.natDegree_mul hR0 (pow_ne_zero _ hB0), Polynomial.natDegree_pow, hEq]
            omega
          rw [← hdegRB]
          exact mul_ne_zero
            (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hγ0))
            (Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hR0 (pow_ne_zero _ hB0)))
        · intro j hj hj1
          rw [Finset.mem_Ico] at hj
          have hj2 : 2 ≤ j := by omega
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hle1 : (Polynomial.C (N.choose j : K) * R ^ j * (Polynomial.C γ * B) ^ (N - j)).natDegree ≤
              j * R.natDegree + (N - j) * A.natDegree := by
            calc
              _ ≤ (Polynomial.C (N.choose j : K) * R ^ j).natDegree +
                  ((Polynomial.C γ * B) ^ (N - j)).natDegree := Polynomial.natDegree_mul_le
              _ ≤ (Polynomial.C (N.choose j : K)).natDegree + (R ^ j).natDegree +
                  (N - j) * (Polynomial.C γ * B).natDegree := by
                    gcongr
                    · exact Polynomial.natDegree_mul_le
                    · exact Polynomial.natDegree_pow_le
              _ = j * R.natDegree + (N - j) * A.natDegree := by
                    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow,
                      Polynomial.natDegree_C_mul hγ0, hEq]
          have hlt2 : j * R.natDegree + (N - j) * A.natDegree < dtop := by
            dsimp only [dtop]
            have hjle : j ≤ N := by omega
            have h1 : (j - 1) * R.natDegree < (j - 1) * A.natDegree :=
              Nat.mul_lt_mul_of_pos_left hRlt (by omega)
            zify [hN, hjle, hj2] at h1 ⊢
            nlinarith
          exact lt_of_le_of_lt hle1 hlt2
        · intro h1
          exfalso
          exact h1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      have hge := Polynomial.le_natDegree_of_ne_zero htop_ne
      omega

/-- Elementary polynomial proof that `P^(2M) - Q^(2M) = C α * W^2` has no coprime nonconstant
solution in `Polynomial K` (`CharZero K`, `M ≥ 3`, `α ≠ 0`). -/
theorem poly_pow_sub_not_const_mul_sq {K : Type*} [Field K] [CharZero K]
    {P Q W : Polynomial K} (hcop : IsCoprime P Q) {α : K} (hα : α ≠ 0)
    {M : ℕ} (hM : 3 ≤ M) (hd : 1 ≤ max P.natDegree Q.natDegree) :
    P ^ (2 * M) - Q ^ (2 * M) ≠ Polynomial.C α * W ^ 2 := by
  intro heq
  have hdeg_low : (2 * M - 1) * max P.natDegree Q.natDegree ≤ (P ^ (2 * M) - Q ^ (2 * M)).natDegree :=
    poly_pow_sub_natDegree_ge hcop (by omega) hd
  have hW0 : W ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at heq
    rw [heq, Polynomial.natDegree_zero] at hdeg_low
    have : 1 ≤ (2 * M - 1) * max P.natDegree Q.natDegree :=
      Nat.mul_pos (by omega) (by omega)
    omega
  have hdeg_eq : (P ^ (2 * M) - Q ^ (2 * M)).natDegree = 2 * W.natDegree := by
    rw [heq, Polynomial.natDegree_C_mul hα, Polynomial.natDegree_pow]
  have hderiv := congrArg Polynomial.derivative heq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add] at hderiv
  have h2M : 2 * M - 1 + 1 = 2 * M := by omega
  have hdiv_eq :
      Polynomial.C ((2 * M : ℕ) : K) * Q ^ (2 * M - 1) *
        (Polynomial.derivative P * Q - P * Polynomial.derivative Q) =
      Polynomial.C (2 * α) * W *
        (P * Polynomial.derivative W - Polynomial.C (M : K) * Polynomial.derivative P * W) := by
    simp only [Polynomial.C_eq_natCast] at hderiv
    have h1 : P * (((2 * M : ℕ) : Polynomial K) * P ^ (2 * M - 1) * Polynomial.derivative P -
        ((2 * M : ℕ) : Polynomial K) * Q ^ (2 * M - 1) * Polynomial.derivative Q) -
        ((2 * M : ℕ) : Polynomial K) * Polynomial.derivative P * (P ^ (2 * M) - Q ^ (2 * M)) =
        P * (Polynomial.C α * (((2 : ℕ) : Polynomial K) * W ^ (2 - 1) * Polynomial.derivative W)) -
        ((2 * M : ℕ) : Polynomial K) * Polynomial.derivative P * (Polynomial.C α * W ^ 2) := by
      rw [hderiv, heq]
    have hPpow : P * P ^ (2 * M - 1) = P ^ (2 * M) := by rw [← pow_succ', h2M]
    have hQpow : Q * Q ^ (2 * M - 1) = Q ^ (2 * M) := by rw [← pow_succ', h2M]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Polynomial.C_eq_natCast, map_mul,
      map_ofNat] at h1 ⊢
    linear_combination h1 - (2 * (M : Polynomial K) * Polynomial.derivative P) * hPpow +
      (2 * (M : Polynomial K) * Polynomial.derivative P) * hQpow
  have hWdvd : W ∣ Polynomial.C ((2 * M : ℕ) : K) * Q ^ (2 * M - 1) *
      (Polynomial.derivative P * Q - P * Polynomial.derivative Q) := by
    rw [hdiv_eq]
    exact ⟨Polynomial.C (2 * α) * (P * Polynomial.derivative W -
      Polynomial.C (M : K) * Polynomial.derivative P * W), by ring⟩
  have hcopWQ : IsCoprime W Q := by
    have hcopPQ2M : IsCoprime (P ^ (2 * M)) Q := hcop.pow_left
    rcases hcopPQ2M with ⟨u, v, huv⟩
    have hQpow : Q ∣ Q ^ (2 * M) := dvd_pow_self Q (by omega)
    rcases hQpow with ⟨q0, hq0⟩
    refine ⟨u * Polynomial.C α * W, u * q0 + v, ?_⟩
    have h1 : P ^ (2 * M) = Polynomial.C α * W ^ 2 + Q * q0 := by
      rw [← hq0]; linear_combination heq
    linear_combination huv - u * h1
  have hcopWQpow : IsCoprime W (Q ^ (2 * M - 1)) := hcopWQ.pow_right
  have h2M_unit : IsUnit (Polynomial.C ((2 * M : ℕ) : K)) :=
    IsUnit.map Polynomial.C (Ne.isUnit (Nat.cast_ne_zero.mpr (by omega)))
  have hcopW2M : IsCoprime W (Polynomial.C ((2 * M : ℕ) : K)) := by
    rcases h2M_unit with ⟨u, hu⟩
    exact ⟨0, (u⁻¹ : (Polynomial K)ˣ), by rw [← hu]; simp⟩
  have hWdvd_wr : W ∣ Polynomial.derivative P * Q - P * Polynomial.derivative Q :=
    (hcopW2M.mul_right hcopWQpow).dvd_of_dvd_mul_left (by simpa [mul_assoc] using hWdvd)
  have hwr_ne : Polynomial.derivative P * Q - P * Polynomial.derivative Q ≠ 0 := by
    intro h0
    have hPQ' : Polynomial.derivative P * Q = P * Polynomial.derivative Q := sub_eq_zero.mp h0
    have hPdvd : P ∣ Polynomial.derivative P := hcop.dvd_of_dvd_mul_right ⟨Polynomial.derivative Q, hPQ'⟩
    have hQdvd : Q ∣ Polynomial.derivative Q :=
      hcop.symm.dvd_of_dvd_mul_right ⟨Polynomial.derivative P, by linear_combination hPQ'.symm⟩
    have hP'0 : Polynomial.derivative P = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hPdvd hne
      have hlt : (Polynomial.derivative P).natDegree < P.natDegree := by
        have hPpos : 1 ≤ P.natDegree := by
          by_contra hlt1
          have hPdeg0 : P.natDegree = 0 := by omega
          exact hne (Polynomial.derivative_eq_zero.mpr hPdeg0)
        have hdl := Polynomial.natDegree_derivative_le P
        omega
      omega
    have hQ'0 : Polynomial.derivative Q = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hQdvd hne
      have hlt : (Polynomial.derivative Q).natDegree < Q.natDegree := by
        have hQpos : 1 ≤ Q.natDegree := by
          by_contra hlt1
          have hQdeg0 : Q.natDegree = 0 := by omega
          exact hne (Polynomial.derivative_eq_zero.mpr hQdeg0)
        have hdl := Polynomial.natDegree_derivative_le Q
        omega
      omega
    have hPdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp hP'0
    have hQdeg0 : Q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hQ'0
    rw [hPdeg0, hQdeg0, max_self] at hd
    omega
  have hW_deg : W.natDegree ≤ (Polynomial.derivative P * Q - P * Polynomial.derivative Q).natDegree :=
    Polynomial.natDegree_le_of_dvd hWdvd_wr hwr_ne
  have hwr_deg : (Polynomial.derivative P * Q - P * Polynomial.derivative Q).natDegree ≤
      2 * max P.natDegree Q.natDegree - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have := Polynomial.natDegree_derivative_le (p := P)
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have := Polynomial.natDegree_derivative_le (p := Q)
      omega
  have h5d : 5 * max P.natDegree Q.natDegree ≤ (2 * M - 1) * max P.natDegree Q.natDegree :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Nonsquareness of `c^(2M) - 1` in `FractionRing (LaurentPolynomial K)` for `M ≥ 3`. -/
theorem laurent_pow_sub_one_not_square {K : Type*} [Field K] [CharZero K]
    {c : LaurentPolynomial K} (hc : IsNonconstantLaurent c) {M : ℕ} (hM : 3 ≤ M) :
    ¬ IsSquare (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K))
      (c ^ (2 * M) - 1)) := by
  classical
  rintro ⟨z, hz⟩
  have hX_ne : algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
  let ι : LaurentPolynomial K →+* FractionRing (Polynomial K) :=
    LaurentPolynomial.eval₂
      ((algebraMap (Polynomial K) (FractionRing (Polynomial K))).comp Polynomial.C)
      (Units.mk0 _ hX_ne)
  have hι_toLaurent : ∀ q : Polynomial K,
      ι q.toLaurent = algebraMap (Polynomial K) (FractionRing (Polynomial K)) q := by
    intro q
    simp only [ι, LaurentPolynomial.eval₂_toLaurent, Units.val_mk0]
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow]
      rfl
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    obtain ⟨P, hP, _, _⟩ := laurent_shift_to_poly hf0
    have hP0 : ι P.toLaurent = 0 := by rw [hP, map_mul, hf, mul_zero]
    rw [hι_toLaurent] at hP0
    have hPq0 : P = 0 :=
      (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))) (hP0.trans (map_zero _).symm)
    rw [hPq0, map_zero] at hP
    exact hf0 ((mul_eq_zero.mp hP.symm).resolve_left (laurent_T_ne_zero _))
  let Φ : FractionRing (LaurentPolynomial K) →+* FractionRing (Polynomial K) :=
    IsFractionRing.lift hι_inj
  have hΦc : Φ (algebraMap _ _ (c ^ (2 * M) - 1)) = (Φ z) ^ 2 := by
    rw [hz, map_mul, sq]
  rw [IsFractionRing.lift_algebraMap] at hΦc
  obtain ⟨P0, Q0, hQ0, hc_eq⟩ := IsFractionRing.div_surjective (A := Polynomial K) (ι c)
  obtain ⟨W0, R0, hR0, hz_eq⟩ := IsFractionRing.div_surjective (A := Polynomial K) (Φ z)
  have hQ0_ne : Q0 ≠ 0 := nonZeroDivisors.ne_zero hQ0
  have hR0_ne : R0 ≠ 0 := nonZeroDivisors.ne_zero hR0
  set gPQ : Polynomial K := EuclideanDomain.gcd P0 Q0
  have hgPQ_ne : gPQ ≠ 0 := fun h => hQ0_ne (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨P, hPeq⟩ := EuclideanDomain.gcd_dvd_left P0 Q0
  obtain ⟨Q, hQeq⟩ := EuclideanDomain.gcd_dvd_right P0 Q0
  have hQ_ne : Q ≠ 0 := fun h => hQ0_ne (by rw [hQeq, h, mul_zero])
  have hcopPQ : IsCoprime P Q := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P0 Q0
    refine ⟨EuclideanDomain.gcdA P0 Q0, EuclideanDomain.gcdB P0 Q0, ?_⟩
    apply mul_left_cancel₀ hgPQ_ne
    calc
      gPQ * (EuclideanDomain.gcdA P0 Q0 * P + EuclideanDomain.gcdB P0 Q0 * Q)
          = (gPQ * P) * EuclideanDomain.gcdA P0 Q0 + (gPQ * Q) * EuclideanDomain.gcdB P0 Q0 := by ring
      _ = P0 * EuclideanDomain.gcdA P0 Q0 + Q0 * EuclideanDomain.gcdB P0 Q0 := by rw [← hPeq, ← hQeq]
      _ = gPQ * 1 := by rw [← hbez, mul_one]
  have hιc_PQ : ι c = algebraMap _ _ P / algebraMap _ _ Q := by
    have hPeq' : P0 = gPQ * P := hPeq
    have hQeq' : Q0 = gPQ * Q := hQeq
    rw [← hc_eq, hPeq', hQeq', map_mul, map_mul]
    have hg0 : algebraMap (Polynomial K) (FractionRing (Polynomial K)) gPQ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hgPQ_ne
    exact mul_div_mul_left _ _ hg0
  set gWR : Polynomial K := EuclideanDomain.gcd W0 R0
  have hgWR_ne : gWR ≠ 0 := fun h => hR0_ne (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨W, hWeq⟩ := EuclideanDomain.gcd_dvd_left W0 R0
  obtain ⟨R, hReq⟩ := EuclideanDomain.gcd_dvd_right W0 R0
  have hR_ne : R ≠ 0 := fun h => hR0_ne (by rw [hReq, h, mul_zero])
  have hcopWR : IsCoprime W R := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab W0 R0
    refine ⟨EuclideanDomain.gcdA W0 R0, EuclideanDomain.gcdB W0 R0, ?_⟩
    apply mul_left_cancel₀ hgWR_ne
    calc
      gWR * (EuclideanDomain.gcdA W0 R0 * W + EuclideanDomain.gcdB W0 R0 * R)
          = (gWR * W) * EuclideanDomain.gcdA W0 R0 + (gWR * R) * EuclideanDomain.gcdB W0 R0 := by ring
      _ = W0 * EuclideanDomain.gcdA W0 R0 + R0 * EuclideanDomain.gcdB W0 R0 := by rw [← hWeq, ← hReq]
      _ = gWR * 1 := by rw [← hbez, mul_one]
  have hΦz_WR : Φ z = algebraMap _ _ W / algebraMap _ _ R := by
    have hWeq' : W0 = gWR * W := hWeq
    have hReq' : R0 = gWR * R := hReq
    rw [← hz_eq, hWeq', hReq', map_mul, map_mul]
    have hg0 : algebraMap (Polynomial K) (FractionRing (Polynomial K)) gWR ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hgWR_ne
    exact mul_div_mul_left _ _ hg0
  have hpoly_eq : R ^ 2 * (P ^ (2 * M) - Q ^ (2 * M)) = Q ^ (2 * M) * W ^ 2 := by
    apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
    rw [map_mul, map_sub, map_pow, map_pow, map_pow, map_mul, map_pow, map_pow]
    have hQmap : algebraMap (Polynomial K) (FractionRing (Polynomial K)) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ_ne
    have hRmap : algebraMap (Polynomial K) (FractionRing (Polynomial K)) R ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hR_ne
    rw [map_sub, map_pow, map_one, hιc_PQ, hΦz_WR] at hΦc
    rw [div_pow, div_pow] at hΦc
    have h1 := congrArg (fun t => t * (algebraMap _ _ Q ^ (2 * M) * algebraMap _ _ R ^ 2)) hΦc
    field_simp [hQmap, hRmap] at h1
    linear_combination h1
  have hcop_sub : IsCoprime (P ^ (2 * M) - Q ^ (2 * M)) (Q ^ (2 * M)) := by
    rcases (hcopPQ.pow_left (m := 2 * M)).pow_right (n := 2 * M) with ⟨u, v, huv⟩
    exact ⟨u, u + v, by linear_combination huv⟩
  have hR2_dvd : R ^ 2 ∣ Q ^ (2 * M) :=
    (hcopWR.pow_left (m := 2)).pow_right (n := 2) |>.symm.dvd_of_dvd_mul_right
      ⟨P ^ (2 * M) - Q ^ (2 * M), hpoly_eq.symm⟩
  have hQ2M_dvd : Q ^ (2 * M) ∣ R ^ 2 :=
    hcop_sub.symm.dvd_of_dvd_mul_right ⟨W ^ 2, hpoly_eq⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hR2_dvd hQ2M_dvd
  obtain ⟨α, hα0, huC⟩ : ∃ α : K, α ≠ 0 ∧ (u : Polynomial K) = Polynomial.C α := by
    have hu_unit : IsUnit (u : Polynomial K) := u.isUnit
    rw [Polynomial.isUnit_iff] at hu_unit
    rcases hu_unit with ⟨α, hαu, hC⟩
    exact ⟨α, hαu.ne_zero, hC.symm⟩
  have hfinal : P ^ (2 * M) - Q ^ (2 * M) = Polynomial.C α * W ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hR_ne)
    calc
      R ^ 2 * (P ^ (2 * M) - Q ^ (2 * M)) = Q ^ (2 * M) * W ^ 2 := hpoly_eq
      _ = (R ^ 2 * Polynomial.C α) * W ^ 2 := by rw [← huC, ← hu]
      _ = R ^ 2 * (Polynomial.C α * W ^ 2) := by ring
  have hd : 1 ≤ max P.natDegree Q.natDegree := by
    by_contra h0
    have hP0 : P.natDegree = 0 := by omega
    have hQ0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.eq_C_of_natDegree_eq_zero hQ0] at hιc_PQ
    apply hc (P.coeff 0 / Q.coeff 0)
    apply hι_inj
    rw [hιc_PQ]
    simp [ι, map_div₀]
  exact poly_pow_sub_not_const_mul_sq hcopPQ hα0 hM hd hfinal

/-- Section 5.1 Laurent width and nonsquareness theorem (`CLAIM_MAP.tsv` declaration 2). -/
theorem laurent_nonsquare_and_width_lower_bound :
    (∀ {K : Type u} [Field K] (f g : LaurentPolynomial K),
      f ≠ 0 → g ≠ 0 → laurentWidth (f * g) = laurentWidth f + laurentWidth g) ∧
    (∀ {K : Type u} [Field K] (f g : LaurentPolynomial K),
      f ∣ g → g ≠ 0 → laurentWidth f ≤ laurentWidth g) ∧
    (∀ {K : Type u} [Field K] [CharZero K] (c : LaurentPolynomial K) (M : ℕ),
      IsNonconstantLaurent c → 3 ≤ M →
      (2 * M - 1) * laurentDeg c ≤ laurentWidth (c ^ (2 * M) - 1)) ∧
    (∀ {K : Type u} [Field K] [CharZero K] (c : LaurentPolynomial K),
      IsNonconstantLaurent c →
      0 < laurentWidth (c ^ 4 - 1) ∧ 0 < laurentWidth (4 * c ^ 4 - 5)) ∧
    (∀ {K : Type u} [Field K] [CharZero K] (c : LaurentPolynomial K) (M : ℕ),
      IsNonconstantLaurent c → 3 ≤ M →
      ¬ IsSquare (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K))
        (c ^ (2 * M) - 1))) := by
  refine ⟨fun f g hf hg => laurentWidth_mul hf hg,
          fun f g hd hg => laurentWidth_le_of_dvd hd hg,
          ?_, ?_, ?_⟩
  · intro K _ _ c M hc hM
    have h := laurentWidth_pow_sub_ge hc (one_ne_zero : (1 : K) ≠ 0) one_ne_zero (N := 2 * M) (by omega)
    simpa using h
  · intro K _ _ c hc
    have hdeg := laurentDeg_pos_of_nonconstant hc
    have h1 := laurentWidth_pow_sub_ge hc (one_ne_zero : (1 : K) ≠ 0) one_ne_zero (N := 4) (by omega)
    have h2 := laurentWidth_pow_sub_ge hc (by norm_num : (4 : K) ≠ 0) (by norm_num : (5 : K) ≠ 0) (N := 4) (by omega)
    have h4 : (C (4 : K) * c ^ 4 - C (5 : K)) = 4 * c ^ 4 - 5 := by simp [map_ofNat]
    rw [h4] at h2
    simp only [map_one, one_mul] at h1
    constructor <;> omega
  · intro K _ _ c M hc hM
    exact laurent_pow_sub_one_not_square hc hM

end PeriodFieldH10

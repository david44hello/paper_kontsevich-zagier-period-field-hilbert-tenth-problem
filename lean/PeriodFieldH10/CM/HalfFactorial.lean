/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Ordinary Units, Additive CM-Weight Half-Factoriality, and Non-UFD Obstruction

Unconditional pure-Mathlib proofs of the ring-theoretic and factorization engines of
Sections 4.1--4.2:
1. Polynomial-embedding ordinary unit theorem: any `k`-algebra whose finite subsets embed
   into polynomial rings `MvPolynomial (Fin N) k` over a field `k` has `Rˣ = kˣ`.
2. Additive CM-weight half-factoriality on divisors of `π^r`, atomicity of weight-1
   divisors, and exact length-2 factorizations of `π`.
3. Non-UFD obstruction: any nonzero element with infinitely many pairwise non-associate
   irreducible divisors precludes `UniqueFactorizationMonoid R`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open scoped BigOperators

/-! ### Private Helpers for Polynomial-Embedding Ordinary Unit Theorem -/

private lemma mvPoly_eq_C_of_mul_eq_one {k : Type u} [Field k] {N : ℕ}
    {p q : MvPolynomial (Fin N) k} (hpq : p * q = 1) :
    p = MvPolynomial.C (p.coeff 0) := by
  classical
  have hzero_exp : ∀ m ∈ p.support, ∀ i : Fin N, m i = 0 := by
    intro m hm i
    let φ : MvPolynomial (Fin N) k →+* Polynomial (MvPolynomial (Fin N) k) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun j => if j = i then Polynomial.C (MvPolynomial.X i) * Polynomial.X
                  else Polynomial.C (MvPolynomial.X j))
    have hφ_mon : ∀ (d : Fin N →₀ ℕ) (c : k),
        φ (MvPolynomial.monomial d c) =
          Polynomial.monomial (d i) (MvPolynomial.monomial d c) := by
      intro d c
      rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
      have hC : φ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
        simp [φ]
      rw [hC]
      have hprod : ∏ x ∈ d.support, φ (MvPolynomial.X x) ^ d x =
          Polynomial.monomial (d i) (∏ x ∈ d.support, MvPolynomial.X x ^ d x) := by
        have hterm : ∀ x ∈ d.support, φ (MvPolynomial.X x) ^ d x =
            if x = i then Polynomial.monomial (d i) (MvPolynomial.X i ^ d i)
            else Polynomial.C (MvPolynomial.X x ^ d x) := by
          intro x _
          by_cases hxi : x = i
          · subst hxi
            simp only [φ, MvPolynomial.eval₂Hom_X', ↓reduceIte, mul_pow, ← map_pow]
            rw [Polynomial.C_mul_X_pow_eq_monomial]
          · simp only [φ, MvPolynomial.eval₂Hom_X', hxi, ↓reduceIte, ← map_pow]
        rw [Finset.prod_congr rfl hterm]
        by_cases hi : i ∈ d.support
        · rw [← Finset.mul_prod_erase d.support
            (fun x : Fin N =>
              if x = i then Polynomial.monomial (d i) ((MvPolynomial.X i : MvPolynomial (Fin N) k) ^ d i)
              else Polynomial.C ((MvPolynomial.X x : MvPolynomial (Fin N) k) ^ d x)) hi]
          simp only [↓reduceIte]
          have hrest : ∏ x ∈ d.support.erase i,
              (if x = i then Polynomial.monomial (d i) ((MvPolynomial.X i : MvPolynomial (Fin N) k) ^ d i)
               else Polynomial.C ((MvPolynomial.X x : MvPolynomial (Fin N) k) ^ d x)) =
              Polynomial.C (∏ x ∈ d.support.erase i, (MvPolynomial.X x : MvPolynomial (Fin N) k) ^ d x) := by
            rw [map_prod]
            refine Finset.prod_congr rfl ?_
            intro x hx
            have hne : x ≠ i := (Finset.mem_erase.mp hx).1
            simp [hne]
          rw [hrest, Polynomial.monomial_mul_C,
            ← Finset.mul_prod_erase d.support (fun x => (MvPolynomial.X x : MvPolynomial (Fin N) k) ^ d x) hi]
        · have hdi0 : d i = 0 := Finsupp.notMem_support_iff.mp hi
          have hrest : ∏ x ∈ d.support,
              (if x = i then Polynomial.monomial (d i) ((MvPolynomial.X i : MvPolynomial (Fin N) k) ^ d i)
               else Polynomial.C ((MvPolynomial.X x : MvPolynomial (Fin N) k) ^ d x)) =
              Polynomial.C (∏ x ∈ d.support, (MvPolynomial.X x : MvPolynomial (Fin N) k) ^ d x) := by
            rw [map_prod]
            refine Finset.prod_congr rfl ?_
            intro x hx
            have hne : x ≠ i := fun h => hi (h ▸ hx)
            simp [hne]
          rw [hrest, hdi0, Polynomial.monomial_zero_left]
      simp only [map_pow]
      rw [hprod, Polynomial.C_mul_monomial]
    have hφ_sum : φ p = ∑ d ∈ p.support, Polynomial.monomial (d i) (MvPolynomial.monomial d (p.coeff d)) := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun d _ => hφ_mon d (p.coeff d))
    have hcoeff_ne : (φ p).coeff (m i) ≠ 0 := by
      rw [hφ_sum, Polynomial.finsetSum_coeff]
      intro h0
      have hm0 := congrArg (fun f : MvPolynomial (Fin N) k => f.coeff m) h0
      rw [MvPolynomial.coeff_sum] at hm0
      have hterm : ∀ d ∈ p.support,
          ((Polynomial.monomial (d i) (MvPolynomial.monomial d (p.coeff d))).coeff (m i)).coeff m =
          if d = m then p.coeff m else 0 := by
        intro d _
        by_cases hdm : d = m
        · subst hdm
          simp [MvPolynomial.coeff_monomial]
        · by_cases hdi : d i = m i
          · simp only [Polynomial.coeff_monomial, hdi, ↓reduceIte, MvPolynomial.coeff_monomial, hdm]
          · simp only [Polynomial.coeff_monomial, hdi, ↓reduceIte, hdm, AddMonoidAlgebra.coeff_zero,
              Finsupp.zero_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hm0
      simp only [hm, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm0
      exact (MvPolynomial.mem_support_iff.mp hm) hm0
    have hdeg_ge : m i ≤ (φ p).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hmul1 : φ p * φ q = 1 := by rw [← map_mul, hpq, map_one]
    have hφp_ne : φ p ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
    have hφq_ne : φ q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul1; exact zero_ne_one hmul1
    have hdeg_add : (φ p).natDegree + (φ q).natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hφp_ne hφq_ne, hmul1, Polynomial.natDegree_one]
    omega
  ext m
  by_cases hm0 : m = 0
  · subst hm0
    simp [MvPolynomial.coeff_C]
  · simp only [MvPolynomial.coeff_C, Ne.symm hm0, ↓reduceIte]
    by_contra hne
    have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    apply hm0
    ext i
    exact hzero_exp m hmem i

/-! ### Private Helpers for CMWeightData -/

private lemma cmWeight_one {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (W : CMWeightData k R) : W.cmWeight 1 = 0 :=
  (W.cmWeight_zero_iff 1 ⟨0, by rw [pow_zero]⟩).mpr isUnit_one

private lemma cmWeight_pi_pow {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (W : CMWeightData k R) : ∀ r : ℕ, W.cmWeight (W.piVal ^ r) = 2 * r := by
  intro r
  induction r with
  | zero =>
    rw [pow_zero, mul_zero]
    exact cmWeight_one W
  | succ r ih =>
    rw [pow_succ, W.cmWeight_mul _ _ ⟨r, dvd_refl _⟩ ⟨1, by rw [pow_one]⟩, ih, W.cmWeight_pi]
    omega

private lemma cmWeight_of_irreducible {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (W : CMWeightData k R) {r : ℕ} {f : R}
    (hf_dvd : f ∣ W.piVal ^ r) (hf_irr : Irreducible f) : W.cmWeight f = 1 := by
  have hne0 : W.cmWeight f ≠ 0 := by
    intro h0
    exact hf_irr.not_isUnit ((W.cmWeight_zero_iff f ⟨r, hf_dvd⟩).mp h0)
  have hlt2 : ¬ 2 ≤ W.cmWeight f := fun h2 =>
    W.cmWeight_reducible_of_ge_two r f hf_dvd h2 hf_irr
  omega

private lemma cmWeight_prod_irreducibles {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (W : CMWeightData k R) {r : ℕ} :
    ∀ fs : List R, fs.prod ∣ W.piVal ^ r → (∀ f ∈ fs, Irreducible f) →
      W.cmWeight fs.prod = fs.length := by
  intro fs
  induction fs with
  | nil =>
    intro _ _
    simp [cmWeight_one W]
  | cons f tl ih =>
    intro hdvd hirr
    rw [List.prod_cons] at hdvd ⊢
    have hf_dvd : f ∣ W.piVal ^ r := dvd_trans (dvd_mul_right f tl.prod) hdvd
    have htl_dvd : tl.prod ∣ W.piVal ^ r := dvd_trans (dvd_mul_left tl.prod f) hdvd
    have hf_irr : Irreducible f := hirr f List.mem_cons_self
    have htl_irr : ∀ g ∈ tl, Irreducible g := fun g hg => hirr g (List.mem_cons_of_mem f hg)
    rw [W.cmWeight_mul f tl.prod ⟨r, hf_dvd⟩ ⟨r, htl_dvd⟩,
      cmWeight_of_irreducible W hf_dvd hf_irr, ih htl_dvd htl_irr]
    simp [add_comm]

/-! ### Declaration 8: Ordinary Units, Half-Factoriality, Atomicity, and Non-UFD -/

/-- Sections 4.1--4.2 (Polynomial-embedding ordinary unit theorem, additive CM-weight
atomicity, half-factoriality on divisors of `π^r`, length-2 factorizations of `π`,
and non-UFD / non-FFD obstruction). -/
theorem cm_weight_half_factoriality_atomicity_and_non_ufd :
    (∀ {k R : Type u} [Field k] [CommRing R] [Algebra k R],
      (∀ S : Finset R, ∃ (N : ℕ) (A : Subalgebra k R) (φ : A →ₐ[k] MvPolynomial (Fin N) k),
        (∀ x ∈ S, x ∈ A) ∧ Function.Injective φ) →
      ∀ u : R, IsUnit u ↔ ∃ c : k, c ≠ 0 ∧ algebraMap k R c = u) ∧
    (∀ {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
      (W : CMWeightData k R),
      (∀ r : ℕ, ∀ a b : R, a * b = W.piVal ^ r →
        W.cmWeight a + W.cmWeight b = 2 * r ∧ W.cmWeight a ≤ 2 * r) ∧
      (∀ r : ℕ, ∀ p : R, p ∣ W.piVal ^ r → W.cmWeight p = 1 → Irreducible p) ∧
      (∀ r : ℕ, ∀ a : R, a ∣ W.piVal ^ r →
        ∀ (u : R) (fs : List R), IsUnit u → (∀ f ∈ fs, Irreducible f) →
          a = u * fs.prod → fs.length = W.cmWeight a) ∧
      (∀ (u : R) (fs : List R), IsUnit u → (∀ f ∈ fs, Irreducible f) →
        W.piVal = u * fs.prod → fs.length = 2)) ∧
    (∀ {R : Type u} [CommRing R] [IsDomain R] (x : R),
      x ≠ 0 → HasInfinitelyManyNonAssocDivisors x → ¬ UniqueFactorizationMonoid R) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Polynomial-embedding ordinary unit theorem `Rˣ = kˣ`
    intro k R _ _ _ hembed u
    constructor
    · intro hu
      classical
      obtain ⟨v, huv⟩ := hu.exists_right_inv
      obtain ⟨N, A, φ, hmem, hinj⟩ := hembed ({u, v} : Finset R)
      have huA : u ∈ A := hmem u (by simp)
      have hvA : v ∈ A := hmem v (by simp)
      let p : MvPolynomial (Fin N) k := φ ⟨u, huA⟩
      let q : MvPolynomial (Fin N) k := φ ⟨v, hvA⟩
      have hpq : p * q = 1 := by
        dsimp only [p, q]
        rw [← map_mul]
        have h1 : (⟨u, huA⟩ : A) * ⟨v, hvA⟩ = 1 := Subtype.ext huv
        rw [h1, map_one]
      have hpC : p = MvPolynomial.C (p.coeff 0) := mvPoly_eq_C_of_mul_eq_one hpq
      have hφ_eq : φ ⟨u, huA⟩ = φ (algebraMap k A (p.coeff 0)) := by
        change p = φ (algebraMap k A (p.coeff 0))
        rw [AlgHom.commutes]
        exact hpC
      have hu_eq : algebraMap k R (p.coeff 0) = u := by
        have hA_eq := hinj hφ_eq
        exact (congrArg Subtype.val hA_eq).symm
      have hc_ne : p.coeff 0 ≠ 0 := by
        intro hc0
        rw [hc0, map_zero] at hpC
        rw [hpC, zero_mul] at hpq
        exact zero_ne_one hpq
      exact ⟨p.coeff 0, hc_ne, hu_eq⟩
    · rintro ⟨c, hc, rfl⟩
      exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap k R)
  · -- Part 2: Additive CM-weight half-factoriality and atomicity
    intro k R _ _ _ _ W
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (2a) `a * b = π^r → cmWeight a + cmWeight b = 2r ∧ cmWeight a ≤ 2r`
      intro r a b hab
      have ha : a ∣ W.piVal ^ r := ⟨b, hab.symm⟩
      have hb : b ∣ W.piVal ^ r := ⟨a, by rw [mul_comm]; exact hab.symm⟩
      have hsum : W.cmWeight a + W.cmWeight b = 2 * r := by
        rw [← W.cmWeight_mul a b ⟨r, ha⟩ ⟨r, hb⟩, hab, cmWeight_pi_pow W r]
      exact ⟨hsum, by omega⟩
    · -- (2b) Weight-1 divisor is irreducible
      intro r p hp hw1
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := (W.cmWeight_zero_iff p ⟨r, hp⟩).mpr hu
        omega
      · intro x y hxy
        have hx : x ∣ W.piVal ^ r := dvd_trans ⟨y, hxy⟩ hp
        have hy : y ∣ W.piVal ^ r := dvd_trans ⟨x, by rw [mul_comm]; exact hxy⟩ hp
        have hsum : W.cmWeight x + W.cmWeight y = 1 := by
          rw [← W.cmWeight_mul x y ⟨r, hx⟩ ⟨r, hy⟩, ← hxy, hw1]
        rcases (by omega : W.cmWeight x = 0 ∨ W.cmWeight y = 0) with hx0 | hy0
        · left; exact (W.cmWeight_zero_iff x ⟨r, hx⟩).mp hx0
        · right; exact (W.cmWeight_zero_iff y ⟨r, hy⟩).mp hy0
    · -- (2c) Exact length `fs.length = W.cmWeight a`
      intro r a ha u fs hu hirr hprod
      have hu_dvd : u ∣ W.piVal ^ 0 := by rw [pow_zero]; exact hu.dvd
      have hu_w : W.cmWeight u = 0 := (W.cmWeight_zero_iff u ⟨0, hu_dvd⟩).mpr hu
      have hfs_dvd : fs.prod ∣ W.piVal ^ r := dvd_trans ⟨u, by rw [mul_comm]; exact hprod⟩ ha
      have hwa : W.cmWeight a = W.cmWeight u + W.cmWeight fs.prod := by
        rw [hprod]
        exact W.cmWeight_mul u fs.prod ⟨0, hu_dvd⟩ ⟨r, hfs_dvd⟩
      rw [hwa, hu_w, zero_add, cmWeight_prod_irreducibles W fs hfs_dvd hirr]
    · -- (2d) Exact length `2` for `π`
      intro u fs hu hirr hprod
      have hpi_dvd : W.piVal ∣ W.piVal ^ 1 := by rw [pow_one]
      have hu_dvd : u ∣ W.piVal ^ 0 := by rw [pow_zero]; exact hu.dvd
      have hu_w : W.cmWeight u = 0 := (W.cmWeight_zero_iff u ⟨0, hu_dvd⟩).mpr hu
      have hfs_dvd : fs.prod ∣ W.piVal ^ 1 := dvd_trans ⟨u, by rw [mul_comm]; exact hprod⟩ hpi_dvd
      have hwa : W.cmWeight W.piVal = W.cmWeight u + W.cmWeight fs.prod := by
        rw [hprod]
        exact W.cmWeight_mul u fs.prod ⟨0, hu_dvd⟩ ⟨1, hfs_dvd⟩
      rw [W.cmWeight_pi, hu_w, zero_add, cmWeight_prod_irreducibles W fs hfs_dvd hirr] at hwa
      exact hwa.symm
  · -- Part 3: Non-UFD obstruction
    intro R _ _ x hx hinf hUFM
    classical
    rcases hinf with ⟨f, hfdvd, hfirr, hnonassoc⟩
    obtain ⟨F, hFirr, hFprod⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx
    have hmatch : ∀ n : ℕ, ∃ p : {p : R // p ∈ F}, Associated (f n) p.1 := by
      intro n
      have hprime : Prime (f n) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hfirr n)
      have hfdvd_prod : f n ∣ F.prod := dvd_trans (hfdvd n) hFprod.dvd'
      obtain ⟨p, hpF, hfn_p⟩ := hprime.exists_mem_multiset_dvd hfdvd_prod
      have hpirr : Irreducible p := (hFirr p hpF).irreducible
      rcases hfn_p with ⟨c, rfl⟩
      rcases hpirr.isUnit_or_isUnit rfl with huf | huc
      · exact absurd huf (hfirr n).not_isUnit
      · exact ⟨⟨f n * c, hpF⟩, ⟨huc.unit, rfl⟩⟩
    choose g hg using hmatch
    have : Finite {p : R // p ∈ F} := by
      let e : {p : R // p ∈ F} ↪ {p : R // p ∈ F.toFinset} :=
        ⟨fun p => ⟨p.1, Multiset.mem_toFinset.mpr p.2⟩,
          fun a b h => Subtype.ext (congrArg (fun q : {p : R // p ∈ F.toFinset} => q.1) h)⟩
      exact Finite.of_injective e e.injective
    obtain ⟨m, n, hmn, hgeq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hassoc : Associated (f m) (f n) := by
      have hm := hg m
      have hn := hg n
      rw [hgeq] at hm
      exact hm.trans hn.symm
    exact hnonassoc m n hmn hassoc

end PeriodFieldH10

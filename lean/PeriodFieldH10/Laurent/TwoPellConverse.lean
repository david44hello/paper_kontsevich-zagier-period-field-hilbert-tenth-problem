/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Laurent.PellForward
public import PeriodFieldH10.Laurent.Chebyshev
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

/-!
# Unconditional Uniform Exponent-4 Laurent Two-Pell Theorem (Theorem 1.3(1) & Theorem 5.1)

Complete pure-Mathlib proof of `thm_laurent_two_pell_single_fold_Z_and_N` with zero
external inputs:
1. Formal derivative `laurentDeriv` on `LaurentPolynomial K` with product, power, flip,
   and support-bound rules.
2. Formal Laurent series `HahnSeries ℤ K`: formal derivative `seriesDeriv`, logarithmic
   derivative order/residue theorem (`order (u'/u) ≥ -1`, `coeff (-1) (u'/u) = u.order`),
   constructive square root for any even-order series over `IsAlgClosed K`, `CharZero K`,
   and the doubling embedding `embedSq : K[ξ, ξ⁻¹] ↪ K((t))` (`ξ ↦ t^2`).
3. Differential width bound `laurentWidth R₀ ≤ 4 * laurentDeg c + laurentDeg n`, forcing
   `R₀ = 0` and constancy of `n` from the sharp `M = 4` inequality `6 d < 7 d`.
4. Residue rationality `n = p / q`, Bezout + Chebyshev power formula + `chebyshev_laurent_root_exclusion`
   forcing `q = 1`, positive sign from evaluation at a root of `b - 1`, and uniqueness of
   `(X, Y, H₀, J)`.
5. Natural-number test via evaluation at a root of `4 b - 5` and `pell_eval_five_fourths_int`,
   lifted via `LaurentEmbeddable R a` to every char-0 domain `R`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open LaurentPolynomial

/-! ### 1. Formal Derivative on `LaurentPolynomial K` -/

/-- Formal derivative on `LaurentPolynomial K`: `d/dξ (∑ a_k ξ^k) = ∑ k a_k ξ^{k-1}`. -/
noncomputable def laurentDeriv {K : Type*} [CommRing K] (f : LaurentPolynomial K) :
    LaurentPolynomial K :=
  ∑ k ∈ f.coeff.support, C (f.coeff k * (k : K)) * T (k - 1)

theorem laurentDeriv_coeff {K : Type*} [CommRing K] (f : LaurentPolynomial K) (k : ℤ) :
    (laurentDeriv f).coeff k = ((k + 1 : ℤ) : K) * f.coeff (k + 1) := by
  unfold laurentDeriv
  rw [laurent_coeff_sum]
  by_cases hmem : k + 1 ∈ f.coeff.support
  · rw [Finset.sum_eq_single (k + 1)]
    · rw [laurent_coeff_C_mul_T, show k + 1 - 1 = k by omega]
      simp [mul_comm]
    · intro j _ hj
      rw [laurent_coeff_C_mul_T, ite_eq_right_iff]; intro h; omega
    · intro h; exact absurd hmem h
  · have h0 : f.coeff (k + 1) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hjne : j ≠ k + 1 := fun h => hmem (h ▸ hj)
    rw [laurent_coeff_C_mul_T, ite_eq_right_iff]; intro h; omega

@[simp] theorem laurentDeriv_add {K : Type*} [CommRing K] (f g : LaurentPolynomial K) :
    laurentDeriv (f + g) = laurentDeriv f + laurentDeriv g := by
  ext k; simp [laurentDeriv_coeff, mul_add]

@[simp] theorem laurentDeriv_sub {K : Type*} [CommRing K] (f g : LaurentPolynomial K) :
    laurentDeriv (f - g) = laurentDeriv f - laurentDeriv g := by
  ext k; simp [laurentDeriv_coeff, mul_sub]

@[simp] theorem laurentDeriv_neg {K : Type*} [CommRing K] (f : LaurentPolynomial K) :
    laurentDeriv (-f) = -laurentDeriv f := by
  ext k; simp [laurentDeriv_coeff]

@[simp] theorem laurentDeriv_C {K : Type*} [CommRing K] (a : K) :
    laurentDeriv (C a) = 0 := by
  ext k
  rw [laurentDeriv_coeff, LaurentPolynomial.C_apply]
  split_ifs with h
  · rw [h]; simp
  · simp

@[simp] theorem laurentDeriv_one {K : Type*} [CommRing K] :
    laurentDeriv (1 : LaurentPolynomial K) = 0 := by
  simpa [map_one] using laurentDeriv_C (1 : K)

@[simp] theorem laurentDeriv_T {K : Type*} [CommRing K] (n : ℤ) :
    laurentDeriv (T n : LaurentPolynomial K) = C (n : K) * T (n - 1) := by
  ext k
  rw [laurentDeriv_coeff, laurent_coeff_C_mul_T, LaurentPolynomial.T_apply]
  by_cases h : k = n - 1
  · subst h; simp
  · have h' : n ≠ k + 1 := by omega
    simp [h, h']

theorem laurentDeriv_C_mul_T {K : Type*} [CommRing K] (a : K) (n : ℤ) :
    laurentDeriv (C a * T n) = C (a * (n : K)) * T (n - 1) := by
  ext k
  rw [laurentDeriv_coeff, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
  by_cases h : k = n - 1
  · subst h; simp [mul_comm]
  · have h' : k + 1 ≠ n := by omega
    simp [h, h']

theorem laurentDeriv_mul {K : Type*} [CommRing K] (f g : LaurentPolynomial K) :
    laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, laurentDeriv_add, hp, hq, laurentDeriv_add, add_mul, add_mul]; ring
  | C_mul_T n a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, laurentDeriv_add, hp, hq, laurentDeriv_add, mul_add, mul_add]; ring
    | C_mul_T m b =>
      have hmul : (C a * T n) * (C b * T m) = C (a * b) * T (n + m) := by
        calc
          (C a * T n) * (C b * T m) = (C a * C b) * (T n * T m) := by ring
          _ = C (a * b) * T (n + m) := by rw [← map_mul, ← T_add]
      rw [hmul, laurentDeriv_C_mul_T, laurentDeriv_C_mul_T, laurentDeriv_C_mul_T]
      have h1 : C (a * (n : K)) * T (n - 1) * (C b * T m) =
          C (a * b * (n : K)) * T (n + m - 1) := by
        calc
          _ = (C (a * (n : K)) * C b) * (T (n - 1) * T m) := by ring
          _ = C (a * b * (n : K)) * T (n + m - 1) := by
                rw [← map_mul, ← T_add]; congr 1; congr 1; ring; congr 1; ring
      have h2 : C a * T n * (C (b * (m : K)) * T (m - 1)) =
          C (a * b * (m : K)) * T (n + m - 1) := by
        calc
          _ = (C a * C (b * (m : K))) * (T n * T (m - 1)) := by ring
          _ = C (a * b * (m : K)) * T (n + m - 1) := by
                rw [← map_mul, ← T_add]; congr 1; congr 1; ring; congr 1; ring
      rw [h1, h2, ← add_mul, ← map_add]
      congr 1; congr 1; push_cast; ring

theorem laurentDeriv_pow {K : Type*} [CommRing K] (f : LaurentPolynomial K) (m : ℕ) :
    laurentDeriv (f ^ m) = C (m : K) * f ^ (m - 1) * laurentDeriv f := by
  induction m with
  | zero => simp [laurentDeriv_one]
  | succ m ih =>
    rw [pow_succ, laurentDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      have : f ^ k * f = f ^ (k + 1) := by rw [pow_succ]
      linear_combination (C ((k + 1 : ℕ) : K) * laurentDeriv f) * this

theorem laurentDeriv_flip {K : Type*} [CommRing K] (f : LaurentPolynomial K) :
    laurentDeriv (laurentFlip f) = -(T (-2) * laurentFlip (laurentDeriv f)) := by
  ext k
  rw [laurentDeriv_coeff, laurentFlip_coeff, laurent_coeff_neg,
    laurent_coeff_T_mul, laurentFlip_coeff, laurentDeriv_coeff]
  have h1 : -(k - -2) + 1 = -(k + 1) := by omega
  rw [h1]
  push_cast
  ring

/-! ### 2. Formal Laurent Series `HahnSeries ℤ K`: Derivative, Log-Deriv, Square Root, `embedSq` -/

theorem hahn_order_mul {K : Type*} [Field K] {x y : HahnSeries ℤ K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order :=
  HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx)
      (HahnSeries.leadingCoeff_ne_zero.mpr hy))

theorem hahn_coeff_order_ne_zero {K : Type*} [Field K] {x : HahnSeries ℤ K} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.mpr hx

theorem intPoly_aeval_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : A) (P : Polynomial ℤ) :
    φ (Polynomial.aeval x P) = Polynomial.aeval (φ x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem pellSingleEq_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {M : ℕ} {c n X Y H0 J : A} (h : PellSingleEq M c n X Y H0 J) :
    PellSingleEq M (φ c) (φ n) (φ X) (φ Y) (φ H0) (φ J) := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg φ h.1; simpa [map_sub, map_mul, map_pow, map_one] using this
  · have := congrArg φ h.2.1; simpa [map_sub, map_mul, map_pow, map_one] using this
  · have := congrArg φ h.2.2; simpa [map_sub, map_mul, map_pow, map_one] using this

theorem hahn_single_zero_one {K : Type*} [CommRing K] :
    (HahnSeries.single (0 : ℤ) (1 : K)) = 1 := rfl

theorem hahn_single_zero_add {K : Type*} [CommRing K] (a b : K) :
    HahnSeries.single (0 : ℤ) a + HahnSeries.single 0 b = HahnSeries.single 0 (a + b) := by
  ext j; simp [HahnSeries.coeff_single]

theorem hahn_single_zero_neg {K : Type*} [CommRing K] (a : K) :
    -(HahnSeries.single (0 : ℤ) a) = HahnSeries.single 0 (-a) := by
  ext j; simp [HahnSeries.coeff_single]

theorem hahn_single_zero_ofNat {K : Type*} [CommRing K] (n : ℕ) :
    HahnSeries.single (0 : ℤ) (n : K) = (n : HahnSeries ℤ K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, ← hahn_single_zero_add, ih,
      hahn_single_zero_one]

/-- Formal derivative on `HahnSeries ℤ K`: `(seriesDeriv f).coeff k = (k + 1) * f.coeff (k + 1)`. -/
noncomputable def seriesDeriv {K : Type*} [CommRing K] (f : HahnSeries ℤ K) : HahnSeries ℤ K where
  coeff k := ((k + 1 : ℤ) : K) * f.coeff (k + 1)
  isPWO_support' := by
    have hsub : Function.support (fun k : ℤ => ((k + 1 : ℤ) : K) * f.coeff (k + 1)) ⊆
        (fun j : ℤ => j - 1) '' f.support := by
      intro k hk
      rw [Function.mem_support] at hk
      refine ⟨k + 1, ?_, ?_⟩
      · exact right_ne_zero_of_mul hk
      · dsimp only; omega
    refine (f.isPWO_support.image_of_monotone ?_).mono hsub
    intro a b hab; dsimp only; omega

@[simp] theorem seriesDeriv_coeff {K : Type*} [CommRing K] (f : HahnSeries ℤ K) (k : ℤ) :
    (seriesDeriv f).coeff k = ((k + 1 : ℤ) : K) * f.coeff (k + 1) := rfl

@[simp] theorem seriesDeriv_add {K : Type*} [CommRing K] (f g : HahnSeries ℤ K) :
    seriesDeriv (f + g) = seriesDeriv f + seriesDeriv g := by
  ext k; simp [mul_add]

@[simp] theorem seriesDeriv_sub {K : Type*} [CommRing K] (f g : HahnSeries ℤ K) :
    seriesDeriv (f - g) = seriesDeriv f - seriesDeriv g := by
  ext k; simp [mul_sub]

@[simp] theorem seriesDeriv_neg {K : Type*} [CommRing K] (f : HahnSeries ℤ K) :
    seriesDeriv (-f) = -seriesDeriv f := by
  ext k; simp

@[simp] theorem seriesDeriv_single {K : Type*} [CommRing K] (n : ℤ) (a : K) :
    seriesDeriv (HahnSeries.single n a) = HahnSeries.single (n - 1) ((n : K) * a) := by
  ext k
  simp only [seriesDeriv_coeff, HahnSeries.coeff_single]
  by_cases h : k = n - 1
  · subst h; simp
  · have h1 : k + 1 ≠ n := by omega
    simp [h, h1]

@[simp] theorem seriesDeriv_one {K : Type*} [CommRing K] :
    seriesDeriv (1 : HahnSeries ℤ K) = 0 := by
  ext k
  rw [seriesDeriv_coeff, HahnSeries.coeff_one]
  split_ifs with h
  · rw [h]; simp
  · simp

@[simp] theorem seriesDeriv_zero {K : Type*} [CommRing K] :
    seriesDeriv (0 : HahnSeries ℤ K) = 0 := by
  ext k; simp

theorem seriesDeriv_mul {K : Type*} [CommRing K] (f g : HahnSeries ℤ K) :
    seriesDeriv (f * g) = seriesDeriv f * g + f * seriesDeriv g := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  by_cases hg0 : g = 0
  · subst hg0; simp
  ext k
  set m1 : ℤ := f.order - 1
  set m2 : ℤ := g.order - 1
  have hf_van : ∀ i < m1, f.coeff i = 0 ∧ (seriesDeriv f).coeff i = 0 := by
    intro i hi
    constructor
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    · rw [seriesDeriv_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by omega), mul_zero]
  have hg_van : ∀ j < m2, g.coeff j = 0 ∧ (seriesDeriv g).coeff j = 0 := by
    intro j hj
    constructor
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    · rw [seriesDeriv_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by omega), mul_zero]
  have hsum_box : ∀ (a b : HahnSeries ℤ K) (N : ℤ),
      (∀ i < m1, a.coeff i = 0) → (∀ j < m2, b.coeff j = 0) →
      (a * b).coeff N = ∑ i ∈ Finset.Icc m1 (N - m2), a.coeff i * b.coeff (N - i) := by
    intro a b N ha hb
    rw [HahnSeries.coeff_mul]
    rw [Finset.sum_subset (s₂ := (Finset.Icc m1 (N - m2)).image (fun i => (i, N - i)))]
    · rw [Finset.sum_image (by intro i₁ _ i₂ _ heq; exact (Prod.mk.inj heq).1)]
    · intro ⟨i, j⟩ hp
      rw [Finset.mem_antidiagonal] at hp
      rw [Finset.mem_image]
      refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Prod.ext rfl (by omega)⟩
      · by_contra hlt; exact hp.1 (ha i (by omega))
      · by_contra hgt; exact hp.2.1 (hb j (by omega))
    · intro ⟨i, j⟩ hmem hnot
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨i', _, hmk⟩
      have hi : i = i' := (Prod.mk.inj hmk).1.symm
      have hj : j = N - i' := (Prod.mk.inj hmk).2.symm
      subst hi; subst hj
      rw [Finset.mem_antidiagonal] at hnot
      have hsum_eq : i + (N - i) = N := by omega
      by_cases h1 : a.coeff i = 0
      · simp [h1]
      · by_cases h2 : b.coeff (N - i) = 0
        · simp [h2]
        · exact absurd ⟨h1, h2, hsum_eq⟩ hnot
  rw [seriesDeriv_coeff, HahnSeries.coeff_add,
    hsum_box f g (k + 1) (fun i hi => (hf_van i hi).1) (fun j hj => (hg_van j hj).1),
    hsum_box (seriesDeriv f) g k (fun i hi => (hf_van i hi).2) (fun j hj => (hg_van j hj).1),
    hsum_box f (seriesDeriv g) k (fun i hi => (hf_van i hi).1) (fun j hj => (hg_van j hj).2)]
  rw [Finset.mul_sum]
  have hsplit :
      ∑ i ∈ Finset.Icc m1 (k + 1 - m2), ((k + 1 : ℤ) : K) * (f.coeff i * g.coeff (k + 1 - i)) =
      (∑ i ∈ Finset.Icc m1 (k + 1 - m2), ((i : K) * f.coeff i) * g.coeff (k + 1 - i)) +
      (∑ i ∈ Finset.Icc m1 (k + 1 - m2), f.coeff i * (((k + 1 - i : ℤ) : K) * g.coeff (k + 1 - i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _; push_cast; ring
  rw [hsplit]
  congr 1
  · have hshift :
        ∑ i ∈ Finset.Icc (m1 + 1) (k + 1 - m2), ((i : K) * f.coeff i) * g.coeff (k + 1 - i) =
        ∑ j ∈ Finset.Icc m1 (k - m2), (seriesDeriv f).coeff j * g.coeff (k - j) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; refine ⟨j + 1, ?_, by omega⟩; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro i _
        have h1 : i - 1 + 1 = i := by omega
        have h2 : k - (i - 1) = k + 1 - i := by omega
        rw [seriesDeriv_coeff, h1, h2]
    rw [← hshift]
    symm
    apply Finset.sum_subset
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i hi hnot
      rw [Finset.mem_Icc] at hi hnot
      have him1 : i = m1 := by omega
      subst him1
      have hfm : f.coeff m1 = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      simp [hfm]
  · have hrew :
        ∑ i ∈ Finset.Icc m1 (k - m2), f.coeff i * (seriesDeriv g).coeff (k - i) =
        ∑ i ∈ Finset.Icc m1 (k - m2), f.coeff i * (((k + 1 - i : ℤ) : K) * g.coeff (k + 1 - i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [seriesDeriv_coeff, show k - i + 1 = k + 1 - i by omega]
    rw [hrew]
    symm
    apply Finset.sum_subset
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i hi hnot
      rw [Finset.mem_Icc] at hi hnot
      have him : i = k + 1 - m2 := by omega
      subst him
      have hgm : g.coeff m2 = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      simp [hgm]

theorem seriesDeriv_inv {K : Type*} [Field K] {u : HahnSeries ℤ K} (hu : u ≠ 0) :
    seriesDeriv u⁻¹ = -(seriesDeriv u * u⁻¹ * u⁻¹) := by
  have h1 : seriesDeriv (u * u⁻¹) = 0 := by rw [mul_inv_cancel₀ hu, seriesDeriv_one]
  rw [seriesDeriv_mul] at h1
  have h2 := congrArg (· * u⁻¹) h1
  simp only [add_mul, zero_mul] at h2
  have h3 : u * seriesDeriv u⁻¹ * u⁻¹ = seriesDeriv u⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ hu, one_mul]
  rw [h3] at h2
  linear_combination h2

theorem seriesDeriv_pow {K : Type*} [CommRing K] (u : HahnSeries ℤ K) (m : ℕ) :
    seriesDeriv (u ^ m) = HahnSeries.single 0 (m : K) * u ^ (m - 1) * seriesDeriv u := by
  induction m with
  | zero => simp [seriesDeriv_one]
  | succ m ih =>
    rw [pow_succ, seriesDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hs : HahnSeries.single (0 : ℤ) ((k + 1 + 1 : ℕ) : K) =
          HahnSeries.single 0 ((k + 1 : ℕ) : K) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, ← hahn_single_zero_add, hahn_single_zero_one]
      have hp : u ^ k * u = u ^ (k + 1) := by rw [pow_succ]
      rw [hs]
      linear_combination (HahnSeries.single (0 : ℤ) ((k + 1 : ℕ) : K) * seriesDeriv u) * hp

theorem seriesDeriv_zpow {K : Type*} [Field K] {u : HahnSeries ℤ K} (hu : u ≠ 0) (m : ℤ) :
    seriesDeriv (u ^ m) * (u ^ m)⁻¹ =
      HahnSeries.single 0 (m : K) * (seriesDeriv u * u⁻¹) := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    cases n with
    | zero => simp [seriesDeriv_one]
    | succ k =>
      rw [seriesDeriv_pow]
      simp only [Nat.add_sub_cancel]
      have h1 : u ^ k * (u ^ (k + 1))⁻¹ = u⁻¹ := by
        rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hu), one_mul]
      calc
        HahnSeries.single 0 ((k + 1 : ℕ) : K) * u ^ k * seriesDeriv u * (u ^ (k + 1))⁻¹
            = HahnSeries.single 0 ((k + 1 : ℕ) : K) * (seriesDeriv u * (u ^ k * (u ^ (k + 1))⁻¹)) := by ring
        _ = HahnSeries.single 0 ((k + 1 : ℕ) : K) * (seriesDeriv u * u⁻¹) := by rw [h1]
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [seriesDeriv_inv (pow_ne_zero (n + 1) hu), inv_inv, seriesDeriv_pow]
    simp only [Nat.add_sub_cancel]
    have h1 : u ^ n * (u ^ (n + 1))⁻¹ = u⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hu), one_mul]
    have hneg : HahnSeries.single (0 : ℤ) ((Int.negSucc n : ℤ) : K) =
        -HahnSeries.single (0 : ℤ) (((n + 1 : ℕ) : K)) := by
      rw [Int.cast_negSucc, ← hahn_single_zero_neg]
    rw [hneg]
    calc
      -(HahnSeries.single 0 ((n + 1 : ℕ) : K) * u ^ n * seriesDeriv u * (u ^ (n + 1))⁻¹ *
          (u ^ (n + 1))⁻¹) * u ^ (n + 1)
          = -(HahnSeries.single 0 ((n + 1 : ℕ) : K) *
              (seriesDeriv u * (u ^ n * (u ^ (n + 1))⁻¹)) *
              ((u ^ (n + 1))⁻¹ * u ^ (n + 1))) := by ring
      _ = -HahnSeries.single 0 ((n + 1 : ℕ) : K) * (seriesDeriv u * u⁻¹) := by
            rw [h1, inv_mul_cancel₀ (pow_ne_zero (n + 1) hu)]; ring

/-- Logarithmic derivative order & residue theorem in `HahnSeries ℤ K`:
for every nonzero `u : HahnSeries ℤ K`:
(1) `(seriesDeriv u * u⁻¹).coeff k = 0` for all `k < -1`;
(2) `(seriesDeriv u * u⁻¹).coeff (-1) = (u.order : K)`. -/
theorem seriesLogDeriv_order_and_residue {K : Type*} [Field K] {u : HahnSeries ℤ K} (hu : u ≠ 0) :
    (∀ k : ℤ, k < -1 → (seriesDeriv u * u⁻¹).coeff k = 0) ∧
    (seriesDeriv u * u⁻¹).coeff (-1) = (u.order : K) := by
  set m := u.order
  set u0 : HahnSeries ℤ K := HahnSeries.single (-m) 1 * u
  have hsm_neg : HahnSeries.single (-m) (1 : K) ≠ 0 := by simp
  have hu0_ne : u0 ≠ 0 := mul_ne_zero hsm_neg hu
  have hu0_ord : u0.order = 0 := by
    rw [hahn_order_mul hsm_neg hu, HahnSeries.order_single one_ne_zero]; ring
  have hu_eq : u = HahnSeries.single m 1 * u0 := by
    dsimp only [u0]
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
      hahn_single_zero_one, one_mul]
  have hinv_s : (HahnSeries.single m (1 : K))⁻¹ = HahnSeries.single (-m) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, hahn_single_zero_one]
  have hlog : seriesDeriv u * u⁻¹ =
      HahnSeries.single (-1) (m : K) + seriesDeriv u0 * u0⁻¹ := by
    rw [hu_eq, seriesDeriv_mul, seriesDeriv_single, mul_inv, hinv_s, mul_one]
    have h1 : HahnSeries.single (m - 1) (m : K) * u0 * (HahnSeries.single (-m) 1 * u0⁻¹) =
        HahnSeries.single (-1) (m : K) := by
      calc
        _ = (HahnSeries.single (m - 1) (m : K) * HahnSeries.single (-m) 1) * (u0 * u0⁻¹) := by ring
        _ = HahnSeries.single (-1) (m : K) := by
              rw [HahnSeries.single_mul_single, mul_inv_cancel₀ hu0_ne, mul_one, mul_one,
                show m - 1 + -m = -1 by omega]
    have h2 : HahnSeries.single m (1 : K) * seriesDeriv u0 * (HahnSeries.single (-m) 1 * u0⁻¹) =
        seriesDeriv u0 * u0⁻¹ := by
      calc
        _ = (HahnSeries.single m (1 : K) * HahnSeries.single (-m) 1) * (seriesDeriv u0 * u0⁻¹) := by ring
        _ = 1 * (seriesDeriv u0 * u0⁻¹) := by
              rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, hahn_single_zero_one]
        _ = seriesDeriv u0 * u0⁻¹ := one_mul _
    rw [add_mul, h1, h2]
  have hu0inv_ord : u0⁻¹.order = 0 := by
    have h := hahn_order_mul hu0_ne (inv_ne_zero hu0_ne)
    rw [mul_inv_cancel₀ hu0_ne, HahnSeries.order_one, hu0_ord, zero_add] at h
    exact h.symm
  have hprod_nonneg : ∀ k : ℤ, k < 0 → (seriesDeriv u0 * u0⁻¹).coeff k = 0 := by
    intro k hk
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ⟨i, j⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hi : i < 0
    · exfalso
      apply hp.1
      rw [seriesDeriv_coeff]
      by_cases hi1 : i + 1 = 0
      · rw [hi1]; simp
      · rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), mul_zero]
    · exfalso
      exact hp.2.1 (HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  rw [hlog]
  constructor
  · intro k hk
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, hprod_nonneg k (by omega), add_zero]
    simp [show k ≠ -1 by omega]
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_single, hprod_nonneg (-1) (by omega), add_zero]
    simp

/-- In characteristic zero, `seriesDeriv g = 0` forces `g` to be constant (`single 0 (g.coeff 0)`). -/
theorem series_const_of_deriv_eq_zero {K : Type*} [Field K] [CharZero K]
    {g : HahnSeries ℤ K} (hg : seriesDeriv g = 0) :
    g = HahnSeries.single 0 (g.coeff 0) := by
  ext k
  rw [HahnSeries.coeff_single]
  split_ifs with hk
  · subst hk; rfl
  · have h := congrArg (fun x : HahnSeries ℤ K => x.coeff (k - 1)) hg
    simp only [seriesDeriv_coeff, HahnSeries.coeff_zero, sub_add_cancel] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hk)

/-- Constructive formal power-series square root of `1 + ∑_{k ≥ 1} g_k t^k` in `K((t))`. -/
noncomputable def polySqrtSeq {K : Type*} [Field K] (g : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 =>
      (2 : K)⁻¹ * (g (n + 1) -
        ∑ j : Fin n, polySqrtSeq g (j.1 + 1) * polySqrtSeq g (n - j.1))

theorem polySqrtSeq_cauchy {K : Type*} [Field K] [CharZero K] (g : ℕ → K) (hg0 : g 0 = 1) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), polySqrtSeq g j * polySqrtSeq g (n - j) = g n := by
  intro n
  cases n with
  | zero => simp [polySqrtSeq, hg0]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
    have hmid :
        ∑ k ∈ Finset.range m, polySqrtSeq g (k + 1) * polySqrtSeq g (m + 1 - (k + 1)) =
        ∑ j : Fin m, polySqrtSeq g (j.1 + 1) * polySqrtSeq g (m - j.1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => polySqrtSeq g (k + 1) * polySqrtSeq g (m + 1 - (k + 1)))]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Nat.succ_sub_succ]
    rw [hmid]
    have h0 : polySqrtSeq g 0 = 1 := by rw [polySqrtSeq]
    have hm1 : polySqrtSeq g (m + 1) =
        (2 : K)⁻¹ * (g (m + 1) - ∑ j : Fin m, polySqrtSeq g (j.1 + 1) * polySqrtSeq g (m - j.1)) := by
      conv_lhs => rw [polySqrtSeq]
    rw [h0, hm1]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]
    ring

theorem int_Ici_isPWO (m : ℤ) : (Set.Ici m).IsPWO := by
  have himg : Set.Ici m = (fun n : ℕ => m + (n : ℤ)) '' Set.univ := by
    ext k
    simp only [Set.mem_Ici, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro hk; exact ⟨(k - m).toNat, by omega⟩
    · rintro ⟨n, rfl⟩; omega
  rw [himg]
  have hwf : (Set.univ : Set ℕ).IsPWO :=
    Set.IsWF.isPWO (InvImage.wf Subtype.val wellFounded_lt)
  refine hwf.image_of_monotone ?_
  intro a b hab; dsimp only; omega

theorem series_exists_sqrt_of_even_order {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {g : HahnSeries ℤ K} (hg : g ≠ 0) {m : ℤ} (hord : g.order = 2 * m) :
    ∃ w : HahnSeries ℤ K, w ^ 2 = g ∧ w.order = m := by
  set α : K := g.coeff (2 * m)
  have hα : α ≠ 0 := by
    change g.coeff (2 * m) ≠ 0
    rw [← hord]; exact hahn_coeff_order_ne_zero hg
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C α : Polynomial K).degree ≠ 0 := by
    have hd : (Polynomial.X ^ 2 - Polynomial.C α : Polynomial K).natDegree = 2 := by
      have hlt : (Polynomial.C α : Polynomial K).natDegree < (Polynomial.X ^ 2 : Polynomial K).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨β, hβroot⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C α) hdeg
  have hβsq : β ^ 2 = α := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hβroot
    exact hβroot
  have hβ0 : β ≠ 0 := fun h => hα (by rw [← hβsq, h]; simp)
  let g0 : ℕ → K := fun k => α⁻¹ * g.coeff (2 * m + (k : ℤ))
  have hg0 : g0 0 = 1 := by simp [g0, α, inv_mul_cancel₀ hα]
  let s : ℕ → K := polySqrtSeq g0
  let w : HahnSeries ℤ K :=
    { coeff := fun k => if m ≤ k then β * s (k - m).toNat else 0
      isPWO_support' := by
        have hsub : Function.support (fun k : ℤ => if m ≤ k then β * s (k - m).toNat else 0) ⊆
            Set.Ici m := by
          intro k hk
          rw [Function.mem_support] at hk
          by_contra hlt
          rw [Set.mem_Ici] at hlt
          simp [hlt] at hk
        exact (int_Ici_isPWO m).mono hsub }
  have hw_coeff : ∀ k : ℤ, w.coeff k = if m ≤ k then β * s (k - m).toNat else 0 := fun _ => rfl
  have hw_ne : w ≠ 0 := by
    intro h0
    have := congrArg (fun x : HahnSeries ℤ K => x.coeff m) h0
    simp [hw_coeff, s, polySqrtSeq, hβ0] at this
  have hw_ord : w.order = m := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (by simp [hw_coeff, s, polySqrtSeq, hβ0])
    · by_contra hlt
      have hne := hahn_coeff_order_ne_zero hw_ne
      simp [hw_coeff, show ¬ m ≤ w.order by omega] at hne
  refine ⟨w, ?_, hw_ord⟩
  ext k
  rw [sq, HahnSeries.coeff_mul]
  by_cases hk : 2 * m ≤ k
  · lift k - 2 * m to ℕ using (by omega) with n hn
    have hk_eq : k = 2 * m + (n : ℤ) := by omega
    rw [Finset.sum_subset (s₂ := (Finset.range (n + 1)).image
        (fun j : ℕ => (m + (j : ℤ), m + ((n - j : ℕ) : ℤ))))]
    · rw [Finset.sum_image (by intro j₁ _ j₂ _ heq; have := (Prod.mk.inj heq).1; omega)]
      have hsum : ∑ j ∈ Finset.range (n + 1),
          w.coeff (m + (j : ℤ)) * w.coeff (m + ((n - j : ℕ) : ℤ)) =
          β ^ 2 * ∑ j ∈ Finset.range (n + 1), s j * s (n - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        simp only [hw_coeff, le_add_iff_nonneg_right, Nat.cast_nonneg, ↓reduceIte,
          add_sub_cancel_left, Int.toNat_natCast]
        ring
      rw [hsum, polySqrtSeq_cauchy g0 hg0 n, hβsq]
      simp [g0, hk_eq, mul_inv_cancel_left₀ hα]
    · intro ⟨i, j⟩ hp
      rw [Finset.mem_antidiagonal] at hp
      have hi : m ≤ i := by by_contra hlt; exact hp.1 (by simp [hw_coeff, hlt])
      have hj : m ≤ j := by by_contra hlt; exact hp.2.1 (by simp [hw_coeff, hlt])
      rw [Finset.mem_image]
      refine ⟨(i - m).toNat, Finset.mem_range.mpr (by omega), Prod.ext (by omega) (by omega)⟩
    · intro ⟨i, j⟩ hmem hnot
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨j0, hj0, hmk⟩
      have hi : i = m + j0 := (Prod.mk.inj hmk).1.symm
      have hj : j = m + ((n - j0 : ℕ) : ℤ) := (Prod.mk.inj hmk).2.symm
      subst hi; subst hj
      rw [Finset.mem_range] at hj0
      have hadd : (m + (j0 : ℤ)) + (m + ((n - j0 : ℕ) : ℤ)) = k := by omega
      rw [Finset.mem_antidiagonal] at hnot
      by_cases h1 : w.coeff (m + (j0 : ℤ)) = 0
      · simp [h1]
      · by_cases h2 : w.coeff (m + ((n - j0 : ℕ) : ℤ)) = 0
        · simp [h2]
        · exact absurd ⟨h1, h2, hadd⟩ hnot
  · have hg0k : g.coeff k = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hg0k]
    apply Finset.sum_eq_zero
    intro ⟨i, j⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hi : m ≤ i
    · have hj : ¬ m ≤ j := by omega
      simp [hw_coeff, hj]
    · simp [hw_coeff, hi]

/-- Doubling ring homomorphism `embedSq : K[ξ, ξ⁻¹] →+* K((t))` sending `T k ↦ single (2 * k) 1`. -/
noncomputable def embedSq {K : Type*} [CommRing K] : LaurentPolynomial K →+* HahnSeries ℤ K :=
  LaurentPolynomial.eval₂
    (HahnSeries.C : K →+* HahnSeries ℤ K)
    ⟨HahnSeries.single 2 1, HahnSeries.single (-2) 1,
      by rw [HahnSeries.single_mul_single]; simp,
      by rw [HahnSeries.single_mul_single]; simp⟩

@[simp] theorem embedSq_C {K : Type*} [CommRing K] (a : K) :
    embedSq (C a : LaurentPolynomial K) = HahnSeries.single 0 a := by
  simp [embedSq]

@[simp] theorem embedSq_T {K : Type*} [CommRing K] (k : ℤ) :
    embedSq (T k : LaurentPolynomial K) = HahnSeries.single (2 * k) 1 := by
  simp only [embedSq, LaurentPolynomial.eval₂_T]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
      rw [show (2 : ℤ) * (n : ℤ) + 2 = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [← inv_pow]
    change (HahnSeries.single (-2 : ℤ) (1 : K)) ^ (n + 1) = _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
      rw [show (2 : ℤ) * Int.negSucc n + -2 = 2 * Int.negSucc (n + 1) by
        simp only [Int.negSucc_eq]; push_cast; ring]

theorem embedSq_coeff {K : Type*} [CommRing K] (f : LaurentPolynomial K) (j : ℤ) :
    (embedSq f).coeff j = if j % 2 = 0 then f.coeff (j / 2) else 0 := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, laurent_coeff_add]
    split_ifs <;> ring
  | C_mul_T n a =>
    rw [map_mul, embedSq_C, embedSq_T, HahnSeries.single_mul_single, zero_add, mul_one,
      HahnSeries.coeff_single, laurent_coeff_C_mul_T]
    by_cases h : j = 2 * n
    · subst h; simp
    · split_ifs with hmod hdiv
      · exfalso; omega
      · rfl
      · rfl

theorem embedSq_injective {K : Type*} [CommRing K] :
    Function.Injective (embedSq (K := K)) := by
  intro f g hfg
  ext k
  have h := congrArg (fun x : HahnSeries ℤ K => x.coeff (2 * k)) hfg
  simpa [embedSq_coeff] using h

theorem embedSq_order {K : Type*} [Field K] {f : LaurentPolynomial K} (hf : f ≠ 0) :
    (embedSq f).order = 2 * laurentMinExp f := by
  have hfe : embedSq f ≠ 0 := fun h => hf (embedSq_injective (h.trans (map_zero _).symm))
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [embedSq_coeff]
    simp only [Int.mul_emod_right, ↓reduceIte, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    exact Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hf)
  · by_contra hlt
    have hne := hahn_coeff_order_ne_zero hfe
    rw [embedSq_coeff] at hne
    split_ifs at hne with hmod
    · have hle := laurentMinExp_le_of_mem_support (Finsupp.mem_support_iff.mpr hne)
      omega
    · exact hne rfl

/-- Chain rule: `seriesDeriv (embedSq f) = single 1 2 * embedSq (laurentDeriv f)`. -/
theorem seriesDeriv_embedSq {K : Type*} [CommRing K] (f : LaurentPolynomial K) :
    seriesDeriv (embedSq f) = HahnSeries.single 1 2 * embedSq (laurentDeriv f) := by
  ext j
  rw [seriesDeriv_coeff, embedSq_coeff, HahnSeries.coeff_single_mul, embedSq_coeff,
    laurentDeriv_coeff]
  by_cases hodd : (j + 1) % 2 = 0
  · have hodd' : (j - 1) % 2 = 0 := by omega
    simp only [hodd, hodd', ↓reduceIte]
    have hdiv : (j - 1) / 2 + 1 = (j + 1) / 2 := by omega
    have h2 : ((j + 1 : ℤ) : K) = 2 * (((j + 1) / 2 : ℤ) : K) := by
      have h2z : (j + 1 : ℤ) = 2 * ((j + 1) / 2) := by omega
      conv_lhs => rw [h2z]
      push_cast; ring
    rw [hdiv, h2]
    ring
  · have hodd' : (j - 1) % 2 ≠ 0 := by omega
    simp [hodd, hodd']

/-! ### 3. Shared Differential Key Identity and Small-Width Bound `R₀ = 0` -/

/-- Exact algebraic differential `R₀ = D (X Y' - Y X') + b' (b X Y - n)` for `b = c^4`, `D = b^2 - 1`. -/
noncomputable def pellR0 {K : Type*} [CommRing K] (c n X Y : LaurentPolynomial K) :
    LaurentPolynomial K :=
  let b := c ^ 4
  let D := b ^ 2 - 1
  D * (X * laurentDeriv Y - Y * laurentDeriv X) + laurentDeriv b * (b * X * Y - n)

/-- Shared key logarithmic-derivative identity in `HahnSeries ℤ K`:
`w * (u' * u⁻¹ - embedSq n * (v' * v⁻¹)) = single 1 2 * embedSq (pellR0 c n X Y)`. -/
theorem pell_hahn_key_identity {K : Type*} [Field K] [CharZero K]
    (c n X Y : LaurentPolynomial K) (w : HahnSeries ℤ K)
    (hpell : X ^ 2 - ((c ^ 4) ^ 2 - 1) * Y ^ 2 = 1)
    (hw_sq : w ^ 2 = embedSq ((c ^ 4) ^ 2 - 1)) :
    let u := embedSq X + w * embedSq Y
    let v := embedSq (c ^ 4) + w
    u ≠ 0 ∧ v ≠ 0 ∧
    u⁻¹ = embedSq X - w * embedSq Y ∧
    v⁻¹ = embedSq (c ^ 4) - w ∧
    w * (seriesDeriv u * u⁻¹ - embedSq n * (seriesDeriv v * v⁻¹)) =
      HahnSeries.single 1 2 * embedSq (pellR0 c n X Y) := by
  set b := c ^ 4
  set D := b ^ 2 - 1
  set u : HahnSeries ℤ K := embedSq X + w * embedSq Y
  set ubar : HahnSeries ℤ K := embedSq X - w * embedSq Y
  set v : HahnSeries ℤ K := embedSq b + w
  set vbar : HahnSeries ℤ K := embedSq b - w
  have hu_inv : u * ubar = 1 := by
    calc
      u * ubar = (embedSq X) ^ 2 - w ^ 2 * (embedSq Y) ^ 2 := by dsimp only [u, ubar]; ring
      _ = embedSq (X ^ 2 - D * Y ^ 2) := by rw [hw_sq]; simp [map_sub, map_mul, map_pow]
      _ = 1 := by rw [hpell, map_one]
  have hv_inv : v * vbar = 1 := by
    calc
      v * vbar = (embedSq b) ^ 2 - w ^ 2 := by dsimp only [v, vbar]; ring
      _ = embedSq (b ^ 2 - D) := by rw [hw_sq]; simp [map_sub, map_pow]
      _ = 1 := by simp [D]
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu_inv
  have hv0 : v ≠ 0 := left_ne_zero_of_mul_eq_one hv_inv
  have hu_inv_eq : u⁻¹ = ubar := inv_eq_of_mul_eq_one_right hu_inv
  have hv_inv_eq : v⁻¹ = vbar := inv_eq_of_mul_eq_one_right hv_inv
  refine ⟨hu0, hv0, hu_inv_eq, hv_inv_eq, ?_⟩
  have hD' : laurentDeriv D = 2 * b * laurentDeriv b := by
    dsimp only [D]
    rw [laurentDeriv_sub, laurentDeriv_pow, laurentDeriv_one, sub_zero]
    simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
  have hw_deriv : w * seriesDeriv w =
      HahnSeries.single 1 2 * (embedSq b * embedSq (laurentDeriv b)) := by
    have h1 := congrArg seriesDeriv hw_sq
    have h2e : embedSq (2 : LaurentPolynomial K) = 2 := map_ofNat embedSq 2
    rw [sq, seriesDeriv_mul, seriesDeriv_embedSq, hD', map_mul, map_mul, h2e] at h1
    have h2ne : (2 : HahnSeries ℤ K) ≠ 0 := by
      intro h0
      have h2eq : (2 : HahnSeries ℤ K) = HahnSeries.single 0 (2 : K) := (hahn_single_zero_ofNat 2).symm
      rw [h2eq] at h0
      have := congrArg (fun x : HahnSeries ℤ K => x.coeff 0) h0
      simp at this
    apply mul_left_cancel₀ h2ne
    linear_combination h1
  have hpell_d : X * laurentDeriv X - D * Y * laurentDeriv Y - b * laurentDeriv b * Y ^ 2 = 0 := by
    have h1 : laurentDeriv (X ^ 2 - D * Y ^ 2) = laurentDeriv (1 : LaurentPolynomial K) :=
      congrArg laurentDeriv hpell
    rw [laurentDeriv_sub, laurentDeriv_mul, laurentDeriv_pow, laurentDeriv_pow, hD',
      laurentDeriv_one] at h1
    simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one] at h1
    have h2 : (2 : LaurentPolynomial K) *
        (X * laurentDeriv X - D * Y * laurentDeriv Y - b * laurentDeriv b * Y ^ 2) = 0 := by
      linear_combination h1
    have h2ne : (2 : LaurentPolynomial K) ≠ 0 := by
      rw [show (2 : LaurentPolynomial K) = C (2 : K) from (map_ofNat C 2).symm]
      intro h0; have := congrArg (fun p : LaurentPolynomial K => p.coeff 0) h0; simp at this
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hpell_e : embedSq X * embedSq (laurentDeriv X) -
      embedSq D * embedSq Y * embedSq (laurentDeriv Y) -
      embedSq b * embedSq (laurentDeriv b) * embedSq Y ^ 2 = 0 := by
    have := congrArg embedSq hpell_d
    simpa [map_sub, map_mul, map_pow] using this
  have hw_u : w * (seriesDeriv u * u⁻¹) =
      HahnSeries.single 1 2 *
        (embedSq D * (embedSq X * embedSq (laurentDeriv Y) - embedSq Y * embedSq (laurentDeriv X)) +
          embedSq b * embedSq (laurentDeriv b) * embedSq X * embedSq Y) := by
    rw [hu_inv_eq]
    dsimp only [u, ubar]
    rw [seriesDeriv_add, seriesDeriv_mul, seriesDeriv_embedSq, seriesDeriv_embedSq]
    linear_combination
      (embedSq X * embedSq Y - w * embedSq Y ^ 2) * hw_deriv +
      (HahnSeries.single 1 2 * w) * hpell_e +
      (HahnSeries.single 1 2 * (embedSq X * embedSq (laurentDeriv Y) - embedSq Y * embedSq (laurentDeriv X)) -
        HahnSeries.single 1 2 * w * embedSq Y * embedSq (laurentDeriv Y)) * hw_sq
  have hw_v : w * (seriesDeriv v * v⁻¹) =
      HahnSeries.single 1 2 * embedSq (laurentDeriv b) := by
    rw [hv_inv_eq]
    dsimp only [v, vbar]
    rw [seriesDeriv_add, seriesDeriv_embedSq]
    have hD_e : embedSq D = embedSq b ^ 2 - 1 := by
      dsimp only [D]; rw [map_sub, map_pow, map_one]
    linear_combination
      (embedSq b - w) * hw_deriv -
      (HahnSeries.single 1 2 * embedSq (laurentDeriv b)) * hw_sq -
      (HahnSeries.single 1 2 * embedSq (laurentDeriv b)) * hD_e
  calc
    w * (seriesDeriv u * u⁻¹ - embedSq n * (seriesDeriv v * v⁻¹))
        = w * (seriesDeriv u * u⁻¹) - embedSq n * (w * (seriesDeriv v * v⁻¹)) := by ring
    _ = HahnSeries.single 1 2 * embedSq (pellR0 c n X Y) := by
          rw [hw_u, hw_v]
          dsimp only [pellR0, D, b]
          simp only [map_add, map_sub, map_mul]
          ring

/-- Lower bound `laurentMinExp (pellR0 c n X Y) ≥ -4 * laurentPoleZero c - laurentPoleZero n - 1`
for any nonzero `pellR0` coming from a Pell solution `X^2 - (c^8 - 1) Y^2 = 1`. -/
theorem pellR0_minExp_ge {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c n X Y : LaurentPolynomial K) (hc : IsNonconstantLaurent c)
    (hpell : X ^ 2 - ((c ^ 4) ^ 2 - 1) * Y ^ 2 = 1)
    (hR0 : pellR0 c n X Y ≠ 0) :
    -(4 * (laurentPoleZero c : ℤ) + (laurentPoleZero n : ℤ) + 1) ≤
      laurentMinExp (pellR0 c n X Y) := by
  set b := c ^ 4
  set D := b ^ 2 - 1
  have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h])
  have hD_w := (laurent_nonsquare_and_width_lower_bound.2.2.1 c 4 hc (by omega))
  have hD0 : D ≠ 0 := by
    intro h0
    have hdeg := laurentDeg_pos_of_nonconstant hc
    have : c ^ (2 * 4) - 1 = 0 := by simpa [D, b, ← pow_mul] using h0
    rw [this] at hD_w; simp [laurentWidth, laurentMinExp, laurentMaxExp] at hD_w; omega
  have hDe : embedSq D ≠ 0 := fun h => hD0 (embedSq_injective (h.trans (map_zero _).symm))
  obtain ⟨w, hw_sq, hw_ord⟩ := series_exists_sqrt_of_even_order hDe (embedSq_order hD0)
  have hw0 : w ≠ 0 := fun h => hDe (by rw [← hw_sq, h]; simp)
  obtain ⟨hu0, hv0, _, _, hkey⟩ := pell_hahn_key_identity c n X Y w hpell hw_sq
  set u := embedSq X + w * embedSq Y
  set v := embedSq b + w
  set k0 : ℤ := 1 + 2 * laurentMinExp (pellR0 c n X Y)
  have hRHS_ne : (HahnSeries.single (1 : ℤ) (2 : K) * embedSq (pellR0 c n X Y)).coeff k0 ≠ 0 := by
    rw [HahnSeries.coeff_single_mul, show k0 - 1 = 2 * laurentMinExp (pellR0 c n X Y) by omega,
      embedSq_coeff]
    simp only [Int.mul_emod_right, ↓reduceIte, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    exact mul_ne_zero two_ne_zero (Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hR0))
  have hD_min : -(8 * (laurentPoleZero c : ℤ)) ≤ laurentMinExp D := by
    have hmem := laurentMinExp_mem_support hD0
    rw [Finsupp.mem_support_iff] at hmem
    by_contra hlt
    have h1 : (b ^ 2).coeff (laurentMinExp D) = 0 := by
      apply laurent_coeff_eq_zero_of_lt_min
      rw [show b ^ 2 = c ^ 8 by dsimp only [b]; ring, laurentMinExp_pow hc0 8]
      unfold laurentPoleZero at hlt; omega
    have h2 : (1 : LaurentPolynomial K).coeff (laurentMinExp D) = 0 := by
      change (C (1 : K)).coeff (laurentMinExp D) = 0
      rw [LaurentPolynomial.C_apply, ite_eq_right_iff]; intro h; omega
    exact hmem (by rw [show D = b ^ 2 - 1 from rfl, laurent_coeff_sub, h1, h2, sub_self])
  have hn_min : -(laurentPoleZero n : ℤ) ≤ laurentMinExp n := by
    unfold laurentPoleZero; omega
  by_contra hbad
  have hk0_lt : k0 < -(8 * (laurentPoleZero c : ℤ) + 2 * (laurentPoleZero n : ℤ) + 1) := by omega
  apply hRHS_ne
  rw [← hkey, mul_sub, HahnSeries.coeff_sub]
  have hterm1 : (w * (seriesDeriv u * u⁻¹)).coeff k0 = 0 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ⟨i, j⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hi : i < w.order
    · exact absurd (HahnSeries.coeff_eq_zero_of_lt_order hi) hp.1
    · have hj : j < -1 := by omega
      exact absurd ((seriesLogDeriv_order_and_residue hu0).1 j hj) hp.2.1
  have hterm2 : (w * (embedSq n * (seriesDeriv v * v⁻¹))).coeff k0 = 0 := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hne : embedSq n ≠ 0 := fun h => hn0 (embedSq_injective (h.trans (map_zero _).symm))
      have hord_n : (embedSq n).order = 2 * laurentMinExp n := embedSq_order hn0
      rw [← mul_assoc, HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro ⟨i, j⟩ hp
      rw [Finset.mem_antidiagonal] at hp
      have hwn : (w * embedSq n).order = w.order + (embedSq n).order := hahn_order_mul hw0 hne
      by_cases hi : i < (w * embedSq n).order
      · exact absurd (HahnSeries.coeff_eq_zero_of_lt_order hi) hp.1
      · have hj : j < -1 := by omega
        exact absurd ((seriesLogDeriv_order_and_residue hv0).1 j hj) hp.2.1
  rw [hterm1, hterm2, sub_zero]

/-- Upper width bound `laurentWidth (pellR0 c n X Y) ≤ 4 * laurentDeg c + laurentDeg n`
by applying `pellR0_minExp_ge` at both `0` and `∞` (via `laurentFlip`). -/
theorem pellR0_width_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c n X Y : LaurentPolynomial K) (hc : IsNonconstantLaurent c)
    (hpell : X ^ 2 - ((c ^ 4) ^ 2 - 1) * Y ^ 2 = 1)
    (hR0 : pellR0 c n X Y ≠ 0) :
    laurentWidth (pellR0 c n X Y) ≤ 4 * laurentDeg c + laurentDeg n := by
  have hmin := pellR0_minExp_ge c n X Y hc hpell hR0
  have hpell_f : (laurentFlip X) ^ 2 - (((laurentFlip c) ^ 4) ^ 2 - 1) * (laurentFlip Y) ^ 2 = 1 := by
    have h := congrArg laurentFlip hpell
    simpa [map_sub, map_mul, map_pow, map_one] using h
  have hR0_flip : pellR0 (laurentFlip c) (laurentFlip n) (laurentFlip X) (laurentFlip Y) =
      -(T (-2) * laurentFlip (pellR0 c n X Y)) := by
    dsimp only [pellR0]
    have hcf : (laurentFlip c) ^ 4 = laurentFlip (c ^ 4) := by rw [map_pow]
    rw [hcf, laurentDeriv_flip, laurentDeriv_flip, laurentDeriv_flip]
    simp only [map_add, map_sub, map_mul, map_pow, map_one]
    ring
  have hR0f_ne : pellR0 (laurentFlip c) (laurentFlip n) (laurentFlip X) (laurentFlip Y) ≠ 0 := by
    rw [hR0_flip]
    exact neg_ne_zero.mpr (mul_ne_zero (laurent_T_ne_zero _) (laurentFlip_ne_zero hR0))
  have hmin_f := pellR0_minExp_ge (laurentFlip c) (laurentFlip n) (laurentFlip X) (laurentFlip Y)
    (laurentFlip_nonconstant hc) hpell_f hR0f_ne
  have hmin_f_eq :
      laurentMinExp (pellR0 (laurentFlip c) (laurentFlip n) (laurentFlip X) (laurentFlip Y)) =
      -2 - laurentMaxExp (pellR0 c n X Y) := by
    rw [hR0_flip]
    have hneg_min : ∀ f : LaurentPolynomial K, laurentMinExp (-f) = laurentMinExp f := by
      intro f
      unfold laurentMinExp
      have hs : (-f).coeff.support = f.coeff.support := by
        ext j; simp [Finsupp.mem_support_iff]
      simp only [hs]
    rw [hneg_min, laurentMinExp_mul (laurent_T_ne_zero _) (laurentFlip_ne_zero hR0)]
    have hTmin : laurentMinExp (T (-2) : LaurentPolynomial K) = -2 := by
      have hs : (T (-2) : LaurentPolynomial K).coeff.support = {-2} := by
        simpa using LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero (one_ne_zero : (1 : K) ≠ 0) (-2)
      simp [laurentMinExp, hs]
    rw [hTmin, laurentMinExp_flip]
    ring
  have hpz_c : laurentPoleZero (laurentFlip c) = laurentPoleInf c := by
    unfold laurentPoleZero laurentPoleInf; rw [laurentMinExp_flip, neg_neg]
  have hpz_n : laurentPoleZero (laurentFlip n) = laurentPoleInf n := by
    unfold laurentPoleZero laurentPoleInf; rw [laurentMinExp_flip, neg_neg]
  rw [hmin_f_eq, hpz_c, hpz_n] at hmin_f
  have hw := laurentWidth_coe (pellR0 c n X Y)
  zify
  rw [hw]
  unfold laurentDeg
  push_cast
  omega

/-- Helper: when `0 < laurentPoleZero c`, `v = embedSq (c^4) + w` has `v.order ≠ 0`. -/
theorem hahn_v_order_ne_zero {K : Type*} [Field K] [CharZero K]
    {c : LaurentPolynomial K} (hc : IsNonconstantLaurent c) (hpz : 0 < laurentPoleZero c)
    {w : HahnSeries ℤ K} (hw_sq : w ^ 2 = embedSq ((c ^ 4) ^ 2 - 1)) :
    (embedSq (c ^ 4) + w).order ≠ 0 := by
  set b := c ^ 4
  set v := embedSq b + w
  set vbar := embedSq b - w
  have hv_inv : v * vbar = 1 := by
    calc
      v * vbar = (embedSq b) ^ 2 - w ^ 2 := by dsimp only [v, vbar]; ring
      _ = embedSq (b ^ 2 - (b ^ 2 - 1)) := by rw [hw_sq]; simp [map_sub, map_pow]
      _ = 1 := by simp
  have hv0 : v ≠ 0 := left_ne_zero_of_mul_eq_one hv_inv
  have hvbar0 : vbar ≠ 0 := right_ne_zero_of_mul_eq_one hv_inv
  have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h])
  intro h0
  have hvbar_ord : vbar.order = 0 := by
    have h := hahn_order_mul hv0 hvbar0
    rw [hv_inv, HahnSeries.order_one, h0, zero_add] at h
    exact h.symm
  have hsum : v + vbar = HahnSeries.single 0 2 * embedSq b := by
    dsimp only [v, vbar]
    have h2 : HahnSeries.single (0 : ℤ) (2 : K) = 2 := by
      simpa using hahn_single_zero_ofNat (K := K) 2
    rw [h2]; ring
  have hb_min_neg : laurentMinExp b < 0 := by
    rw [show b = c ^ 4 from rfl, laurentMinExp_pow hc0 4]
    unfold laurentPoleZero at hpz; omega
  have hRHS_ne : (HahnSeries.single (0 : ℤ) (2 : K) * embedSq b).coeff (2 * laurentMinExp b) ≠ 0 := by
    rw [HahnSeries.coeff_single_mul, sub_zero, embedSq_coeff]
    simp only [Int.mul_emod_right, ↓reduceIte, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    exact mul_ne_zero two_ne_zero (Finsupp.mem_support_iff.mp (laurentMinExp_mem_support (pow_ne_zero 4 hc0)))
  have hLHS_0 : (v + vbar).coeff (2 * laurentMinExp b) = 0 := by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order (by omega),
      HahnSeries.coeff_eq_zero_of_lt_order (by omega), add_zero]
  rw [hsum] at hLHS_0
  exact hRHS_ne hLHS_0

/-- Single-test converse for a constant proposed index `n = C n₀` (`n₀ : K`). -/
theorem laurent_single_test_of_const {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c X Y H0 J : LaurentPolynomial K) (n0 : K)
    (hc : IsNonconstantLaurent c)
    (heq : PellSingleEq 4 c (C n0) X Y H0 J) :
    ∃ k : ℤ, n0 = (k : K) ∧
      X = Polynomial.aeval (c ^ 4) (pellX k) ∧
      Y = Polynomial.aeval (c ^ 4) (pellY k) ∧
      H0 = Polynomial.aeval (c ^ 4) (pellH0 k) ∧
      J = Polynomial.aeval (c ^ 4) (pellJ k) := by
  have hR0_zero : pellR0 c (C n0) X Y = 0 := by
    by_contra hne
    have hw_le := pellR0_width_le c (C n0) X Y hc heq.1 hne
    have hndeg : laurentDeg (C n0) = 0 := by
      by_cases h0 : n0 = 0
      · subst h0; simp [laurentDeg, laurentPoleZero, laurentPoleInf, laurentMinExp, laurentMaxExp]
      · have hs : (C n0 : LaurentPolynomial K).coeff.support = {0} := by
          simpa using LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero h0 0
        simp [laurentDeg, laurentPoleZero, laurentPoleInf, laurentMinExp, laurentMaxExp, hs]
    have hD_dvd : ((c ^ 4) ^ 2 - 1) ∣ pellR0 c (C n0) X Y := by
      dsimp only [pellR0]; rw [heq.2.2]
      exact ⟨X * laurentDeriv Y - Y * laurentDeriv X + laurentDeriv (c ^ 4) * J, by ring⟩
    have hw_D := laurentWidth_le_of_dvd hD_dvd hne
    have h7d := laurent_nonsquare_and_width_lower_bound.2.2.1 c 4 hc (by omega)
    rw [show (c ^ 4) ^ 2 = c ^ (2 * 4) by ring] at hw_D
    have hd_pos := laurentDeg_pos_of_nonconstant hc
    omega
  suffices hmain : ∀ (c' X' Y' H0' J' : LaurentPolynomial K),
      IsNonconstantLaurent c' → 0 < laurentPoleZero c' →
      PellSingleEq 4 c' (C n0) X' Y' H0' J' →
      pellR0 c' (C n0) X' Y' = 0 →
      ∃ k : ℤ, n0 = (k : K) ∧
        X' = Polynomial.aeval (c' ^ 4) (pellX k) ∧
        Y' = Polynomial.aeval (c' ^ 4) (pellY k) ∧
        H0' = Polynomial.aeval (c' ^ 4) (pellH0 k) ∧
        J' = Polynomial.aeval (c' ^ 4) (pellJ k) by
    by_cases hpz : 0 < laurentPoleZero c
    · exact hmain c X Y H0 J hc hpz heq hR0_zero
    · have hpi : 0 < laurentPoleInf c := by
        have := laurentDeg_pos_of_nonconstant hc; unfold laurentDeg at this; omega
      have hpz_f : 0 < laurentPoleZero (laurentFlip c) := by
        unfold laurentPoleZero laurentPoleInf at *; rw [laurentMinExp_flip, neg_neg]; exact hpi
      have heq_f : PellSingleEq 4 (laurentFlip c) (C n0) (laurentFlip X) (laurentFlip Y)
          (laurentFlip H0) (laurentFlip J) := by
        refine ⟨?_, ?_, ?_⟩
        · have h := congrArg laurentFlip heq.1; simpa [map_sub, map_mul, map_pow, map_one] using h
        · have h := congrArg laurentFlip heq.2.1; simpa [map_sub, map_mul, map_pow, map_one] using h
        · have h := congrArg laurentFlip heq.2.2; simpa [map_sub, map_mul, map_pow, map_one, laurentFlip_C] using h
      have hR0_f : pellR0 (laurentFlip c) (C n0) (laurentFlip X) (laurentFlip Y) = 0 := by
        dsimp only [pellR0]
        have hcf : (laurentFlip c) ^ 4 = laurentFlip (c ^ 4) := by rw [map_pow]
        rw [hcf, laurentDeriv_flip, laurentDeriv_flip, laurentDeriv_flip]
        have h1 :
            ((laurentFlip (c ^ 4)) ^ 2 - 1) *
                (laurentFlip X * -(T (-2) * laurentFlip (laurentDeriv Y)) -
                  laurentFlip Y * -(T (-2) * laurentFlip (laurentDeriv X))) +
              -(T (-2) * laurentFlip (laurentDeriv (c ^ 4))) *
                (laurentFlip (c ^ 4) * laurentFlip X * laurentFlip Y - C n0) =
            -(T (-2) * laurentFlip (pellR0 c (C n0) X Y)) := by
          dsimp only [pellR0]
          simp only [map_add, map_sub, map_mul, map_pow, map_one, laurentFlip_C]; ring
        rw [h1, hR0_zero, map_zero, mul_zero, neg_zero]
      obtain ⟨k, hn0k, hXf, hYf, hH0f, hJf⟩ :=
        hmain (laurentFlip c) (laurentFlip X) (laurentFlip Y) (laurentFlip H0) (laurentFlip J)
          (laurentFlip_nonconstant hc) hpz_f heq_f hR0_f
      have hflip_aeval : ∀ (P : Polynomial ℤ),
          laurentFlip (Polynomial.aeval (laurentFlip c ^ 4) P) = Polynomial.aeval (c ^ 4) P := by
        intro P
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, map_pow,
          laurentFlip_involutive]
        congr 1
        exact RingHom.ext_int _ _
      refine ⟨k, hn0k, ?_, ?_, ?_, ?_⟩
      · have h := congrArg laurentFlip hXf; rwa [laurentFlip_involutive, hflip_aeval] at h
      · have h := congrArg laurentFlip hYf; rwa [laurentFlip_involutive, hflip_aeval] at h
      · have h := congrArg laurentFlip hH0f; rwa [laurentFlip_involutive, hflip_aeval] at h
      · have h := congrArg laurentFlip hJf; rwa [laurentFlip_involutive, hflip_aeval] at h
  intro c' X' Y' H0' J' hc' hpz' heq' hR0'
  set b := c' ^ 4
  set D := b ^ 2 - 1
  have hD_w := (laurent_nonsquare_and_width_lower_bound.2.2.1 c' 4 hc' (by omega))
  have hD0 : D ≠ 0 := by
    intro h0
    have hdeg := laurentDeg_pos_of_nonconstant hc'
    have : c' ^ (2 * 4) - 1 = 0 := by simpa [D, b, ← pow_mul] using h0
    rw [this] at hD_w; simp [laurentWidth, laurentMinExp, laurentMaxExp] at hD_w; omega
  have hDe : embedSq D ≠ 0 := fun h => hD0 (embedSq_injective (h.trans (map_zero _).symm))
  obtain ⟨w, hw_sq, _⟩ := series_exists_sqrt_of_even_order hDe (embedSq_order hD0)
  have hw0 : w ≠ 0 := fun h => hDe (by rw [← hw_sq, h]; simp)
  have hw_lin_indep : ∀ f g : LaurentPolynomial K, embedSq f + w * embedSq g = 0 → f = 0 ∧ g = 0 := by
    intro f g hfg
    by_cases hg0 : g = 0
    · subst hg0
      simp only [map_zero, mul_zero, add_zero] at hfg
      exact ⟨embedSq_injective (hfg.trans (map_zero _).symm), rfl⟩
    · exfalso
      have hsq : embedSq (f ^ 2) = embedSq (D * g ^ 2) := by
        have h1 : embedSq f = -(w * embedSq g) := eq_neg_of_add_eq_zero_left hfg
        calc
          embedSq (f ^ 2) = (embedSq f) ^ 2 := by rw [map_pow]
          _ = w ^ 2 * (embedSq g) ^ 2 := by rw [h1]; ring
          _ = embedSq (D * g ^ 2) := by rw [hw_sq, map_mul, map_pow]
      have hf2 : f ^ 2 = D * g ^ 2 := embedSq_injective hsq
      apply laurent_pow_sub_one_not_square hc' (M := 4) (by omega)
      refine ⟨algebraMap _ _ f / algebraMap _ _ g, ?_⟩
      have hgmap : algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K)) g ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg0
      rw [show c' ^ (2 * 4) - 1 = D by dsimp only [D, b]; ring]
      have hf2m := congrArg (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K))) hf2
      simp only [map_mul, map_pow] at hf2m
      field_simp [hgmap]
      linear_combination -hf2m
  obtain ⟨hu0, hv0, hu_inv_eq, hv_inv_eq, hkey⟩ :=
    pell_hahn_key_identity c' (C n0) X' Y' w heq'.1 hw_sq
  set u : HahnSeries ℤ K := embedSq X' + w * embedSq Y'
  set v : HahnSeries ℤ K := embedSq b + w
  have hdlog : seriesDeriv u * u⁻¹ = HahnSeries.single 0 n0 * (seriesDeriv v * v⁻¹) := by
    rw [hR0', map_zero, mul_zero, embedSq_C] at hkey
    exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hw0)
  have hv_ord_ne : v.order ≠ 0 := hahn_v_order_ne_zero hc' hpz' hw_sq
  have hres : (u.order : K) = n0 * (v.order : K) := by
    have h := congrArg (fun x : HahnSeries ℤ K => x.coeff (-1)) hdlog
    rw [(seriesLogDeriv_order_and_residue hu0).2, HahnSeries.coeff_single_mul, sub_zero,
      (seriesLogDeriv_order_and_residue hv0).2] at h
    exact h
  let ratN : ℚ := (u.order : ℚ) / (v.order : ℚ)
  set p : ℤ := ratN.num
  set q : ℕ := ratN.den
  have hq_pos : 1 ≤ q := ratN.pos
  have hcop_pq : Nat.Coprime p.natAbs q := ratN.reduced
  have hn0_rat : n0 * (q : K) = (p : K) := by
    have hq_eq : (p : ℚ) / (q : ℚ) = (u.order : ℚ) / (v.order : ℚ) := Rat.num_div_den ratN
    have hv_q : (v.order : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ord_ne
    have hq_q : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcross : (p : ℚ) * (v.order : ℚ) = (u.order : ℚ) * (q : ℚ) := by
      field_simp [hv_q, hq_q] at hq_eq; linarith
    have hcrossK : (p : K) * (v.order : K) = (u.order : K) * (q : K) := by
      have := congrArg (algebraMap ℚ K) hcross
      simpa [map_mul, map_intCast, map_natCast] using this
    apply mul_right_cancel₀ (Int.cast_ne_zero.mpr hv_ord_ne)
    calc
      n0 * (q : K) * (v.order : K) = (n0 * (v.order : K)) * (q : K) := by ring
      _ = (u.order : K) * (q : K) := by rw [← hres]
      _ = (p : K) * (v.order : K) := hcrossK.symm
  set g : HahnSeries ℤ K := u ^ (q : ℤ) * v ^ (-p)
  have hg0 : g ≠ 0 := mul_ne_zero (zpow_ne_zero _ hu0) (zpow_ne_zero _ hv0)
  have hg_deriv : seriesDeriv g = 0 := by
    have h1 : seriesDeriv g * g⁻¹ = 0 := by
      dsimp only [g]
      rw [seriesDeriv_mul, mul_inv]
      have hA : seriesDeriv (u ^ (q : ℤ)) * v ^ (-p) * ((u ^ (q : ℤ))⁻¹ * (v ^ (-p))⁻¹) =
          seriesDeriv (u ^ (q : ℤ)) * (u ^ (q : ℤ))⁻¹ := by
        calc
          _ = (seriesDeriv (u ^ (q : ℤ)) * (u ^ (q : ℤ))⁻¹) * (v ^ (-p) * (v ^ (-p))⁻¹) := by ring
          _ = seriesDeriv (u ^ (q : ℤ)) * (u ^ (q : ℤ))⁻¹ := by
                rw [mul_inv_cancel₀ (zpow_ne_zero _ hv0), mul_one]
      have hB : u ^ (q : ℤ) * seriesDeriv (v ^ (-p)) * ((u ^ (q : ℤ))⁻¹ * (v ^ (-p))⁻¹) =
          seriesDeriv (v ^ (-p)) * (v ^ (-p))⁻¹ := by
        calc
          _ = (seriesDeriv (v ^ (-p)) * (v ^ (-p))⁻¹) * (u ^ (q : ℤ) * (u ^ (q : ℤ))⁻¹) := by ring
          _ = seriesDeriv (v ^ (-p)) * (v ^ (-p))⁻¹ := by
                rw [mul_inv_cancel₀ (zpow_ne_zero _ hu0), mul_one]
      rw [add_mul, hA, hB, seriesDeriv_zpow hu0 (q : ℤ), seriesDeriv_zpow hv0 (-p), hdlog]
      have hcomb :
          HahnSeries.single (0 : ℤ) ((q : ℤ) : K) * HahnSeries.single 0 n0 +
            HahnSeries.single 0 ((-p : ℤ) : K) = 0 := by
        rw [HahnSeries.single_mul_single, zero_add, hahn_single_zero_add]
        have hz : ((q : ℤ) : K) * n0 + ((-p : ℤ) : K) = 0 := by
          simp only [Int.cast_natCast, Int.cast_neg]; linear_combination hn0_rat
        rw [hz]; simp
      calc
        HahnSeries.single 0 ((q : ℤ) : K) * (HahnSeries.single 0 n0 * (seriesDeriv v * v⁻¹)) +
            HahnSeries.single 0 ((-p : ℤ) : K) * (seriesDeriv v * v⁻¹)
            = (HahnSeries.single 0 ((q : ℤ) : K) * HahnSeries.single 0 n0 +
                HahnSeries.single 0 ((-p : ℤ) : K)) * (seriesDeriv v * v⁻¹) := by ring
        _ = 0 := by rw [hcomb, zero_mul]
    exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hg0)
  have hg_const := series_const_of_deriv_eq_zero hg_deriv
  set lam : K := g.coeff 0
  have hnorm_form : ∀ a b_exp : ℤ,
      ∃ f l : LaurentPolynomial K,
        f ^ 2 - D * l ^ 2 = 1 ∧
        u ^ a * v ^ b_exp = embedSq f + w * embedSq l ∧
        (u ^ a * v ^ b_exp)⁻¹ = embedSq f - w * embedSq l := by
    have hmul_form : ∀ {z₁ z₂ : HahnSeries ℤ K} {f₁ l₁ f₂ l₂ : LaurentPolynomial K},
        f₁ ^ 2 - D * l₁ ^ 2 = 1 → f₂ ^ 2 - D * l₂ ^ 2 = 1 →
        z₁ = embedSq f₁ + w * embedSq l₁ → z₁⁻¹ = embedSq f₁ - w * embedSq l₁ →
        z₂ = embedSq f₂ + w * embedSq l₂ → z₂⁻¹ = embedSq f₂ - w * embedSq l₂ →
        ∃ f l : LaurentPolynomial K,
          f ^ 2 - D * l ^ 2 = 1 ∧
          z₁ * z₂ = embedSq f + w * embedSq l ∧
          (z₁ * z₂)⁻¹ = embedSq f - w * embedSq l := by
      intro z₁ z₂ f₁ l₁ f₂ l₂ hn1 hn2 hz1 hz1i hz2 hz2i
      refine ⟨f₁ * f₂ + D * l₁ * l₂, f₁ * l₂ + l₁ * f₂, ?_, ?_, ?_⟩
      · linear_combination (f₂ ^ 2 - D * l₂ ^ 2) * hn1 + hn2
      · rw [hz1, hz2, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul]
        linear_combination (embedSq l₁ * embedSq l₂) * hw_sq
      · rw [mul_inv, hz1i, hz2i, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul]
        linear_combination (embedSq l₁ * embedSq l₂) * hw_sq
    have hzpow_form : ∀ (z : HahnSeries ℤ K) (f₀ l₀ : LaurentPolynomial K),
        f₀ ^ 2 - D * l₀ ^ 2 = 1 →
        z = embedSq f₀ + w * embedSq l₀ → z⁻¹ = embedSq f₀ - w * embedSq l₀ →
        ∀ m : ℤ, ∃ f l : LaurentPolynomial K,
          f ^ 2 - D * l ^ 2 = 1 ∧
          z ^ m = embedSq f + w * embedSq l ∧
          (z ^ m)⁻¹ = embedSq f - w * embedSq l := by
      intro z f₀ l₀ hn0 hz hzi m
      have hnat : ∀ n : ℕ, ∃ f l : LaurentPolynomial K,
          f ^ 2 - D * l ^ 2 = 1 ∧
          z ^ n = embedSq f + w * embedSq l ∧
          (z ^ n)⁻¹ = embedSq f - w * embedSq l := by
        intro n
        induction n with
        | zero => exact ⟨1, 0, by ring, by simp, by simp⟩
        | succ n ih =>
          obtain ⟨f₁, l₁, hn1, hz1, hz1i⟩ := ih
          simpa [pow_succ] using hmul_form hn1 hn0 hz1 hz1i hz hzi
      cases m with
      | ofNat n => simpa [zpow_natCast] using hnat n
      | negSucc n =>
        obtain ⟨f₁, l₁, hn1, hz1, hz1i⟩ := hnat (n + 1)
        refine ⟨f₁, -l₁, by simpa using hn1, ?_, ?_⟩
        · rw [zpow_negSucc, hz1i, map_neg]; ring
        · rw [zpow_negSucc, inv_inv, hz1, map_neg]; ring
    intro a b_exp
    obtain ⟨f₁, l₁, hn1, h1, h1i⟩ := hzpow_form u X' Y' heq'.1 rfl hu_inv_eq a
    obtain ⟨f₂, l₂, hn2, h2, h2i⟩ := hzpow_form v b 1
      (show b ^ 2 - D * 1 ^ 2 = 1 by dsimp only [D]; ring)
      (by simp [v]) (by rw [hv_inv_eq, map_one, mul_one]) b_exp
    exact hmul_form hn1 hn2 h1 h1i h2 h2i
  have hlam_sq : lam ^ 2 = 1 := by
    obtain ⟨fg, lg, hng, hge, _⟩ := hnorm_form (q : ℤ) (-p)
    have hg_eq : embedSq fg + w * embedSq lg = HahnSeries.single 0 lam := hge.symm.trans hg_const
    have h1 : embedSq (fg - C lam) + w * embedSq lg = 0 := by
      rw [map_sub, embedSq_C]; linear_combination hg_eq
    have ⟨hfg, hlg⟩ := hw_lin_indep _ _ h1
    have hfg_eq : fg = C lam := sub_eq_zero.mp hfg
    rw [hfg_eq, hlg] at hng
    have hcoeff := congrArg (fun x : LaurentPolynomial K => x.coeff 0) hng
    simpa [← map_pow] using hcoeff
  have hlam_pm : lam = 1 ∨ lam = -1 := sq_eq_one_iff.mp hlam_sq
  have huq_eq : u ^ (q : ℤ) = HahnSeries.single 0 lam * v ^ p := by
    have h1 : g * v ^ p = HahnSeries.single 0 lam * v ^ p := by rw [hg_const]
    dsimp only [g] at h1
    rw [mul_assoc, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero, mul_one] at h1
    exact h1
  have hgcd_one : (Int.gcd p (q : ℤ) : ℤ) = 1 := by
    have h1 : Int.gcd p (q : ℤ) = Nat.gcd p.natAbs q := rfl
    rw [h1, hcop_pq.gcd_eq_one]; rfl
  set r : ℤ := Int.gcdA p (q : ℤ)
  set h : ℤ := Int.gcdB p (q : ℤ)
  have hbez : p * r + (q : ℤ) * h = 1 := by
    have := Int.gcd_eq_gcd_ab p (q : ℤ)
    rw [hgcd_one] at this; exact this.symm
  obtain ⟨f, l, hfl_norm, hz_eq, _⟩ := hnorm_form r h
  set z : HahnSeries ℤ K := u ^ r * v ^ h
  have hzq : z ^ q = (HahnSeries.single 0 lam) ^ r * v := by
    have h1 : z ^ (q : ℤ) = (u ^ (q : ℤ)) ^ r * v ^ ((q : ℤ) * h) := by
      dsimp only [z]
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm r (q : ℤ), zpow_mul, mul_comm h (q : ℤ)]
    rw [zpow_natCast] at h1
    rw [h1, huq_eq, mul_zpow, ← zpow_mul, mul_assoc, ← zpow_add₀ hv0, hbez, zpow_one]
  have hsign_r : ∃ s₁ : Bool, (HahnSeries.single (0 : ℤ) lam) ^ r =
      HahnSeries.single 0 (if s₁ then (1 : K) else -1) := by
    have hs_neg : HahnSeries.single (0 : ℤ) (-1 : K) = -1 := by
      rw [← hahn_single_zero_neg, hahn_single_zero_one]
    rcases hlam_pm with h1 | hm1
    · refine ⟨true, ?_⟩; rw [h1, hahn_single_zero_one, one_zpow]; simp
    · rw [hm1, hs_neg]
      by_cases heven : Even r
      · refine ⟨true, ?_⟩; simp [heven.neg_one_zpow]
      · refine ⟨false, ?_⟩
        have hodd : Odd r := Int.not_even_iff_odd.mp heven
        simp [hodd.neg_one_zpow, hs_neg]
  obtain ⟨s₁, hs₁⟩ := hsign_r
  rw [hs₁] at hzq
  have hcheb := cheb_pow_formula (embedSq f) (embedSq l) w (embedSq D) hw_sq
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hfl_norm, map_one]) q hq_pos
  rw [← hz_eq, hzq] at hcheb
  have hT_eq : Polynomial.aeval (embedSq f) (chebT q) = embedSq (Polynomial.aeval f (chebT q)) :=
    (intPoly_aeval_map embedSq f (chebT q)).symm
  have hU_eq : Polynomial.aeval (embedSq f) (chebU (q - 1)) =
      embedSq (Polynomial.aeval f (chebU (q - 1))) :=
    (intPoly_aeval_map embedSq f (chebU (q - 1))).symm
  have hcheb' :
      HahnSeries.single 0 (if s₁ then (1 : K) else -1) * v =
        embedSq (Polynomial.aeval f (chebT q)) +
          w * embedSq l * embedSq (Polynomial.aeval f (chebU (q - 1))) := by
    rw [← hT_eq, ← hU_eq]
    exact hcheb
  have hcomb :
      embedSq (Polynomial.aeval f (chebT q) - (if s₁ then (1 : LaurentPolynomial K) else -1) * b) +
      w * embedSq (l * Polynomial.aeval f (chebU (q - 1)) -
        (if s₁ then (1 : LaurentPolynomial K) else -1)) = 0 := by
    have hsign_e : embedSq (if s₁ then (1 : LaurentPolynomial K) else -1) =
        HahnSeries.single 0 (if s₁ then (1 : K) else -1) := by
      cases s₁
      · simp
      · simp
    simp only [map_sub, map_mul, hsign_e]
    dsimp only [v] at hcheb'
    linear_combination -hcheb'
  obtain ⟨hT_sub, hU_sub⟩ := hw_lin_indep _ _ hcomb
  have hTq : Polynomial.aeval f (chebT q) = (if s₁ then (1 : LaurentPolynomial K) else -1) * c' ^ 4 :=
    sub_eq_zero.mp hT_sub
  have hUq : l * Polynomial.aeval f (chebU (q - 1)) = (if s₁ then (1 : LaurentPolynomial K) else -1) :=
    sub_eq_zero.mp hU_sub
  have hq_one : q = 1 := by
    by_contra hne1
    exact chebyshev_laurent_root_exclusion c' f l q s₁ s₁ hc' (by omega) hTq hUq
  rw [hq_one, Nat.cast_one, mul_one] at hn0_rat
  have hD_e : embedSq D = embedSq b ^ 2 - 1 := by
    dsimp only [D]; rw [map_sub, map_pow, map_one]
  have hv_pow : v ^ p =
      embedSq (Polynomial.aeval b (pellX p)) + w * embedSq (Polynomial.aeval b (pellY p)) := by
    have hnat : ∀ m : ℕ, v ^ m =
        embedSq (Polynomial.aeval b (pellPairNat m).1) +
        w * embedSq (Polynomial.aeval b (pellPairNat m).2) := by
      intro m
      induction m with
      | zero => simp [pellPairNat]
      | succ m ih =>
        rw [pow_succ, ih]
        simp only [pellPairNat, map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X]
        dsimp only [v]
        linear_combination (embedSq (Polynomial.aeval b (pellPairNat m).2)) * (hw_sq.trans hD_e)
    cases p with
    | ofNat m => simpa [zpow_natCast, pellX, pellY] using hnat m
    | negSucc m =>
      rw [zpow_negSucc]
      have h1 := hnat (m + 1)
      apply inv_eq_of_mul_eq_one_right
      rw [h1]
      have hnorm := congrArg (Polynomial.aeval b) (pellPairNat_norm (m + 1))
      simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X] at hnorm
      have hnorm_e := congrArg embedSq hnorm
      simp only [map_sub, map_mul, map_pow, map_one] at hnorm_e
      simp only [pellX, pellY, map_neg]
      linear_combination
        -(embedSq (Polynomial.aeval b (pellPairNat (m + 1)).2) ^ 2) * (hw_sq.trans hD_e) + hnorm_e
  rw [hq_one, Nat.cast_one, zpow_one, hv_pow] at huq_eq
  rw [← embedSq_C lam] at huq_eq
  have hXY_comb :
      embedSq (X' - C lam * Polynomial.aeval b (pellX p)) +
      w * embedSq (Y' - C lam * Polynomial.aeval b (pellY p)) = 0 := by
    simp only [map_sub, map_mul]
    dsimp only [u] at huq_eq
    linear_combination huq_eq
  obtain ⟨hX_sub, hY_sub⟩ := hw_lin_indep _ _ hXY_comb
  have hX_eq : X' = C lam * Polynomial.aeval b (pellX p) := sub_eq_zero.mp hX_sub
  have hY_eq : Y' = C lam * Polynomial.aeval b (pellY p) := sub_eq_zero.mp hY_sub
  have hlam_one : lam = 1 := by
    have hbw : 0 < laurentWidth (b - 1) :=
      (laurent_nonsquare_and_width_lower_bound.2.2.2.1 c' hc').1
    obtain ⟨α, hα⟩ := laurent_exists_unit_root_of_pos_width hbw
    have hbα : laurentEvalUnit α b = 1 := sub_eq_zero.mp (by simpa [map_sub, map_one] using hα)
    have hXα : laurentEvalUnit α X' = 1 := by
      have h1 := congrArg (laurentEvalUnit α) heq'.2.1
      rw [map_sub, map_one, map_mul, hα, zero_mul] at h1
      exact sub_eq_zero.mp h1
    have hpell_α : laurentEvalUnit α (Polynomial.aeval b (pellX p)) = 1 := by
      have hcomp : laurentEvalUnit α (Polynomial.aeval b (pellX p)) =
          Polynomial.aeval (laurentEvalUnit α b) (pellX p) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1; exact RingHom.ext_int _ _
      rw [hcomp, hbα]
      have hsub := congrArg (Polynomial.aeval (1 : K)) (pellX_sub_one_eq p)
      simp only [map_sub, map_mul, map_one, Polynomial.aeval_X, sub_self, zero_mul] at hsub
      exact sub_eq_zero.mp hsub
    have hXα' := congrArg (laurentEvalUnit α) hX_eq
    rw [hXα, map_mul, laurentEvalUnit_C, hpell_α, mul_one] at hXα'
    exact hXα'.symm
  rw [hlam_one, map_one, one_mul] at hX_eq hY_eq
  have hb1_ne : b - 1 ≠ 0 := by
    intro h0
    have hbw := (laurent_nonsquare_and_width_lower_bound.2.2.2.1 c' hc').1
    rw [show c' ^ 4 - 1 = 0 from h0] at hbw
    simp [laurentWidth, laurentMinExp, laurentMaxExp] at hbw
  have hH0_eq : H0' = Polynomial.aeval b (pellH0 p) := by
    apply mul_left_cancel₀ hb1_ne
    rw [← heq'.2.1, hX_eq]
    have h := congrArg (Polynomial.aeval b) (pellX_sub_one_eq p)
    simpa [map_sub, map_mul, map_one] using h
  have hJ_eq : J' = Polynomial.aeval b (pellJ p) := by
    apply mul_left_cancel₀ hD0
    rw [← heq'.2.2, hX_eq, hY_eq, hn0_rat]
    have h := congrArg (Polynomial.aeval b) (pellXY_sub_n_eq p)
    simpa [D, map_sub, map_mul, map_pow, map_one, map_intCast] using h
  exact ⟨p, hn0_rat, hX_eq, hY_eq, hH0_eq, hJ_eq⟩

/-! ### 4. Full Converse for `PellIntSystem 4` and `PellNatSystem 4` over `LaurentPolynomial K` -/

theorem laurent_pellIntSystem_converse {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (a n : LaurentPolynomial K) (w : PellIntWitness (LaurentPolynomial K))
    (ha : IsNonconstantLaurent a) (hw : PellIntSystem 4 a n w) :
    ∃ k : ℤ, n = C (k : K) ∧ w = pellIntWitnessOf 4 a k := by
  have hn_const : ∃ n0 : K, n = C n0 := by
    by_contra hnc
    have hn_nc : IsNonconstantLaurent n := fun c h => hnc ⟨c, h⟩
    have hn_deg_pos : 0 < laurentDeg n := laurentDeg_pos_of_nonconstant hn_nc
    have hpole0_contra : ∀ (a' n' : LaurentPolynomial K) (w' : PellIntWitness (LaurentPolynomial K)),
        PellIntSystem 4 a' n' w' →
        0 < laurentPoleZero n' →
        laurentPoleInf n' ≤ laurentPoleZero n' → False := by
      intro a' n' w' hw' he_pos hle_inf
      set e := laurentPoleZero n'
      have hn'0 : n' ≠ 0 := by
        intro h0
        have he0 : laurentPoleZero n' = 0 := by
          rw [h0]; simp [laurentPoleZero, laurentMinExp]
        omega
      have hn'_min : laurentMinExp n' = -(e : ℤ) := by
        dsimp only [e, laurentPoleZero] at he_pos ⊢; omega
      have hchoice :
          ∃ (c X Y H0 J : LaurentPolynomial K),
            e ≤ laurentPoleZero c ∧ PellSingleEq 4 c n' X Y H0 J := by
        by_cases h1 : e ≤ laurentPoleZero a'
        · exact ⟨a', w'.X1, w'.Y1, w'.H1, w'.J1, h1, hw'.1⟩
        · refine ⟨a' + n', w'.X2, w'.Y2, w'.H2, w'.J2, ?_, hw'.2⟩
          have ha'_gt : -(e : ℤ) < laurentMinExp a' := by unfold laurentPoleZero at h1; omega
          have hcoeff_ne : (a' + n').coeff (-(e : ℤ)) ≠ 0 := by
            rw [laurent_coeff_add, laurent_coeff_eq_zero_of_lt_min ha'_gt, zero_add, ← hn'_min]
            exact Finsupp.mem_support_iff.mp (laurentMinExp_mem_support hn'0)
          have hle_min : laurentMinExp (a' + n') ≤ -(e : ℤ) :=
            laurentMinExp_le_of_mem_support (Finsupp.mem_support_iff.mpr hcoeff_ne)
          unfold laurentPoleZero; omega
      obtain ⟨c, X, Y, H0, J, hce, hpeq⟩ := hchoice
      have hc_nc : IsNonconstantLaurent c := by
        intro γ hγ; subst hγ
        have : laurentPoleZero (C γ) = 0 := by
          by_cases h0 : γ = 0
          · subst h0; simp [laurentPoleZero, laurentMinExp]
          · have hs : (C γ : LaurentPolynomial K).coeff.support = {0} := by
              simpa using LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero h0 0
            simp [laurentPoleZero, laurentMinExp, hs]
        omega
      have hc_deg : e ≤ laurentDeg c := by unfold laurentDeg; omega
      have hn_deg_le : laurentDeg n' ≤ 2 * laurentDeg c := by unfold laurentDeg at *; omega
      have hR0_zero : pellR0 c n' X Y = 0 := by
        by_contra hne
        have hw_le := pellR0_width_le c n' X Y hc_nc hpeq.1 hne
        have hD_dvd : ((c ^ 4) ^ 2 - 1) ∣ pellR0 c n' X Y := by
          dsimp only [pellR0]; rw [hpeq.2.2]
          exact ⟨X * laurentDeriv Y - Y * laurentDeriv X + laurentDeriv (c ^ 4) * J, by ring⟩
        have hw_D := laurentWidth_le_of_dvd hD_dvd hne
        have h7d := laurent_nonsquare_and_width_lower_bound.2.2.1 c 4 hc_nc (by omega)
        rw [show (c ^ 4) ^ 2 = c ^ (2 * 4) by ring] at hw_D
        omega
      set b := c ^ 4
      set D := b ^ 2 - 1
      have hD_w := laurent_nonsquare_and_width_lower_bound.2.2.1 c 4 hc_nc (by omega)
      have hD0 : D ≠ 0 := by
        intro h0
        have : c ^ (2 * 4) - 1 = 0 := by simpa [D, b, ← pow_mul] using h0
        rw [this] at hD_w; simp [laurentWidth, laurentMinExp, laurentMaxExp] at hD_w; omega
      have hDe : embedSq D ≠ 0 := fun h => hD0 (embedSq_injective (h.trans (map_zero _).symm))
      obtain ⟨w, hw_sq, _⟩ := series_exists_sqrt_of_even_order hDe (embedSq_order hD0)
      have hw0 : w ≠ 0 := fun h => hDe (by rw [← hw_sq, h]; simp)
      obtain ⟨hu0, hv0, _, _, hkey⟩ := pell_hahn_key_identity c n' X Y w hpeq.1 hw_sq
      set u : HahnSeries ℤ K := embedSq X + w * embedSq Y
      set v : HahnSeries ℤ K := embedSq b + w
      have hdlog : seriesDeriv u * u⁻¹ = embedSq n' * (seriesDeriv v * v⁻¹) := by
        rw [hR0_zero, map_zero, mul_zero] at hkey
        exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hw0)
      have hv_ord_ne : v.order ≠ 0 := hahn_v_order_ne_zero hc_nc (by omega) hw_sq
      have hvlog_ne : seriesDeriv v * v⁻¹ ≠ 0 := by
        intro h0
        have := congrArg (fun x : HahnSeries ℤ K => x.coeff (-1)) h0
        rw [(seriesLogDeriv_order_and_residue hv0).2, HahnSeries.coeff_zero] at this
        exact Int.cast_ne_zero.mpr hv_ord_ne this
      have hvlog_ord : (seriesDeriv v * v⁻¹).order = -1 := by
        apply le_antisymm
        · exact HahnSeries.order_le_of_coeff_ne_zero (by
            rw [(seriesLogDeriv_order_and_residue hv0).2]; exact Int.cast_ne_zero.mpr hv_ord_ne)
        · by_contra hlt
          exact hahn_coeff_order_ne_zero hvlog_ne
            ((seriesLogDeriv_order_and_residue hv0).1 _ (by omega))
      have hne_n : embedSq n' ≠ 0 := fun h => hn'0 (embedSq_injective (h.trans (map_zero _).symm))
      have hRHS_ord : (embedSq n' * (seriesDeriv v * v⁻¹)).order = -2 * (e : ℤ) - 1 := by
        rw [hahn_order_mul hne_n hvlog_ne, embedSq_order hn'0, hn'_min, hvlog_ord]; ring
      have hRHS_ne := hahn_coeff_order_ne_zero (mul_ne_zero hne_n hvlog_ne)
      rw [hRHS_ord, ← hdlog] at hRHS_ne
      exact hRHS_ne ((seriesLogDeriv_order_and_residue hu0).1 _ (by omega))
    by_cases h0inf : laurentPoleInf n ≤ laurentPoleZero n
    · exact hpole0_contra a n w hw (by unfold laurentDeg at hn_deg_pos; omega) h0inf
    · let wf : PellIntWitness (LaurentPolynomial K) :=
        ⟨laurentFlip w.X1, laurentFlip w.Y1, laurentFlip w.H1, laurentFlip w.J1,
         laurentFlip w.X2, laurentFlip w.Y2, laurentFlip w.H2, laurentFlip w.J2⟩
      have hwf : PellIntSystem 4 (laurentFlip a) (laurentFlip n) wf := by
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
        · have h := congrArg laurentFlip hw.1.1; simpa [wf, map_sub, map_mul, map_pow, map_one] using h
        · have h := congrArg laurentFlip hw.1.2.1; simpa [wf, map_sub, map_mul, map_pow, map_one] using h
        · have h := congrArg laurentFlip hw.1.2.2; simpa [wf, map_sub, map_mul, map_pow, map_one] using h
        · have h := congrArg laurentFlip hw.2.1; simpa [wf, map_add, map_sub, map_mul, map_pow, map_one] using h
        · have h := congrArg laurentFlip hw.2.2.1; simpa [wf, map_add, map_sub, map_mul, map_pow, map_one] using h
        · have h := congrArg laurentFlip hw.2.2.2; simpa [wf, map_add, map_sub, map_mul, map_pow, map_one] using h
      have hpz_f : laurentPoleZero (laurentFlip n) = laurentPoleInf n := by
        unfold laurentPoleZero laurentPoleInf; rw [laurentMinExp_flip, neg_neg]
      have hpi_f : laurentPoleInf (laurentFlip n) = laurentPoleZero n := by
        unfold laurentPoleZero laurentPoleInf; rw [laurentMaxExp_flip]
      exact hpole0_contra (laurentFlip a) (laurentFlip n) wf hwf
        (by rw [hpz_f]; unfold laurentDeg at hn_deg_pos; omega)
        (by rw [hpz_f, hpi_f]; omega)
  obtain ⟨n0, rfl⟩ := hn_const
  have ha2_nc : IsNonconstantLaurent (a + C n0) := by
    intro γ hγ; apply ha (γ - n0); rw [map_sub]; linear_combination hγ
  obtain ⟨k, hn0k, hX1, hY1, hH1, hJ1⟩ := laurent_single_test_of_const a w.X1 w.Y1 w.H1 w.J1 n0 ha hw.1
  obtain ⟨k2, hn0k2, hX2, hY2, hH2, hJ2⟩ := laurent_single_test_of_const (a + C n0) w.X2 w.Y2 w.H2 w.J2 n0 ha2_nc hw.2
  have hk_eq : k2 = k := Int.cast_injective (hn0k2.symm.trans hn0k)
  subst k2
  refine ⟨k, by rw [hn0k], ?_⟩
  cases w
  simp only [pellIntWitnessOf] at hX1 hY1 hH1 hJ1 hX2 hY2 hH2 hJ2 ⊢
  have hC : C (k : K) = (k : LaurentPolynomial K) := map_intCast C k
  rw [hn0k, hC] at hX2 hY2 hH2 hJ2
  congr 1

theorem laurent_pellNatSystem_converse {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (a n : LaurentPolynomial K) (w : PellNatWitness (LaurentPolynomial K))
    (ha : IsNonconstantLaurent a) (hw : PellNatSystem 4 a n w) :
    ∃ k : ℕ, n = C (k : K) ∧ w = pellNatWitnessOf 4 a k := by
  obtain ⟨kZ, rfl, hwn⟩ := laurent_pellIntSystem_converse a n w.wn ha hw.1
  obtain ⟨mZ, hmZ, hwm⟩ := laurent_pellIntSystem_converse a w.m w.wm ha hw.2.1
  have hw45 : 0 < laurentWidth (4 * a ^ 4 - 5) :=
    (laurent_nonsquare_and_width_lower_bound.2.2.2.1 a ha).2
  obtain ⟨α, hα⟩ := laurent_exists_unit_root_of_pos_width hw45
  have ha4_val : laurentEvalUnit α (a ^ 4) = ((5 / 4 : ℚ) : K) := by
    have h1 : 4 * laurentEvalUnit α (a ^ 4) - 5 = 0 := by
      simpa [map_sub, map_mul, map_ofNat] using hα
    push_cast
    have h4ne : (4 : K) ≠ 0 := by norm_num
    field_simp [h4ne]
    linear_combination h1
  have hev := congrArg (laurentEvalUnit α) hw.2.2
  simp only [map_sub, map_add, map_mul, map_ofNat, hα, zero_mul, hwn, hmZ,
    laurentEvalUnit_C, pellIntWitnessOf] at hev
  have haeval_q : ∀ P : Polynomial ℤ,
      laurentEvalUnit α (Polynomial.aeval (a ^ 4) P) =
      algebraMap ℚ K (Polynomial.aeval (5 / 4 : ℚ) P) := by
    intro P
    have h1 : laurentEvalUnit α (Polynomial.aeval (a ^ 4) P) =
        Polynomial.aeval (laurentEvalUnit α (a ^ 4)) P := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1; exact RingHom.ext_int _ _
    rw [h1, ha4_val, intPoly_aeval_map (algebraMap ℚ K)]
    rfl
  erw [haeval_q (pellX kZ), haeval_q (pellY kZ)] at hev
  have h54 := congrArg (algebraMap ℚ K) (pell_eval_five_fourths_int kZ)
  simp only [map_add, map_mul, map_ofNat, map_zpow₀] at h54
  have h4eq : (4 : K) * (2 : K) ^ kZ = 4 * (mZ : K) := by linear_combination -h54 + hev
  have hqeq : (2 : ℚ) ^ kZ = (mZ : ℚ) := by
    apply (algebraMap ℚ K).injective
    have h1 : (2 : K) ^ kZ = (mZ : K) := mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) h4eq
    simpa [map_zpow₀, map_ofNat, map_intCast] using h1
  have hk_nonneg : 0 ≤ kZ := by
    by_contra hlt
    have hk_neg : kZ ≤ -1 := by omega
    have hlt1 : (2 : ℚ) ^ kZ < 1 :=
      lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num) hk_neg) (by norm_num)
    have hpos : (0 : ℚ) < (2 : ℚ) ^ kZ := zpow_pos (by norm_num) kZ
    rw [hqeq] at hlt1 hpos
    have hm_pos : (0 : ℤ) < mZ := by exact_mod_cast hpos
    have hm_lt1 : mZ < 1 := by exact_mod_cast hlt1
    omega
  lift kZ to ℕ using hk_nonneg with k
  have hm_eq : mZ = ((2 ^ k : ℕ) : ℤ) := by
    rw [zpow_natCast] at hqeq
    exact_mod_cast hqeq.symm
  have h45_ne : 4 * a ^ 4 - 5 ≠ 0 := by
    intro h0; rw [h0] at hw45; simp [laurentWidth, laurentMinExp, laurentMaxExp] at hw45
  have hZ_eq : w.Z = Polynomial.aeval (a ^ 4) (pellZNat k) := by
    apply mul_left_cancel₀ h45_ne
    rw [← hw.2.2, hwn, hmZ, hm_eq]
    have h := congrArg (Polynomial.aeval (a ^ 4)) (pellPairNat_four_five_eq k)
    simp only [pellIntWitnessOf, pellX, pellY, map_add, map_sub, map_mul,
      map_ofNat, map_natCast, Polynomial.aeval_X] at h ⊢
    rw [Int.cast_natCast, map_natCast]
    exact h
  refine ⟨k, by simp, ?_⟩
  cases w
  simp only [pellNatWitnessOf] at hwn hmZ hwm hZ_eq ⊢
  rw [hm_eq] at hmZ hwm
  have hC2k : C (((2 ^ k : ℕ) : ℤ) : K) = ((2 ^ k : ℕ) : LaurentPolynomial K) := by
    rw [Int.cast_natCast, map_natCast]
  rw [hC2k] at hmZ
  congr 1

/-! ### 5. Lift via `LaurentEmbeddable R a` to Theorem 5.1 (`CLAIM_MAP.tsv` declaration 4) -/

/-- Theorem 1.3(1) and Theorem 5.1 (Uniform Exponent-4 Laurent Two-Pell Theorem — unconditional,
`CLAIM_MAP.tsv` declaration 4). -/
theorem thm_laurent_two_pell_single_fold_Z_and_N :
    ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] (a : R),
      LaurentEmbeddable R a →
      SingleFoldPellInt 4 a ∧
      SingleFoldPellNat 4 a ∧
      ¬ IsSquare (algebraMap R (FractionRing R) (a ^ 8 - 1)) := by
  intro R _ _ _ a hEmb
  have hint_converse : ∀ (n : R) (w : PellIntWitness R),
      PellIntSystem 4 a n w → ∃ k : ℤ, n = (k : R) ∧ w = pellIntWitnessOf 4 a k := by
    intro n w hw
    classical
    let S : Finset R := {a, n, w.X1, w.Y1, w.H1, w.J1, w.X2, w.Y2, w.H2, w.J2}
    obtain ⟨K, _, _, _, A, φ, haA, hSA, hφ_inj, hφ_nc⟩ := hEmb S (by simp [S])
    have hnA : n ∈ A := hSA n (by simp [S])
    have hX1A : w.X1 ∈ A := hSA w.X1 (by simp [S])
    have hY1A : w.Y1 ∈ A := hSA w.Y1 (by simp [S])
    have hH1A : w.H1 ∈ A := hSA w.H1 (by simp [S])
    have hJ1A : w.J1 ∈ A := hSA w.J1 (by simp [S])
    have hX2A : w.X2 ∈ A := hSA w.X2 (by simp [S])
    have hY2A : w.Y2 ∈ A := hSA w.Y2 (by simp [S])
    have hH2A : w.H2 ∈ A := hSA w.H2 (by simp [S])
    have hJ2A : w.J2 ∈ A := hSA w.J2 (by simp [S])
    let wφ : PellIntWitness (LaurentPolynomial K) :=
      ⟨φ ⟨w.X1, hX1A⟩, φ ⟨w.Y1, hY1A⟩, φ ⟨w.H1, hH1A⟩, φ ⟨w.J1, hJ1A⟩,
       φ ⟨w.X2, hX2A⟩, φ ⟨w.Y2, hY2A⟩, φ ⟨w.H2, hH2A⟩, φ ⟨w.J2, hJ2A⟩⟩
    have hwφ : PellIntSystem 4 (φ ⟨a, haA⟩) (φ ⟨n, hnA⟩) wφ := by
      have h1 : PellSingleEq 4 (⟨a, haA⟩ : A) ⟨n, hnA⟩ ⟨w.X1, hX1A⟩ ⟨w.Y1, hY1A⟩ ⟨w.H1, hH1A⟩ ⟨w.J1, hJ1A⟩ :=
        ⟨Subtype.ext hw.1.1, Subtype.ext hw.1.2.1, Subtype.ext hw.1.2.2⟩
      have h2 : PellSingleEq 4 ((⟨a, haA⟩ : A) + ⟨n, hnA⟩) ⟨n, hnA⟩ ⟨w.X2, hX2A⟩ ⟨w.Y2, hY2A⟩ ⟨w.H2, hH2A⟩ ⟨w.J2, hJ2A⟩ :=
        ⟨Subtype.ext hw.2.1, Subtype.ext hw.2.2.1, Subtype.ext hw.2.2.2⟩
      have h2φ := pellSingleEq_map φ h2
      rw [map_add] at h2φ
      exact ⟨pellSingleEq_map φ h1, h2φ⟩
    obtain ⟨k, hnk, hw_eq⟩ := laurent_pellIntSystem_converse (φ ⟨a, haA⟩) (φ ⟨n, hnA⟩) wφ hφ_nc hwφ
    have hnk' : (⟨n, hnA⟩ : A) = (k : A) := by
      apply hφ_inj; rw [hnk, map_intCast, map_intCast]
    have hn_eq : n = (k : R) := congrArg Subtype.val hnk'
    have pull : ∀ (y : A) (x : A) (P : Polynomial ℤ),
        φ y = Polynomial.aeval (φ x) P → (y : R) = Polynomial.aeval (x : R) P := by
      intro y x P h
      have h1 : y = Polynomial.aeval x P := hφ_inj (h.trans (intPoly_aeval_map φ x P).symm)
      have h2 := congrArg Subtype.val h1
      rwa [show ((Polynomial.aeval x P : A) : R) = A.subtype (Polynomial.aeval x P) from rfl,
        intPoly_aeval_map A.subtype x P] at h2
    have hX1 := pull ⟨w.X1, hX1A⟩ (⟨a, haA⟩ ^ 4) (pellX k) (by rw [map_pow]; exact congrArg PellIntWitness.X1 hw_eq)
    have hY1 := pull ⟨w.Y1, hY1A⟩ (⟨a, haA⟩ ^ 4) (pellY k) (by rw [map_pow]; exact congrArg PellIntWitness.Y1 hw_eq)
    have hH1 := pull ⟨w.H1, hH1A⟩ (⟨a, haA⟩ ^ 4) (pellH0 k) (by rw [map_pow]; exact congrArg PellIntWitness.H1 hw_eq)
    have hJ1 := pull ⟨w.J1, hJ1A⟩ (⟨a, haA⟩ ^ 4) (pellJ k) (by rw [map_pow]; exact congrArg PellIntWitness.J1 hw_eq)
    have hX2 := pull ⟨w.X2, hX2A⟩ ((⟨a, haA⟩ + (k : A)) ^ 4) (pellX k) (by rw [map_pow, map_add, map_intCast]; exact congrArg PellIntWitness.X2 hw_eq)
    have hY2 := pull ⟨w.Y2, hY2A⟩ ((⟨a, haA⟩ + (k : A)) ^ 4) (pellY k) (by rw [map_pow, map_add, map_intCast]; exact congrArg PellIntWitness.Y2 hw_eq)
    have hH2 := pull ⟨w.H2, hH2A⟩ ((⟨a, haA⟩ + (k : A)) ^ 4) (pellH0 k) (by rw [map_pow, map_add, map_intCast]; exact congrArg PellIntWitness.H2 hw_eq)
    have hJ2 := pull ⟨w.J2, hJ2A⟩ ((⟨a, haA⟩ + (k : A)) ^ 4) (pellJ k) (by rw [map_pow, map_add, map_intCast]; exact congrArg PellIntWitness.J2 hw_eq)
    refine ⟨k, hn_eq, ?_⟩
    cases w
    simp only [pellIntWitnessOf] at hX1 hY1 hH1 hJ1 hX2 hY2 hH2 hJ2 ⊢
    congr 1
  have hnat_converse : ∀ (n : R) (w : PellNatWitness R),
      PellNatSystem 4 a n w → ∃ k : ℕ, n = (k : R) ∧ w = pellNatWitnessOf 4 a k := by
    intro n w hw
    classical
    let S : Finset R :=
      {a, n, w.m, w.Z,
       w.wn.X1, w.wn.Y1, w.wn.H1, w.wn.J1, w.wn.X2, w.wn.Y2, w.wn.H2, w.wn.J2,
       w.wm.X1, w.wm.Y1, w.wm.H1, w.wm.J1, w.wm.X2, w.wm.Y2, w.wm.H2, w.wm.J2}
    obtain ⟨K, _, _, _, A, φ, haA, hSA, hφ_inj, hφ_nc⟩ := hEmb S (by simp [S])
    have hnA : n ∈ A := hSA n (by simp [S])
    have hmA : w.m ∈ A := hSA w.m (by simp [S])
    have hZA : w.Z ∈ A := hSA w.Z (by simp [S])
    let aA : A := ⟨a, haA⟩
    let nA : A := ⟨n, hnA⟩
    let mA : A := ⟨w.m, hmA⟩
    let ZA : A := ⟨w.Z, hZA⟩
    let wnA : PellIntWitness A :=
      ⟨⟨w.wn.X1, hSA _ (by simp [S])⟩, ⟨w.wn.Y1, hSA _ (by simp [S])⟩,
       ⟨w.wn.H1, hSA _ (by simp [S])⟩, ⟨w.wn.J1, hSA _ (by simp [S])⟩,
       ⟨w.wn.X2, hSA _ (by simp [S])⟩, ⟨w.wn.Y2, hSA _ (by simp [S])⟩,
       ⟨w.wn.H2, hSA _ (by simp [S])⟩, ⟨w.wn.J2, hSA _ (by simp [S])⟩⟩
    let wmA : PellIntWitness A :=
      ⟨⟨w.wm.X1, hSA _ (by simp [S])⟩, ⟨w.wm.Y1, hSA _ (by simp [S])⟩,
       ⟨w.wm.H1, hSA _ (by simp [S])⟩, ⟨w.wm.J1, hSA _ (by simp [S])⟩,
       ⟨w.wm.X2, hSA _ (by simp [S])⟩, ⟨w.wm.Y2, hSA _ (by simp [S])⟩,
       ⟨w.wm.H2, hSA _ (by simp [S])⟩, ⟨w.wm.J2, hSA _ (by simp [S])⟩⟩
    let wnf : PellIntWitness (LaurentPolynomial K) :=
      ⟨φ wnA.X1, φ wnA.Y1, φ wnA.H1, φ wnA.J1, φ wnA.X2, φ wnA.Y2, φ wnA.H2, φ wnA.J2⟩
    let wmf : PellIntWitness (LaurentPolynomial K) :=
      ⟨φ wmA.X1, φ wmA.Y1, φ wmA.H1, φ wmA.J1, φ wmA.X2, φ wmA.Y2, φ wmA.H2, φ wmA.J2⟩
    let wφ : PellNatWitness (LaurentPolynomial K) := ⟨wnf, φ mA, wmf, φ ZA⟩
    have hwφ : PellNatSystem 4 (φ aA) (φ nA) wφ := by
      have h1a : PellSingleEq 4 aA nA wnA.X1 wnA.Y1 wnA.H1 wnA.J1 :=
        ⟨Subtype.ext hw.1.1.1, Subtype.ext hw.1.1.2.1, Subtype.ext hw.1.1.2.2⟩
      have h1b : PellSingleEq 4 (aA + nA) nA wnA.X2 wnA.Y2 wnA.H2 wnA.J2 :=
        ⟨Subtype.ext hw.1.2.1, Subtype.ext hw.1.2.2.1, Subtype.ext hw.1.2.2.2⟩
      have h2a : PellSingleEq 4 aA mA wmA.X1 wmA.Y1 wmA.H1 wmA.J1 :=
        ⟨Subtype.ext hw.2.1.1.1, Subtype.ext hw.2.1.1.2.1, Subtype.ext hw.2.1.1.2.2⟩
      have h2b : PellSingleEq 4 (aA + mA) mA wmA.X2 wmA.Y2 wmA.H2 wmA.J2 :=
        ⟨Subtype.ext hw.2.1.2.1, Subtype.ext hw.2.1.2.2.1, Subtype.ext hw.2.1.2.2.2⟩
      have h3 : 4 * wnA.X1 + 3 * wnA.Y1 - 4 * mA = (4 * aA ^ 4 - 5) * ZA := Subtype.ext hw.2.2
      refine ⟨⟨pellSingleEq_map φ h1a, by simpa [map_add] using pellSingleEq_map φ h1b⟩,
              ⟨pellSingleEq_map φ h2a, by simpa [map_add] using pellSingleEq_map φ h2b⟩, ?_⟩
      have h3φ := congrArg φ h3
      simpa [wφ, wnf, map_add, map_sub, map_mul, map_pow, map_ofNat] using h3φ
    obtain ⟨k, hnk, hw_eq⟩ := laurent_pellNatSystem_converse (φ aA) (φ nA) wφ hφ_nc hwφ
    have hnk' : nA = (k : A) := by
      apply hφ_inj; rw [hnk, map_natCast, map_natCast]
    have hn_eq : n = (k : R) := congrArg Subtype.val hnk'
    have hm_eq : w.m = ((2 ^ k : ℕ) : R) := by
      have h1 : mA = ((2 ^ k : ℕ) : A) := by
        apply hφ_inj
        have hmφ := congrArg PellNatWitness.m hw_eq
        dsimp only [wφ, pellNatWitnessOf] at hmφ
        rw [map_natCast, hmφ]
      exact congrArg Subtype.val h1
    have hwn_eq : w.wn = pellIntWitnessOf 4 a (k : ℤ) := by
      obtain ⟨k', hk', hwn'⟩ := hint_converse n w.wn hw.1
      have : k' = (k : ℤ) := Int.cast_injective (hk'.symm.trans (by simpa using hn_eq))
      rwa [this] at hwn'
    have hwm_eq : w.wm = pellIntWitnessOf 4 a ((2 ^ k : ℕ) : ℤ) := by
      obtain ⟨m', hm', hwm'⟩ := hint_converse w.m w.wm hw.2.1
      have : m' = ((2 ^ k : ℕ) : ℤ) := Int.cast_injective (hm'.symm.trans (by simpa using hm_eq))
      rwa [this] at hwm'
    have hZ_eq : w.Z = Polynomial.aeval (a ^ 4) (pellZNat k) := by
      have h1 : ZA = Polynomial.aeval (aA ^ 4) (pellZNat k) := by
        apply hφ_inj
        rw [intPoly_aeval_map φ, map_pow]
        exact congrArg PellNatWitness.Z hw_eq
      have h2 := congrArg Subtype.val h1
      rwa [show ((Polynomial.aeval (aA ^ 4) (pellZNat k) : A) : R) =
          A.subtype (Polynomial.aeval (aA ^ 4) (pellZNat k)) from rfl,
        intPoly_aeval_map A.subtype] at h2
    refine ⟨k, hn_eq, ?_⟩
    cases w
    simp only [pellNatWitnessOf] at hwn_eq hm_eq hwm_eq hZ_eq ⊢
    congr 1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro k
    refine ⟨pellIntWitnessOf 4 a k, pellIntSystem_forward 4 a k, ?_⟩
    intro w hw
    obtain ⟨k', hk', hw'⟩ := hint_converse (k : R) w hw
    have : k' = k := Int.cast_injective hk'.symm
    rwa [this] at hw'
  · rintro n ⟨w, hw⟩
    obtain ⟨k, hn, _⟩ := hint_converse n w hw
    exact ⟨k, hn⟩
  · intro k
    refine ⟨pellNatWitnessOf 4 a k, pellNatSystem_forward 4 a k, ?_⟩
    intro w hw
    obtain ⟨k', hk', hw'⟩ := hnat_converse (k : R) w hw
    have : k' = k := Nat.cast_injective hk'.symm
    rwa [this] at hw'
  · rintro n ⟨w, hw⟩
    obtain ⟨k, hn, _⟩ := hnat_converse n w hw
    exact ⟨k, hn⟩
  · rintro ⟨z, hz⟩
    obtain ⟨num, den, hden, hz_eq⟩ := IsFractionRing.div_surjective (A := R) z
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    have hring_eq : (a ^ 8 - 1) * den ^ 2 = num ^ 2 := by
      apply IsFractionRing.injective R (FractionRing R)
      rw [map_mul, hz, ← hz_eq, map_pow, map_pow]
      have hdmap : algebraMap R (FractionRing R) den ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hden0
      field_simp [hdmap]
    classical
    obtain ⟨K, _, _, _, A, φ, haA, hSA, hφ_inj, hφ_nc⟩ := hEmb {a, num, den} (by simp)
    let aA : A := ⟨a, haA⟩
    let numA : A := ⟨num, hSA num (by simp)⟩
    let denA : A := ⟨den, hSA den (by simp)⟩
    have hφ_eq : (φ aA ^ 8 - 1) * φ denA ^ 2 = φ numA ^ 2 := by
      have h1 : (aA ^ 8 - 1) * denA ^ 2 = numA ^ 2 := Subtype.ext hring_eq
      have h2 := congrArg φ h1
      simpa [map_mul, map_sub, map_pow, map_one] using h2
    have hφ_den0 : φ denA ≠ 0 := fun h => hden0 (congrArg Subtype.val (hφ_inj (h.trans (map_zero _).symm)))
    apply laurent_pow_sub_one_not_square hφ_nc (M := 4) (by omega)
    refine ⟨algebraMap _ _ (φ numA) / algebraMap _ _ (φ denA), ?_⟩
    have hdmap : algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K)) (φ denA) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hφ_den0
    have h3 := congrArg (algebraMap (LaurentPolynomial K) (FractionRing (LaurentPolynomial K))) hφ_eq
    simp only [map_mul, map_sub, map_pow, map_one] at h3
    rw [show (2 * 4 : ℕ) = 8 by rfl, map_sub, map_pow, map_one]
    field_simp [hdmap]
    linear_combination h3

end PeriodFieldH10

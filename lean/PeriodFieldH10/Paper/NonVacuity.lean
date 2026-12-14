/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Inputs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Concrete Non-Vacuity Consistency Witnesses (`CLAIM_MAP.tsv` declarations 12--13)

Unconditional pure-Mathlib proofs showing that all five external-input structures in
`PeriodFieldH10.Defs.Inputs` are genuinely inhabited by concrete mathematical objects:
1. `nv_diophantine_and_curve_inputs`: inhabits `SingleFoldReInputs` and
   `CurveAndFieldH10Inputs.{0}` using `ComputabilityModel` with `IsDecidable A ↔ A = ∅ ∨ A = univ`,
   single-fold `MvPolynomial` RE tuples, `FGDomain := Unit` (`ℤ`), and `FGFunctionField := Unit`
   (`AlgebraicClosure ℚ`).
2. `nv_geometric_period_inputs`: inhabits:
   - `PureTransInputs.{0}` and `MTFamilyInputs.{0}` via `F = FractionRing (MvPolynomial ℕ (AlgebraicClosure ℚ))`
     with `Stage = Finset ℕ` and even-indexed mixed Tate family `mtField S = k(t_0, t_{2i} : i ∈ S)`;
   - `CMPeriodRingInputs.{0}` via the universal motivic CM-weight monoid algebra
     `AddMonoidAlgebra (AlgebraicClosure ℚ) LC_CM` of locally constant conjugate-sum-constant
     functions on Cantor space `ℕ → Bool`.
-/

@[expose] public section

namespace PeriodFieldH10

open scoped BigOperators

/-! ### Part 1: Concrete Witness for `SingleFoldReInputs` and `CurveAndFieldH10Inputs` -/

private def nvCompModel : ComputabilityModel where
  IsDecidable A := A = ∅ ∨ A = Set.univ
  IsRE A :=
    ∃ (m : ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
      (∀ n : ℕ, n ∈ A →
        ∃! w : Fin m → ℕ,
          MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (n : ℤ)) (fun j => (w j : ℤ))) P = 0) ∧
      (∀ n : ℕ, n ∉ A →
        ∀ w : Fin m → ℕ,
          MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (n : ℤ)) (fun j => (w j : ℤ))) P ≠ 0)
  many_one_decidable := by
    intro A B f hiff hB
    rcases hB with rfl | rfl
    · left; ext n; simp [hiff n]
    · right; ext n; simp [hiff n]
  exists_undecidable_re := by
    refine ⟨{0}, ?_, ?_⟩
    · refine ⟨0, MvPolynomial.X (Sum.inl 0), ?_, ?_⟩
      · intro n hn
        have hn0 : n = 0 := hn
        subst hn0
        refine ⟨Fin.elim0, by simp, fun w _ => Subsingleton.elim w Fin.elim0⟩
      · intro n hn w
        simp only [MvPolynomial.aeval_X, Sum.elim_inl]
        exact Nat.cast_ne_zero.mpr hn
    · rintro (h0 | huniv)
      · have : (0 : ℕ) ∈ (∅ : Set ℕ) := h0 ▸ Set.mem_singleton 0
        exact this
      · have : (1 : ℕ) ∈ ({0} : Set ℕ) := huniv.symm ▸ Set.mem_univ 1
        norm_num at this

private def nvSingleFoldRe : SingleFoldReInputs where
  comp := nvCompModel
  IsRETuple r S₀ :=
    ∃ (m : ℕ) (P : MvPolynomial (Fin r ⊕ Fin m) ℤ),
      (∀ a : Fin r → ℕ, a ∈ S₀ →
        ∃! w : Fin m → ℕ,
          MvPolynomial.aeval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P = 0) ∧
      (∀ a : Fin r → ℕ, a ∉ S₀ →
        ∀ w : Fin m → ℕ,
          MvPolynomial.aeval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P ≠ 0)
  isRETuple_one := by
    rintro U ⟨m, P, h1, h2⟩
    refine ⟨m, P, ?_, ?_⟩
    · intro a ha
      have heq : (fun i : Fin 1 => (a i : ℤ)) = fun _ : Fin 1 => (a 0 : ℤ) := by
        funext i; rw [Fin.eq_zero i]
      rw [heq]
      exact h1 (a 0) ha
    · intro a ha w
      have heq : (fun i : Fin 1 => (a i : ℤ)) = fun _ : Fin 1 => (a 0 : ℤ) := by
        funext i; rw [Fin.eq_zero i]
      rw [heq]
      exact h2 (a 0) ha w
  single_fold_nat := fun _ h => h

private theorem int_not_transcendental (a : ℤ) :
    ¬ ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval a P ≠ 0 := by
  intro hall
  exact hall (Polynomial.X - Polynomial.C a) (Polynomial.X_sub_C_ne_zero a) (by simp)

private noncomputable def nvCurveAndField : CurveAndFieldH10Inputs.{0} nvSingleFoldRe where
  CurveModel := Unit
  curveGenus _ := 0
  curvePunctures _ := 1
  curvePunctures_pos _ := Nat.one_pos
  CurveEmbeddable _ _ _ _ := False
  curve_embed_subring _ _ _ _ _ h := h
  curve_two_pell_converse _ _ _ _ _ _ _ h _ := False.elim h
  FGDomain := Unit
  fgRing _ := ℤ
  fg_generated _ := ⟨∅, by
    rw [eq_top_iff]
    intro z _
    simp⟩
  fg_domain_curves _ := ⟨Empty, inferInstance, Empty.elim, fun a ha => False.elim (int_not_transcendental a ha)⟩
  AdjunctionRing _ := ℤ
  adjDegree _ := 1
  adjWidthBound _ := 2
  adjDegree_pos _ := Nat.one_pos
  adjWidthBound_ge_two _ := le_rfl
  adj_curve_embed _ a ha := False.elim (int_not_transcendental a ha)
  AlgSystemCode := Unit
  algSysEncode _ := 0
  algSysSolComplex _ := False
  algSysSolReal _ := False
  algSysComplex_decidable := Or.inl (by ext n; simp)
  algSysReal_decidable := Or.inl (by ext n; simp)
  FGFunctionField := Unit
  ffBase _ := AlgebraicClosure ℚ
  ffField _ := AlgebraicClosure ℚ
  arbitrary_pair_single_eq_reduction _ a b hind := by
    exfalso
    have hP : MvPolynomial.X true - MvPolynomial.C a ≠ (0 : MvPolynomial Bool (AlgebraicClosure ℚ)) := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ : Bool => a + 1)) h0
      simp at h1
    have hev : MvPolynomial.aeval (fun t : Bool => if t then a else b)
        (MvPolynomial.X true - MvPolynomial.C a) = 0 := by
      simp
    exact hP (hind (hev.trans (map_zero _).symm))

/-- Concrete non-vacuity witness for `SingleFoldReInputs` and `CurveAndFieldH10Inputs`
(`CLAIM_MAP.tsv` declaration 13). -/
theorem nv_diophantine_and_curve_inputs :
    ∃ S : SingleFoldReInputs, Nonempty (CurveAndFieldH10Inputs.{0} S) :=
  ⟨nvSingleFoldRe, ⟨nvCurveAndField⟩⟩

/-! ### Part 2: Concrete Witness for `PureTransInputs` and `MTFamilyInputs` -/

private abbrev nvK : Type := AlgebraicClosure ℚ
private abbrev nvPoly : Type := MvPolynomial ℕ nvK
private abbrev nvFrac : Type := FractionRing nvPoly

private noncomputable def nvT (n : ℕ) : nvFrac :=
  algebraMap nvPoly nvFrac (MvPolynomial.X n)

private noncomputable def nvStageSet (A : Set ℕ) : IntermediateField nvK nvFrac :=
  IntermediateField.adjoin nvK (nvT '' A)

private noncomputable def nvStage (S : Finset ℕ) : IntermediateField nvK nvFrac :=
  nvStageSet (S : Set ℕ)

private lemma nv_mem_stageSet_of_vars_subset {A : Set ℕ} {p : nvPoly}
    (hp : (p.vars : Set ℕ) ⊆ A) :
    algebraMap nvPoly nvFrac p ∈ nvStageSet A := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine Subalgebra.sum_mem (nvStageSet A).toSubalgebra fun d hd => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine Subalgebra.mul_mem _ ?_ ?_
  · have : algebraMap nvPoly nvFrac (MvPolynomial.C (p.coeff d)) =
        algebraMap nvK nvFrac (p.coeff d) := rfl
    rw [this]
    exact (nvStageSet A).algebraMap_mem _
  · refine Subalgebra.prod_mem _ fun i hi => ?_
    rw [map_pow]
    refine Subalgebra.pow_mem _ ?_ _
    apply IntermediateField.subset_adjoin
    exact ⟨i, hp ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩), rfl⟩

private lemma nv_exists_frac_vars_subset {S : Finset ℕ} {x : nvFrac} (hx : x ∈ nvStage S) :
    ∃ p q : nvPoly, q ≠ 0 ∧ p.vars ⊆ S ∧ q.vars ⊆ S ∧
      x = algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q := by
  classical
  let K0 : IntermediateField nvK nvFrac :=
    { carrier := {x : nvFrac | ∃ p q : nvPoly, q ≠ 0 ∧ p.vars ⊆ S ∧ q.vars ⊆ S ∧
        x = algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q}
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, hp1, hq1v, rfl⟩ ⟨p2, q2, hq2, hp2, hq2v, rfl⟩
        refine ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2,
          (MvPolynomial.vars_mul p1 p2).trans (Finset.union_subset hp1 hp2),
          (MvPolynomial.vars_mul q1 q2).trans (Finset.union_subset hq1v hq2v), ?_⟩
        simp [map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, one_ne_zero, by simp, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, hp1, hq1v, rfl⟩ ⟨p2, q2, hq2, hp2, hq2v, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_,
          (MvPolynomial.vars_mul q1 q2).trans (Finset.union_subset hq1v hq2v), ?_⟩
        · exact (MvPolynomial.vars_add_subset _ _).trans
            (Finset.union_subset
              ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset hp1 hq2v))
              ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset hp2 hq1v)))
        · have hq1' : algebraMap nvPoly nvFrac q1 ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective nvPoly nvFrac)).mpr hq1
          have hq2' : algebraMap nvPoly nvFrac q2 ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective nvPoly nvFrac)).mpr hq2
          rw [div_add_div _ _ hq1' hq2', map_add, map_mul, map_mul, map_mul]
          ring
      zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, one_ne_zero, by simp, by simp, by
        simp; rfl⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, hp, hqv, rfl⟩
        by_cases hp0 : p = 0
        · subst hp0; exact ⟨0, 1, one_ne_zero, by simp, by simp, by simp⟩
        · exact ⟨q, p, hp0, hqv, hp, by simp [inv_div]⟩ }
  have hle : nvStage S ≤ K0 := by
    rw [nvStage, nvStageSet, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨MvPolynomial.X i, 1, one_ne_zero, ?_, by simp, by simp [nvT]⟩
    intro j hj
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hj
    exact hj ▸ hi
  exact hle hx

/-- Constant field `L` is relatively algebraically closed in `FractionRing (Polynomial L)`. -/
private lemma poly_const_relAlgClosed {L : Type*} [Field L]
    (P Q : Polynomial L) (hQ : Q ≠ 0)
    (hint : IsIntegral L (algebraMap (Polynomial L) (FractionRing (Polynomial L)) P /
      algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q)) :
    ∃ c : L, P = Polynomial.C c * Q := by
  classical
  set g := EuclideanDomain.gcd P Q
  have hg_dvd_P : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hg_dvd_Q : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hg_ne : g ≠ 0 := fun h0 => hQ (by
    rw [h0, zero_dvd_iff] at hg_dvd_Q
    exact hg_dvd_Q)
  rcases hg_dvd_P with ⟨P', hP'⟩
  rcases hg_dvd_Q with ⟨Q', hQ'⟩
  have hQ'_ne : Q' ≠ 0 := fun h0 => hQ (by rw [hQ', h0, mul_zero])
  have hcop : IsCoprime P' Q' := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    have hbez : g = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA P Q * P' + EuclideanDomain.gcdB P Q * Q')
        = (g * P') * EuclideanDomain.gcdA P Q + (g * Q') * EuclideanDomain.gcdB P Q := by ring
      _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by rw [← hP', ← hQ']
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hfrac : algebraMap (Polynomial L) (FractionRing (Polynomial L)) P /
      algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q =
      algebraMap (Polynomial L) (FractionRing (Polynomial L)) P' /
      algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q' := by
    have hg' : algebraMap (Polynomial L) (FractionRing (Polynomial L)) g ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L)))).mpr hg_ne
    calc algebraMap (Polynomial L) (FractionRing (Polynomial L)) P /
          algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q
        = (algebraMap (Polynomial L) (FractionRing (Polynomial L)) g *
            algebraMap (Polynomial L) (FractionRing (Polynomial L)) P') /
          (algebraMap (Polynomial L) (FractionRing (Polynomial L)) g *
            algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q') := by
          rw [← map_mul, ← map_mul, ← hP', ← hQ']
      _ = algebraMap (Polynomial L) (FractionRing (Polynomial L)) P' /
          algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q' :=
          mul_div_mul_left _ _ hg'
  rw [hfrac] at hint
  rcases hint with ⟨f, hf_monic, hfeval⟩
  have hQ'_map : algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L)))).mpr hQ'_ne
  set n := f.natDegree
  have hpoly_zero :
      (∑ i ∈ Finset.range (n + 1), Polynomial.C (f.coeff i) * P' ^ i * Q' ^ (n - i)) = 0 := by
    apply IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L))
    rw [map_zero, map_sum]
    have hmul : (algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q') ^ n *
        Polynomial.eval₂ (algebraMap L (FractionRing (Polynomial L)))
          (algebraMap (Polynomial L) (FractionRing (Polynomial L)) P' /
            algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q') f = 0 := by
      rw [hfeval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hC : algebraMap (Polynomial L) (FractionRing (Polynomial L)) (Polynomial.C (f.coeff i)) =
        algebraMap L (FractionRing (Polynomial L)) (f.coeff i) := rfl
    rw [map_mul, map_mul, map_pow, map_pow, hC, div_pow]
    have hsplit : (algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q') ^ n =
        (algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q') ^ (n - i) *
        (algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q') ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hin]
    rw [hsplit]
    have hpow_ne : (algebraMap (Polynomial L) (FractionRing (Polynomial L)) Q') ^ i ≠ 0 :=
      pow_ne_zero i hQ'_map
    field_simp [hpow_ne]
  have hsplit_sum :
      P' ^ n + ∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * P' ^ i * Q' ^ (n - i) = 0 := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hf_monic.coeff_natDegree,
      map_one, one_mul, add_comm] at hpoly_zero
    exact hpoly_zero
  have hQ'_dvd_Pn : Q' ∣ P' ^ n := by
    have hQ'_dvd_sum : Q' ∣ ∑ i ∈ Finset.range n,
        Polynomial.C (f.coeff i) * P' ^ i * Q' ^ (n - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hpos : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
      exact dvd_mul_of_dvd_right (dvd_pow_self Q' (Nat.ne_of_gt hpos)) _
    have hneg : P' ^ n = -(∑ i ∈ Finset.range n,
        Polynomial.C (f.coeff i) * P' ^ i * Q' ^ (n - i)) := eq_neg_of_add_eq_zero_left hsplit_sum
    rw [hneg]
    exact dvd_neg.mpr hQ'_dvd_sum
  have hQ'_unit : IsUnit Q' := by
    have hcop_pow : IsCoprime (P' ^ n) Q' := hcop.pow_left
    exact hcop_pow.isUnit_of_dvd' hQ'_dvd_Pn (dvd_refl Q')
  rcases Polynomial.isUnit_iff.mp hQ'_unit with ⟨q0, hq0_unit, hq0_eq⟩
  have hq0_ne : q0 ≠ 0 := hq0_unit.ne_zero
  set Rpoly : Polynomial L := Polynomial.C q0⁻¹ * P'
  have hR_eq : P' = Polynomial.C q0 * Rpoly := by
    simp [Rpoly, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0_ne]
  have hR_root :
      Rpoly ^ n + ∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Rpoly ^ i = 0 := by
    have hmul0 := congrArg (fun z => Polynomial.C (q0⁻¹ ^ n) * z) hsplit_sum
    simp only [mul_zero, mul_add, Finset.mul_sum] at hmul0
    rw [← hmul0]
    congr 1
    · dsimp only [Rpoly]
      rw [mul_pow, ← map_pow]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
      have h1 : q0⁻¹ ^ n * (f.coeff i * q0 ^ i * q0 ^ (n - i)) = f.coeff i := by
        have hpow : q0 ^ i * q0 ^ (n - i) = q0 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
        calc q0⁻¹ ^ n * (f.coeff i * q0 ^ i * q0 ^ (n - i))
            = f.coeff i * (q0⁻¹ ^ n * (q0 ^ i * q0 ^ (n - i))) := by ring
          _ = f.coeff i * (q0⁻¹ ^ n * q0 ^ n) := by rw [hpow]
          _ = f.coeff i * ((q0⁻¹ * q0) ^ n) := by rw [mul_pow]
          _ = f.coeff i := by rw [inv_mul_cancel₀ hq0_ne, one_pow, mul_one]
      have hQ'_C : Q' = Polynomial.C q0 := hq0_eq.symm
      rw [hQ'_C]
      calc Polynomial.C (f.coeff i) * Rpoly ^ i
          = Polynomial.C (q0⁻¹ ^ n * (f.coeff i * q0 ^ i * q0 ^ (n - i))) * Rpoly ^ i := by
              rw [h1]
        _ = Polynomial.C (q0⁻¹ ^ n) *
            (Polynomial.C (f.coeff i) * (Polynomial.C q0 * Rpoly) ^ i *
              Polynomial.C q0 ^ (n - i)) := by
              simp only [map_mul, map_pow, mul_pow]
              ring
        _ = Polynomial.C (q0⁻¹ ^ n) *
            (Polynomial.C (f.coeff i) * P' ^ i * Polynomial.C q0 ^ (n - i)) := by
              rw [← hR_eq]
  have hdeg0 : Rpoly.natDegree = 0 := by
    by_contra hpos
    have hd_pos : 0 < Rpoly.natDegree := Nat.pos_of_ne_zero hpos
    have hR_ne : Rpoly ≠ 0 := by intro h0; simp [h0] at hd_pos
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn' : n = 0 := Nat.eq_zero_of_not_pos hn0
      rw [hn'] at hR_root
      simp at hR_root
    have hdeg_pow : (Rpoly ^ n).natDegree = n * Rpoly.natDegree := Polynomial.natDegree_pow _ _
    have hdeg_sum : (∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Rpoly ^ i).natDegree <
        (Rpoly ^ n).natDegree := by
      by_cases hsum0 : (∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Rpoly ^ i) = 0
      · rw [hsum0, Polynomial.natDegree_zero, hdeg_pow]
        exact Nat.mul_pos hn_pos hd_pos
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by rw [hdeg_pow]; exact Nat.mul_pos hn_pos hd_pos, fun i hi => ?_⟩
        have hilt : i < n := Finset.mem_range.mp hi
        calc (Polynomial.C (f.coeff i) * Rpoly ^ i).natDegree
            ≤ (Polynomial.C (f.coeff i)).natDegree + (Rpoly ^ i).natDegree :=
              Polynomial.natDegree_mul_le
          _ = i * Rpoly.natDegree := by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
          _ < n * Rpoly.natDegree := Nat.mul_lt_mul_of_pos_right hilt hd_pos
          _ = (Rpoly ^ n).natDegree := hdeg_pow.symm
    have hneg_eq : Rpoly ^ n = -(∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Rpoly ^ i) :=
      eq_neg_of_add_eq_zero_left hR_root
    rw [hneg_eq, Polynomial.natDegree_neg] at hdeg_sum
    exact lt_irrefl _ hdeg_sum
  refine ⟨Rpoly.coeff 0, ?_⟩
  have hR_const : Rpoly = Polynomial.C (Rpoly.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  calc P = g * P' := hP'
    _ = g * (Polynomial.C q0 * Rpoly) := by rw [hR_eq]
    _ = g * (Q' * Polynomial.C (Rpoly.coeff 0)) := by conv_lhs => rw [hq0_eq, hR_const]
    _ = Polynomial.C (Rpoly.coeff 0) * (g * Q') := by ring
    _ = Polynomial.C (Rpoly.coeff 0) * Q := by rw [← hQ']

private lemma nv_elim_var_of_integral {S T : Finset ℕ} {i₀ : ℕ} {x : nvFrac}
    (_hST : S ⊆ T) (_hi₀T : i₀ ∈ T) (hi₀S : i₀ ∉ S)
    (hxT : x ∈ nvStage T) (hint : IsIntegral (nvStage S) x) :
    x ∈ nvStage (T.erase i₀) := by
  classical
  rcases nv_exists_frac_vars_subset hxT with ⟨p, q, hq, hpv, hqv, rfl⟩
  let R0 := MvPolynomial {j : ℕ // j ≠ i₀} nvK
  let L0 := FractionRing R0
  let eVar : Option {j : ℕ // j ≠ i₀} ≃ ℕ := Equiv.optionSubtypeNe i₀
  let ePoly : nvPoly ≃ₐ[nvK] Polynomial R0 :=
    (MvPolynomial.renameEquiv nvK eVar).symm.trans (MvPolynomial.optionEquivLeft nvK _)
  let φ : nvPoly →ₐ[nvK] Polynomial L0 :=
    (Polynomial.mapAlgHom (IsScalarTower.toAlgHom nvK R0 L0)).comp ePoly.toAlgHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R0 L0)).comp ePoly.injective
  let gLift : nvPoly →ₐ[nvK] FractionRing (Polynomial L0) :=
    (IsScalarTower.toAlgHom nvK (Polynomial L0) (FractionRing (Polynomial L0))).comp φ
  have hgLift_inj : Function.Injective gLift :=
    (IsFractionRing.injective (Polynomial L0) (FractionRing (Polynomial L0))).comp hφ_inj
  let ψ : nvFrac →ₐ[nvK] FractionRing (Polynomial L0) := IsFractionRing.liftAlgHom hgLift_inj
  have hψ_poly : ∀ r : nvPoly, ψ (algebraMap nvPoly nvFrac r) =
      algebraMap (Polynomial L0) (FractionRing (Polynomial L0)) (φ r) := by
    intro r
    change IsFractionRing.lift hgLift_inj (algebraMap nvPoly nvFrac r) = _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hφ_def : ∀ u : nvPoly, φ u = Polynomial.map (algebraMap R0 L0) (ePoly u) := fun _ => rfl
  have hφ_X_ne : ∀ j : ℕ, (hj : j ≠ i₀) →
      φ (MvPolynomial.X j) = Polynomial.C (algebraMap R0 L0 (MvPolynomial.X ⟨j, hj⟩)) := by
    intro j hj
    have hev : eVar.symm j = some ⟨j, hj⟩ := by
      apply eVar.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hren : (MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X j) =
        MvPolynomial.X (some ⟨j, hj⟩) := by
      rw [MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hev]
    rw [hφ_def]
    change Polynomial.map (algebraMap R0 L0)
      (MvPolynomial.optionEquivLeft nvK _ ((MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X j))) = _
    rw [hren, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C]
  -- Show ψ maps nvStage S into constants L0
  have hψ_stageS : ∀ y : nvStage S, ∃ c : L0,
      ψ y.1 = algebraMap L0 (FractionRing (Polynomial L0)) c := by
    intro y
    let Kconst : IntermediateField nvK nvFrac :=
      { carrier := {z : nvFrac | ∃ c : L0, ψ z = algebraMap L0 (FractionRing (Polynomial L0)) c}
        mul_mem' := by
          rintro _ _ ⟨c1, h1⟩ ⟨c2, h2⟩
          exact ⟨c1 * c2, by rw [map_mul, h1, h2, map_mul]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c1, h1⟩ ⟨c2, h2⟩
          exact ⟨c1 + c2, by rw [map_add, h1, h2, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun a => ⟨algebraMap nvK L0 a, by
          rw [AlgHom.commutes]
          rfl⟩
        inv_mem' := by
          rintro _ ⟨c, h⟩
          exact ⟨c⁻¹, by rw [map_inv₀, h, map_inv₀]⟩ }
    have hle : nvStage S ≤ Kconst := by
      rw [nvStage, nvStageSet, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, hj, rfl⟩
      have hjne : j ≠ i₀ := fun h => hi₀S (h ▸ hj)
      refine ⟨algebraMap R0 L0 (MvPolynomial.X ⟨j, hjne⟩), ?_⟩
      change ψ (algebraMap nvPoly nvFrac (MvPolynomial.X j)) = _
      rw [hψ_poly, hφ_X_ne j hjne]
      rfl
    exact hle y.2
  -- Extract ring hom θ : nvStage S →+* L0 and map the monic polynomial along θ
  let θ_fun : nvStage S → L0 := fun y => Classical.choose (hψ_stageS y)
  have hθ : ∀ y : nvStage S, ψ y.1 = algebraMap L0 (FractionRing (Polynomial L0)) (θ_fun y) :=
    fun y => Classical.choose_spec (hψ_stageS y)
  have hL0_inj : Function.Injective (algebraMap L0 (FractionRing (Polynomial L0))) :=
    (algebraMap L0 (FractionRing (Polynomial L0))).injective
  let θ : nvStage S →+* L0 :=
    { toFun := θ_fun
      map_one' := hL0_inj (by rw [← hθ]; simp)
      map_mul' := fun a b => hL0_inj (by
        have hab : ψ (a * b).1 = ψ a.1 * ψ b.1 := map_mul ψ a.1 b.1
        rw [← hθ, hab, hθ, hθ, map_mul])
      map_zero' := hL0_inj (by rw [← hθ]; simp)
      map_add' := fun a b => hL0_inj (by
        have hab : ψ (a + b).1 = ψ a.1 + ψ b.1 := map_add ψ a.1 b.1
        rw [← hθ, hab, hθ, hθ, map_add]) }
  have hint_L0 : IsIntegral L0 (algebraMap (Polynomial L0) (FractionRing (Polynomial L0)) (φ p) /
      algebraMap (Polynomial L0) (FractionRing (Polynomial L0)) (φ q)) := by
    rcases hint with ⟨f, hf_monic, hfeval⟩
    refine ⟨f.map θ, hf_monic.map θ, ?_⟩
    have hψ_eval : ψ (Polynomial.eval₂ (algebraMap (nvStage S) nvFrac)
        (algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q) f) = 0 := by
      rw [hfeval, map_zero]
    have hcomm : ∀ g : Polynomial (nvStage S),
        Polynomial.eval₂ (algebraMap L0 (FractionRing (Polynomial L0)))
          (algebraMap (Polynomial L0) (FractionRing (Polynomial L0)) (φ p) /
            algebraMap (Polynomial L0) (FractionRing (Polynomial L0)) (φ q)) (g.map θ) =
        ψ (Polynomial.eval₂ (algebraMap (nvStage S) nvFrac)
          (algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q) g) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add f1 f2 hf1 hf2 =>
        rw [Polynomial.map_add, Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, hf1, hf2]
      | monomial k c =>
        simp only [Polynomial.map_monomial, Polynomial.eval₂_monomial, map_mul, map_pow,
          map_div₀, hψ_poly]
        congr 1
        exact (hθ c).symm
    rw [hcomm f, hψ_eval]
  have hφq_ne : φ q ≠ 0 := fun h0 => hq (hφ_inj (h0.trans (map_zero φ).symm))
  rcases poly_const_relAlgClosed (φ p) (φ q) hφq_ne hint_L0 with ⟨c, hc⟩
  set d := (ePoly q).natDegree
  have hqd_ne : (ePoly q).coeff d ≠ 0 := by
    have heq_ne : ePoly q ≠ 0 := fun h0 => hq (ePoly.injective (h0.trans (map_zero ePoly).symm))
    exact Polynomial.leadingCoeff_ne_zero.mpr heq_ne
  have hcoeff_d : algebraMap R0 L0 ((ePoly p).coeff d) = c * algebraMap R0 L0 ((ePoly q).coeff d) := by
    have h1 := congrArg (fun f : Polynomial L0 => f.coeff d) hc
    simp only [φ, AlgHom.comp_apply, Polynomial.coe_mapAlgHom, Polynomial.coeff_map,
      Polynomial.coeff_C_mul] at h1
    exact h1
  have hpoly_eq_L0 : φ p * Polynomial.C (algebraMap R0 L0 ((ePoly q).coeff d)) =
      Polynomial.C (algebraMap R0 L0 ((ePoly p).coeff d)) * φ q := by
    rw [hc, hcoeff_d, map_mul]
    ring
  have hpoly_eq_R0 : ePoly p * Polynomial.C ((ePoly q).coeff d) =
      Polynomial.C ((ePoly p).coeff d) * ePoly q := by
    apply Polynomial.map_injective (algebraMap R0 L0) (IsFractionRing.injective R0 L0)
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
    exact hpoly_eq_L0
  set a : nvPoly := ePoly.symm (Polynomial.C ((ePoly p).coeff d))
  set b : nvPoly := ePoly.symm (Polynomial.C ((ePoly q).coeff d))
  have hb_ne : b ≠ 0 := by
    intro h0
    have h1 := congrArg ePoly h0
    simp only [b, AlgEquiv.apply_symm_apply, map_zero, Polynomial.C_eq_zero] at h1
    exact hqd_ne h1
  have hab_eq : p * b = a * q := by
    apply ePoly.injective
    simp only [map_mul, a, b, AlgEquiv.apply_symm_apply]
    exact hpoly_eq_R0
  have hvars_coeff : ∀ r : nvPoly, r.vars ⊆ T →
      (ePoly.symm (Polynomial.C ((ePoly r).coeff d))).vars ⊆ T.erase i₀ := by
    intro r hr
    let A0 : Subalgebra nvK R0 :=
      { carrier := {u : R0 | ∀ j ∈ u.vars, j.1 ∈ T}
        mul_mem' := fun hu hv j hj => by
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with h | h
          · exact hu j h
          · exact hv j h
        one_mem' := fun j hj => by simp at hj
        add_mem' := fun hu hv j hj => by
          rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hj) with h | h
          · exact hu j h
          · exact hv j h
        zero_mem' := fun j hj => by simp at hj
        algebraMap_mem' := fun k j hj => by
          change j ∈ (MvPolynomial.C k : R0).vars at hj
          simp at hj }
    have hePoly_r : ∀ k : ℕ, (ePoly r).coeff k ∈ A0 := by
      have hr_mem : r ∈ Algebra.adjoin nvK ((fun i : ℕ => MvPolynomial.X i) '' (T : Set ℕ)) := by
        rw [MvPolynomial.as_sum r]
        refine Subalgebra.sum_mem _ fun m hm => ?_
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
        refine Subalgebra.prod_mem _ fun i hi => Subalgebra.pow_mem _ ?_ _
        exact Algebra.subset_adjoin ⟨i, hr ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩), rfl⟩
      let B0 : Subalgebra nvK nvPoly :=
        { carrier := {u : nvPoly | ∀ k : ℕ, (ePoly u).coeff k ∈ A0}
          mul_mem' := fun hu hv k => by
            rw [map_mul, Polynomial.coeff_mul]
            exact Subalgebra.sum_mem A0 fun p _ => Subalgebra.mul_mem A0 (hu p.1) (hv p.2)
          one_mem' := fun k => by
            rw [map_one, Polynomial.coeff_one]
            split_ifs
            · exact A0.one_mem
            · exact A0.zero_mem
          add_mem' := fun hu hv k => by
            rw [map_add, Polynomial.coeff_add]
            exact A0.add_mem (hu k) (hv k)
          zero_mem' := fun k => by rw [map_zero, Polynomial.coeff_zero]; exact A0.zero_mem
          algebraMap_mem' := fun c k => by
            have : ePoly (algebraMap nvK nvPoly c) = Polynomial.C (algebraMap nvK R0 c) := by
              rw [AlgEquiv.commutes]; rfl
            rw [this, Polynomial.coeff_C]
            split_ifs
            · exact A0.algebraMap_mem c
            · exact A0.zero_mem }
      have hle : Algebra.adjoin nvK ((fun i : ℕ => MvPolynomial.X i) '' (T : Set ℕ)) ≤ B0 := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩ k
        by_cases hi0 : i = i₀
        · subst hi0
          have hev : eVar.symm i = none := by apply eVar.injective; rw [Equiv.apply_symm_apply]; rfl
          have hren : (MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X i) =
              MvPolynomial.X none := by
            rw [MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hev]
          have hX : ePoly (MvPolynomial.X i) = Polynomial.X := by
            change MvPolynomial.optionEquivLeft nvK _ ((MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X i)) = _
            rw [hren, MvPolynomial.optionEquivLeft_X_none]
          rw [hX, Polynomial.coeff_X]
          split_ifs
          · exact A0.one_mem
          · exact A0.zero_mem
        · have hev : eVar.symm i = some ⟨i, hi0⟩ := by apply eVar.injective; rw [Equiv.apply_symm_apply]; rfl
          have hren : (MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X i) =
              MvPolynomial.X (some ⟨i, hi0⟩) := by
            rw [MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hev]
          have hX : ePoly (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X ⟨i, hi0⟩) := by
            change MvPolynomial.optionEquivLeft nvK _ ((MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X i)) = _
            rw [hren, MvPolynomial.optionEquivLeft_X_some]
          rw [hX, Polynomial.coeff_C]
          split_ifs
          · intro j hj
            rw [MvPolynomial.vars_X, Finset.mem_singleton] at hj
            rw [hj]; exact hi
          · exact A0.zero_mem
      exact hle hr_mem
    have hcoeff_mem : (ePoly r).coeff d ∈ A0 := hePoly_r d
    have hsymm_C : ∀ u : R0, ePoly.symm (Polynomial.C u) = MvPolynomial.rename Subtype.val u := by
      intro u
      apply ePoly.injective
      rw [AlgEquiv.apply_symm_apply]
      induction u using MvPolynomial.induction_on with
      | C c =>
        have : MvPolynomial.rename (Subtype.val : {j : ℕ // j ≠ i₀} → ℕ) (MvPolynomial.C c) =
            algebraMap nvK nvPoly c := by simp
        rw [this, AlgEquiv.commutes]; rfl
      | add f g hf hg => simp [map_add, hf, hg]
      | mul_X f j hf =>
        simp only [map_mul, hf, MvPolynomial.rename_X]
        have hev : eVar.symm j.1 = some j := by apply eVar.injective; rw [Equiv.apply_symm_apply]; rfl
        have hren : (MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X j.1) =
            MvPolynomial.X (some j) := by
          rw [MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hev]
        have hXj : ePoly (MvPolynomial.X j.1) = Polynomial.C (MvPolynomial.X j) := by
          change MvPolynomial.optionEquivLeft nvK _ ((MvPolynomial.renameEquiv nvK eVar).symm (MvPolynomial.X j.1)) = _
          rw [hren, MvPolynomial.optionEquivLeft_X_some]
        rw [hXj]
    rw [hsymm_C]
    intro j hj
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hj) with ⟨⟨j', hj'ne⟩, hj'mem, rfl⟩
    exact Finset.mem_erase.mpr ⟨hj'ne, hcoeff_mem ⟨j', hj'ne⟩ hj'mem⟩
  have hfrac_eq : algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q =
      algebraMap nvPoly nvFrac a / algebraMap nvPoly nvFrac b := by
    have hq' : algebraMap nvPoly nvFrac q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective nvPoly nvFrac)).mpr hq
    have hb' : algebraMap nvPoly nvFrac b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective nvPoly nvFrac)).mpr hb_ne
    rw [div_eq_div_iff hq' hb', ← map_mul, ← map_mul, hab_eq]
  rw [hfrac_eq]
  exact (nvStage (T.erase i₀)).div_mem
    (nv_mem_stageSet_of_vars_subset (by exact_mod_cast hvars_coeff p hpv))
    (nv_mem_stageSet_of_vars_subset (by exact_mod_cast hvars_coeff q hqv))

private lemma nv_relAlgClosed_stage (S : Finset ℕ) : IsRelAlgClosed (nvStage S) := by
  classical
  intro x hint
  rcases IsFractionRing.div_surjective (A := nvPoly) x with ⟨p, q, hq, rfl⟩
  have hxT : algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q ∈
      nvStage (S ∪ p.vars ∪ q.vars) := by
    exact (nvStage _).div_mem
      (nv_mem_stageSet_of_vars_subset (by
        intro j hj; exact Finset.mem_union_left _ (Finset.mem_union_right _ hj)))
      (nv_mem_stageSet_of_vars_subset (by
        intro j hj; exact Finset.mem_union_right _ hj))
  suffices h : ∀ (n : ℕ) (T : Finset ℕ), S ⊆ T → (T \ S).card = n →
      algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q ∈ nvStage T →
      algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q ∈ nvStage S by
    exact h _ (S ∪ p.vars ∪ q.vars)
      (Finset.subset_union_left.trans Finset.subset_union_left) rfl hxT
  intro n
  induction n with
  | zero =>
    intro T hST hcard hx
    have hTS : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have hEq : T = S := Finset.Subset.antisymm hTS hST
    exact hEq ▸ hx
  | succ k ih =>
    intro T hST hcard hx
    have hne : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i₀, hi₀⟩
    rw [Finset.mem_sdiff] at hi₀
    have hx' := nv_elim_var_of_integral hST hi₀.1 hi₀.2 hx hint
    have hST' : S ⊆ T.erase i₀ := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hi₀.2 (h ▸ hj), hST hj⟩
    have hcard' : (T.erase i₀ \ S).card = k := by
      have h1 : T.erase i₀ \ S = (T \ S).erase i₀ := by
        ext j; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hi₀), hcard]
      simp
    exact ih (T.erase i₀) hST' hcard' hx'

private lemma nv_algIndep_stageSet {A B : Set ℕ} (hdisj : Disjoint A B) :
    AlgebraicIndependent (nvStageSet A) (fun b : B => nvT b.1) := by
  classical
  let R_Bc := MvPolynomial (Bᶜ : Set ℕ) nvK
  let L_Bc := FractionRing R_Bc
  let eSum : B ⊕ (Bᶜ : Set ℕ) ≃ ℕ := Equiv.Set.sumCompl B
  let eIter : nvPoly ≃+* MvPolynomial B R_Bc :=
    (MvPolynomial.renameEquiv nvK eSum).symm.toRingEquiv.trans
      (MvPolynomial.sumRingEquiv nvK B (Bᶜ : Set ℕ))
  let φ : nvPoly →+* MvPolynomial B L_Bc :=
    (MvPolynomial.map (algebraMap R_Bc L_Bc)).comp eIter.toRingHom
  have hφ_inj : Function.Injective φ :=
    (MvPolynomial.map_injective _ (IsFractionRing.injective R_Bc L_Bc)).comp eIter.injective
  have hφ_apply : ∀ u : nvPoly, φ u =
      MvPolynomial.map (algebraMap R_Bc L_Bc)
        (MvPolynomial.sumRingEquiv nvK B (Bᶜ : Set ℕ) (MvPolynomial.rename eSum.symm u)) := fun u => by
    simp [φ, eIter, MvPolynomial.renameEquiv_symm]
  let F_B := FractionRing (MvPolynomial B L_Bc)
  let gLift : nvPoly →+* F_B :=
    (algebraMap (MvPolynomial B L_Bc) F_B).comp φ
  have hgLift_inj : Function.Injective gLift :=
    (IsFractionRing.injective (MvPolynomial B L_Bc) F_B).comp hφ_inj
  let ψ : nvFrac →+* F_B := IsFractionRing.lift hgLift_inj
  have hψ_poly : ∀ r : nvPoly, ψ (algebraMap nvPoly nvFrac r) =
      algebraMap (MvPolynomial B L_Bc) F_B (φ r) := by
    intro r
    exact IsFractionRing.lift_algebraMap hgLift_inj r
  have hψ_in_L : ∀ y : nvStageSet A, ∃ c : L_Bc,
      ψ y.1 = algebraMap (MvPolynomial B L_Bc) F_B (MvPolynomial.C c) := by
    intro y
    let Kconst : IntermediateField nvK nvFrac :=
      { carrier := {z : nvFrac | ∃ c : L_Bc,
          ψ z = algebraMap (MvPolynomial B L_Bc) F_B (MvPolynomial.C c)}
        mul_mem' := by
          rintro _ _ ⟨c1, h1⟩ ⟨c2, h2⟩
          exact ⟨c1 * c2, by rw [map_mul, h1, h2, ← map_mul, ← map_mul]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c1, h1⟩ ⟨c2, h2⟩
          exact ⟨c1 + c2, by rw [map_add, h1, h2, ← map_add, ← map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun a => ⟨algebraMap nvK L_Bc a, by
          change ψ (algebraMap nvPoly nvFrac (MvPolynomial.C a)) = _
          rw [hψ_poly, hφ_apply, MvPolynomial.rename_C, MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C]
          rfl⟩
        inv_mem' := by
          rintro _ ⟨c, h⟩
          exact ⟨c⁻¹, by
            rw [map_inv₀, h]
            by_cases hc : c = 0
            · subst hc; simp
            · apply inv_eq_of_mul_eq_one_right
              rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]⟩ }
    have hle : nvStageSet A ≤ Kconst := by
      rw [nvStageSet, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      have haB : a ∈ (Bᶜ : Set ℕ) := Set.disjoint_left.mp hdisj ha
      have hev : eSum.symm a = Sum.inr ⟨a, haB⟩ := by
        apply eSum.injective
        simp [eSum]
      refine ⟨algebraMap R_Bc L_Bc (MvPolynomial.X ⟨a, haB⟩), ?_⟩
      change ψ (algebraMap nvPoly nvFrac (MvPolynomial.X a)) = _
      rw [hψ_poly, hφ_apply, MvPolynomial.rename_X, hev, MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C]
    exact hle y.2
  let θ_fun : nvStageSet A → L_Bc := fun y => Classical.choose (hψ_in_L y)
  have hθ : ∀ y, ψ y.1 = algebraMap (MvPolynomial B L_Bc) F_B (MvPolynomial.C (θ_fun y)) :=
    fun y => Classical.choose_spec (hψ_in_L y)
  have hC_inj : Function.Injective (fun c : L_Bc =>
      algebraMap (MvPolynomial B L_Bc) F_B (MvPolynomial.C c)) :=
    (IsFractionRing.injective (MvPolynomial B L_Bc) F_B).comp (MvPolynomial.C_injective (B : Type) L_Bc)
  let θ : nvStageSet A →+* L_Bc :=
    { toFun := θ_fun
      map_one' := hC_inj (by
        dsimp only
        have h1 : ψ (1 : nvStageSet A).1 = 1 := map_one ψ
        rw [← hθ, h1, map_one, map_one])
      map_mul' := fun x y => hC_inj (by
        dsimp only
        have hxy : ψ (x * y).1 = ψ x.1 * ψ y.1 := map_mul ψ x.1 y.1
        rw [← hθ, hxy, hθ, hθ, ← map_mul, ← map_mul])
      map_zero' := hC_inj (by
        dsimp only
        have h0 : ψ (0 : nvStageSet A).1 = 0 := map_zero ψ
        rw [← hθ, h0, map_zero, map_zero])
      map_add' := fun x y => hC_inj (by
        dsimp only
        have hxy : ψ (x + y).1 = ψ x.1 + ψ y.1 := map_add ψ x.1 y.1
        rw [← hθ, hxy, hθ, hθ, ← map_add, ← map_add]) }
  have hψ_X : ∀ b : B, ψ (nvT b.1) = algebraMap (MvPolynomial B L_Bc) F_B (MvPolynomial.X b) := by
    intro b
    have hev : eSum.symm b.1 = Sum.inl b := by apply eSum.injective; simp [eSum]
    change ψ (algebraMap nvPoly nvFrac (MvPolynomial.X b.1)) = _
    rw [hψ_poly, hφ_apply, MvPolynomial.rename_X, hev, MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X]
  rw [algebraicIndependent_iff]
  intro P hP
  have hmap0 : algebraMap (MvPolynomial B L_Bc) F_B (MvPolynomial.map θ P) = 0 := by
    have hcomm : ∀ Q : MvPolynomial B (nvStageSet A),
        ψ (MvPolynomial.aeval (fun b : B => nvT b.1) Q) =
        algebraMap (MvPolynomial B L_Bc) F_B (MvPolynomial.map θ Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.aeval_C, MvPolynomial.map_C]
        exact hθ c
      | add f g hf hg => simp [map_add, hf, hg]
      | mul_X f b hf => simp [map_mul, hf, hψ_X]
    rw [← hcomm P, hP, map_zero]
  have hmapP : MvPolynomial.map θ P = 0 :=
    (IsFractionRing.injective (MvPolynomial B L_Bc) F_B) (hmap0.trans (map_zero _).symm)
  exact MvPolynomial.map_injective θ θ.injective (hmapP.trans (map_zero _).symm)

private lemma nv_not_mem_stageSet_of_not_mem {A : Set ℕ} {i : ℕ} (hi : i ∉ A) :
    nvT i ∉ nvStageSet A := by
  intro hmem
  have hind := nv_algIndep_stageSet (A := A) (B := {i}) (Set.disjoint_singleton_right.mpr hi)
  have hP0 : MvPolynomial.aeval (fun b : ({i} : Set ℕ) => nvT b.1)
      (MvPolynomial.X ⟨i, rfl⟩ - MvPolynomial.C (⟨nvT i, hmem⟩ : nvStageSet A)) = 0 := by
    simp
  have hne : (MvPolynomial.X ⟨i, rfl⟩ - MvPolynomial.C (⟨nvT i, hmem⟩ : nvStageSet A) :
      MvPolynomial ({i} : Set ℕ) (nvStageSet A)) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => (⟨nvT i, hmem⟩ + 1 : nvStageSet A))) h0
    simp at h1
  exact hne (algebraicIndependent_iff.mp hind _ hP0)

private lemma nv_subset_of_stage_le {S₁ S₂ : Finset ℕ} (h : nvStage S₁ ≤ nvStage S₂) : S₁ ⊆ S₂ := by
  intro i hi
  by_contra hi2
  have hmem : nvT i ∈ nvStage S₁ := IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
  exact nv_not_mem_stageSet_of_not_mem hi2 (h hmem)

private lemma nv_stage_eq_of_finite {V : Finset ℕ} (K : IntermediateField (nvStage V) nvFrac)
    (hfin : Module.Finite (nvStage V) K) :
    K.restrictScalars nvK = nvStage V := by
  apply le_antisymm
  · intro x hx
    have hint : IsIntegral (nvStage V) x := by
      have h1 : IsIntegral (nvStage V) (⟨x, hx⟩ : K) :=
        IsIntegral.of_finite (nvStage V) (⟨x, hx⟩ : K)
      rcases h1 with ⟨f, hf_monic, hfeval⟩
      refine ⟨f, hf_monic, ?_⟩
      have hval : ∀ g : Polynomial (nvStage V),
          (Polynomial.eval₂ (algebraMap (nvStage V) K) (⟨x, hx⟩ : K) g).1 =
          Polynomial.eval₂ (algebraMap (nvStage V) nvFrac) x g := by
        intro g
        induction g using Polynomial.induction_on' with
        | add f1 f2 hf1 hf2 =>
          rw [Polynomial.eval₂_add, Polynomial.eval₂_add, K.coe_add, hf1, hf2]
        | monomial n c => simp [Polynomial.eval₂_monomial]
      rw [← hval f, hfeval]; rfl
    exact nv_relAlgClosed_stage V x hint
  · intro x hx
    exact K.algebraMap_mem ⟨x, hx⟩

private lemma nv_adjoin_union_stage (S₁ S₂ : Finset ℕ) :
    IntermediateField.adjoin nvK ((nvStage S₁ : Set nvFrac) ∪ (nvT '' (S₂ : Set ℕ))) =
    nvStage (S₁ ∪ S₂) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact IntermediateField.adjoin.mono nvK _ _
        (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hx
    · exact IntermediateField.subset_adjoin _ _ ⟨i, Finset.mem_union_right _ hi, rfl⟩
  · rw [nvStage, nvStageSet, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ ⟨i, hi1, rfl⟩))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hi2, rfl⟩)

private lemma nv_stage_sup (S₁ S₂ : Finset ℕ) :
    (nvStage S₁ ⊔ nvStage S₂ : IntermediateField nvK nvFrac) = nvStage (S₁ ∪ S₂) := by
  apply le_antisymm
  · exact sup_le
      (IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)))
      (IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)))
  · rw [nvStage, nvStageSet, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact le_sup_left (a := nvStage S₁) (b := nvStage S₂)
        (IntermediateField.subset_adjoin _ _ ⟨i, hi1, rfl⟩)
    · exact le_sup_right (a := nvStage S₁) (b := nvStage S₂)
        (IntermediateField.subset_adjoin _ _ ⟨i, hi2, rfl⟩)

private lemma nv_T_injective : Function.Injective nvT := by
  intro i j hij
  by_contra hne
  have hmem : nvT i ∈ nvStageSet {j} := by
    rw [hij]
    exact IntermediateField.subset_adjoin _ _ ⟨j, Set.mem_singleton j, rfl⟩
  exact nv_not_mem_stageSet_of_not_mem (by simp [hne]) hmem

private noncomputable abbrev nvPureTrans : PureTransInputs.{0} where
  k := nvK
  F := nvFrac
  piVal := nvT 0
  log2Val := nvT 1
  logPrime p := nvT (p + 2)
  Stage := Finset ℕ
  stageField := nvStage
  hodgeIndex _ := 1
  hodgeIndex_pos _ := Nat.one_pos
  stage_exhaust := by
    intro x
    rcases IsFractionRing.div_surjective (A := nvPoly) x with ⟨p, q, hq, rfl⟩
    refine ⟨p.vars ∪ q.vars, (nvStage _).div_mem ?_ ?_⟩
    · exact nv_mem_stageSet_of_vars_subset (by exact_mod_cast Finset.subset_union_left)
    · exact nv_mem_stageSet_of_vars_subset (by exact_mod_cast Finset.subset_union_right)
  stage_directed := fun V₁ V₂ => ⟨V₁ ∪ V₂,
    IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)),
    IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right))⟩
  stage_hodge_jump := fun V W hVW =>
    ⟨⊥,
     ⟨by
        have hbot : (⊥ : IntermediateField (nvStage V) nvFrac).restrictScalars nvK = nvStage V := by
          ext x; simp
        rw [hbot]; exact hVW,
      fun x _ hx => by
        have hbot : (⊥ : IntermediateField (nvStage V) nvFrac).restrictScalars nvK = nvStage V := by
          ext x; simp
        rw [hbot] at hx ⊢
        exact nv_relAlgClosed_stage V x hx⟩,
     inferInstance, by simp⟩
  stage_countable_cofinal := fun V₀ => by
    refine ⟨fun m => if m = 0 then V₀ else V₀ ∪ Finset.range m, rfl, ?_, ?_⟩
    · intro m
      cases m with
      | zero =>
        exact IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left))
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr
          (Finset.union_subset Finset.subset_union_left
            ((Finset.range_mono (Nat.le_succ _)).trans Finset.subset_union_right))))
    · rw [eq_top_iff]
      intro x _
      rcases IsFractionRing.div_surjective (A := nvPoly) x with ⟨p, q, hq, rfl⟩
      set S := p.vars ∪ q.vars
      set m := S.sup id + 1
      have hSsub : S ⊆ Finset.range m := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      have hxS : algebraMap nvPoly nvFrac p / algebraMap nvPoly nvFrac q ∈ nvStage S :=
        (nvStage S).div_mem
          (nv_mem_stageSet_of_vars_subset (by exact_mod_cast Finset.subset_union_left))
          (nv_mem_stageSet_of_vars_subset (by exact_mod_cast Finset.subset_union_right))
      have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
      have hle : nvStage S ≤ nvStage (if m = 0 then V₀ else V₀ ∪ Finset.range m) := by
        simp only [hm_ne, ↓reduceIte]
        exact IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr
          (hSsub.trans Finset.subset_union_right)))
      exact le_iSup (fun n => nvStage (if n = 0 then V₀ else V₀ ∪ Finset.range n)) m (hle hxS)
  conn_kernel_pure_trans := by
    intro V₁ V₂ K₁ K₂ hfin₁ hfin₂ hle _ _
    have hK₁ : K₁.restrictScalars nvK = nvStage V₁ := nv_stage_eq_of_finite K₁ hfin₁
    have hK₂ : K₂.restrictScalars nvK = nvStage V₂ := nv_stage_eq_of_finite K₂ hfin₂
    rw [hK₁, hK₂] at hle ⊢
    have hsub : V₁ ⊆ V₂ := nv_subset_of_stage_le hle
    refine ⟨nvT '' ((V₂ \ V₁ : Finset ℕ) : Set ℕ), (Finset.countable_toSet _).image _, hle, ?_, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨i, (Finset.mem_sdiff.mp hi).1, rfl⟩
    · have hind := nv_algIndep_stageSet (A := (V₁ : Set ℕ)) (B := ((V₂ \ V₁ : Finset ℕ) : Set ℕ))
        (by
          rw [Set.disjoint_left]
          intro i hi1 hi2
          exact (Finset.mem_sdiff.mp hi2).2 hi1)
      let e : ((V₂ \ V₁ : Finset ℕ) : Set ℕ) ≃ (nvT '' ((V₂ \ V₁ : Finset ℕ) : Set ℕ)) :=
        Equiv.Set.image nvT _ nv_T_injective
      exact (algebraicIndependent_equiv e).mp hind
    · rw [nv_adjoin_union_stage, Finset.union_sdiff_of_subset hsub]
  bot_stage := ⟨∅, by simp [nvStage, nvStageSet], rfl⟩
  base_kummer_stage := by
    refine ⟨{0, 1}, ?_, rfl, ?_⟩
    · simp [nvStage, nvStageSet]
    · have hind := nv_algIndep_stageSet (A := ∅) (B := ({0, 1} : Set ℕ)) (Set.empty_disjoint _)
      let e : Bool ≃ ({0, 1} : Set ℕ) :=
        { toFun := fun b => if b then ⟨0, by simp⟩ else ⟨1, by simp⟩
          invFun := fun x => decide (x.1 = 0)
          left_inv := fun b => by cases b <;> simp
          right_inv := fun ⟨x, hx⟩ => by
            rcases hx with rfl | rfl <;> simp }
      have hind' : AlgebraicIndependent (nvStageSet ∅) (fun b : Bool => if b then nvT 0 else nvT 1) := by
        have := hind.comp e e.injective
        convert this using 1
        funext b; cases b <;> rfl
      rw [algebraicIndependent_iff] at hind' ⊢
      intro P hP
      let ι : nvK →+* nvStageSet ∅ := algebraMap nvK (nvStageSet ∅)
      have hmap : MvPolynomial.aeval (fun b : Bool => if b then nvT 0 else nvT 1)
          (MvPolynomial.map ι P) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact hP
      have h0 := hind' _ hmap
      exact MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm)
  pi_stage := ⟨{0}, by simp [nvStage, nvStageSet], rfl⟩
  kummer_primes_indep := by
    intro S _
    let B : Set ℕ := Set.range (fun x : Option S => Option.elim' 0 (fun p => p.1 + 2) x)
    have hf_inj : Function.Injective (fun x : Option S => Option.elim' 0 (fun p => p.1 + 2) x) := by
      rintro (x | x) (y | y) h
      · rfl
      · simp at h
      · simp at h
      · simp only [Option.elim'_some] at h
        exact congrArg some (Subtype.ext (by omega))
    have hind := nv_algIndep_stageSet (A := ∅) (B := B) (Set.empty_disjoint _)
    have hind' : AlgebraicIndependent (nvStageSet ∅)
        (fun x : Option S => Option.elim' (nvT 0) (fun p => nvT (p.1 + 2)) x) := by
      let emb : Option S → B := fun x => ⟨Option.elim' 0 (fun p => p.1 + 2) x, ⟨x, rfl⟩⟩
      have hemb : Function.Injective emb := fun x y h => hf_inj (congrArg Subtype.val h)
      have := hind.comp emb hemb
      convert this using 1
      funext x; cases x <;> rfl
    rw [algebraicIndependent_iff] at hind' ⊢
    intro P hP
    let ι : nvK →+* nvStageSet ∅ := algebraMap nvK (nvStageSet ∅)
    have hmap : MvPolynomial.aeval (fun x : Option S => Option.elim' (nvT 0) (fun p => nvT (p.1 + 2)) x)
        (MvPolynomial.map ι P) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hP
    exact MvPolynomial.map_injective ι ι.injective ((hind' _ hmap).trans (map_zero _).symm)

private def nvEvenSet (S : Finset ℕ) : Finset ℕ :=
  insert 0 (S.image (· * 2))

private lemma nv_evenSet_even {S : Finset ℕ} {x : ℕ} (hx : x ∈ nvEvenSet S) : Even x := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Even.zero
  · rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    exact ⟨m, by ring⟩

private noncomputable def nvMTFamily : MTFamilyInputs.{0} nvPureTrans where
  Idx := Finset ℕ
  instNonemptyIdx := ⟨∅⟩
  mtField S := nvStage (nvEvenSet S)
  mt_directed := fun S₁ S₂ => by
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · exact IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr
        (Finset.insert_subset_insert 0 (Finset.image_subset_image Finset.subset_union_left))))
    · exact IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr
        (Finset.insert_subset_insert 0 (Finset.image_subset_image Finset.subset_union_right))))
  mt_countable_cofinal := by
    refine ⟨Finset.range, ?_, ?_⟩
    · intro m
      exact IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr
        (Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.range_mono (Nat.le_succ _))))))
    · apply le_antisymm
      · exact iSup_le fun m => le_iSup (fun S : Finset ℕ => nvStage (nvEvenSet S)) (Finset.range m)
      · refine iSup_le fun S => ?_
        set m := S.sup id + 1
        have hSsub : S ⊆ Finset.range m := fun i hi =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
        exact le_trans
          (IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr
            (Finset.insert_subset_insert 0 (Finset.image_subset_image hSsub)))))
          (le_iSup (fun n => nvStage (nvEvenSet (Finset.range n))) m)
  mt_stage_hodge_one := fun S => ⟨nvEvenSet S, rfl, rfl⟩
  mt_contains_pi := fun S =>
    IntermediateField.subset_adjoin nvK _ ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self 0 _), rfl⟩
  mt_step_stabilization := by
    intro V V' K K' hfin hfin' hle _ _ _
    change ∃ (dimK : Finset ℕ → ℕ),
      (∀ i j : Finset ℕ, nvStage (nvEvenSet i) ≤ nvStage (nvEvenSet j) → dimK j ≤ dimK i) ∧
      (∀ i₀ : Finset ℕ, (∀ j : Finset ℕ, nvStage (nvEvenSet i₀) ≤ nvStage (nvEvenSet j) → dimK j = dimK i₀) →
        ∃ y : Fin (dimK i₀) → nvFrac,
          (∀ t, y t ∈ (K'.restrictScalars nvK ⊔ nvStage (nvEvenSet i₀) : IntermediateField nvK nvFrac)) ∧
          IntermediateField.adjoin nvK
            (((K.restrictScalars nvK ⊔ nvStage (nvEvenSet i₀) : IntermediateField nvK nvFrac) : Set nvFrac) ∪ Set.range y) =
            (K'.restrictScalars nvK ⊔ nvStage (nvEvenSet i₀) : IntermediateField nvK nvFrac) ∧
          (∀ j : Finset ℕ, nvStage (nvEvenSet i₀) ≤ nvStage (nvEvenSet j) →
            AlgebraicIndependent (K.restrictScalars nvK ⊔ nvStage (nvEvenSet j) : IntermediateField nvK nvFrac) y))
    have hK : K.restrictScalars nvK = nvStage V := nv_stage_eq_of_finite K hfin
    have hK' : K'.restrictScalars nvK = nvStage V' := nv_stage_eq_of_finite K' hfin'
    rw [hK, hK'] at hle ⊢
    have hVV' : V ⊆ V' := nv_subset_of_stage_le hle
    refine ⟨fun S => (V' \ (V ∪ nvEvenSet S)).card, ?_, ?_⟩
    · intro S₁ S₂ hS
      have hsub : nvEvenSet S₁ ⊆ nvEvenSet S₂ := nv_subset_of_stage_le hS
      exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl V')
        (Finset.union_subset Finset.subset_union_left (hsub.trans Finset.subset_union_right)))
    · intro i₀ hstab
      set D : Finset ℕ := V' \ (V ∪ nvEvenSet i₀)
      have hD_odd : ∀ x ∈ D, ¬ Even x := by
        intro x hxD heven
        rcases heven with ⟨m, rfl⟩
        have hle_j : nvStage (nvEvenSet i₀) ≤ nvStage (nvEvenSet (insert m i₀)) :=
          IntermediateField.adjoin.mono nvK _ _ (Set.image_mono (Finset.coe_subset.mpr
            (Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.subset_insert m i₀)))))
        have heq_card := hstab (insert m i₀) hle_j
        have hssub : V' \ (V ∪ nvEvenSet (insert m i₀)) ⊂ D := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl V')
              (Finset.union_subset Finset.subset_union_left
                ((Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.subset_insert m i₀))).trans
                  Finset.subset_union_right))
          · intro heq
            have hmem : m + m ∈ V' \ (V ∪ nvEvenSet (insert m i₀)) := heq.symm ▸ hxD
            rw [Finset.mem_sdiff] at hmem
            apply hmem.2
            refine Finset.mem_union_right V (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, ?_, ?_⟩))
            · exact Finset.mem_insert_self m i₀
            · ring
        exact ne_of_lt (Finset.card_lt_card hssub) heq_card
      let eD : Fin D.card ≃ D := D.equivFin.symm
      refine ⟨fun t => nvT (eD t).1, ?_, ?_, ?_⟩
      · intro t
        rw [nv_stage_sup]
        exact IntermediateField.subset_adjoin _ _ ⟨(eD t).1,
          Finset.mem_union_left _ (Finset.mem_sdiff.mp (eD t).2).1, rfl⟩
      · rw [nv_stage_sup, nv_stage_sup]
        have hrange : Set.range (fun t : Fin D.card => nvT (eD t).1) = nvT '' (D : Set ℕ) := by
          ext y
          simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
          constructor
          · rintro ⟨t, rfl⟩; exact ⟨(eD t).1, (eD t).2, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨eD.symm ⟨x, hx⟩, by simp⟩
        rw [hrange, nv_adjoin_union_stage]
        congr 1
        ext x
        simp only [D, Finset.mem_union, Finset.mem_sdiff]
        tauto
      · intro j _
        rw [nv_stage_sup]
        have hdisj : Disjoint ((V ∪ nvEvenSet j : Finset ℕ) : Set ℕ) (D : Set ℕ) := by
          rw [Set.disjoint_left]
          intro x hx1 hxD
          rw [Finset.mem_coe, Finset.mem_union] at hx1
          rcases hx1 with hxV | hxE
          · exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_union_left _ hxV)
          · exact hD_odd x hxD (nv_evenSet_even hxE)
        have hind := nv_algIndep_stageSet hdisj
        exact hind.comp eD eD.injective
  mt_cm_elliptic_lower_bound := by
    dsimp only [nvPureTrans]
    intro s
    have hsup_le : (⨆ S : Finset ℕ, nvStage (nvEvenSet S)) ≤ nvStageSet {n : ℕ | Even n} := by
      refine iSup_le fun S => IntermediateField.adjoin.mono nvK _ _ (Set.image_mono ?_)
      intro x hx
      exact nv_evenSet_even hx
    let f : Fin s → ({n : ℕ | ¬ Even n} : Set ℕ) :=
      fun i => ⟨2 * i.1 + 1, by simp⟩
    have hf_inj : Function.Injective f := fun i j h =>
      Fin.ext (by have h1 : 2 * i.1 + 1 = 2 * j.1 + 1 := congrArg Subtype.val h; omega)
    have hind := (nv_algIndep_stageSet (A := {n : ℕ | Even n}) (B := {n : ℕ | ¬ Even n})
      disjoint_compl_right).comp f hf_inj
    refine ⟨fun i : Fin s => nvT (2 * i.1 + 1), ?_⟩
    change AlgebraicIndependent (⨆ S : Finset ℕ, nvStage (nvEvenSet S) : IntermediateField nvK nvFrac)
      (fun i : Fin s => nvT (2 * i.1 + 1))
    rw [algebraicIndependent_iff] at hind ⊢
    intro P hP
    let ι : (⨆ S : Finset ℕ, nvStage (nvEvenSet S) : IntermediateField nvK nvFrac) →+*
        nvStageSet {n : ℕ | Even n} :=
      IntermediateField.inclusion hsup_le
    have hmap : MvPolynomial.aeval (fun i : Fin s => nvT (2 * i.1 + 1)) (MvPolynomial.map ι P) = 0 := by
      have hcomm : ∀ Q : MvPolynomial (Fin s) (⨆ S : Finset ℕ, nvStage (nvEvenSet S) : IntermediateField nvK nvFrac),
          MvPolynomial.aeval (fun i : Fin s => nvT (2 * i.1 + 1)) (MvPolynomial.map ι Q) =
          MvPolynomial.aeval (fun i : Fin s => nvT (2 * i.1 + 1)) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp [ι]
        | add f g hf hg => simp [map_add, hf, hg]
        | mul_X f i hf => simp [map_mul, hf]
      rw [hcomm, hP]
    exact MvPolynomial.map_injective ι (IntermediateField.inclusion_injective hsup_le)
      ((hind _ hmap).trans (map_zero _).symm)

/-! ### Part 3: Concrete Witness for `CMPeriodRingInputs` -/

private def nvCantorInv (x : ℕ → Bool) : ℕ → Bool := fun i => !(x i)

private lemma nvCantorInv_invol (x : ℕ → Bool) : nvCantorInv (nvCantorInv x) = x := by
  funext i; simp [nvCantorInv]

private def nvLCCM : AddSubgroup ((ℕ → Bool) → ℤ) where
  carrier := {f | (∃ n : ℕ, ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → f x = f y) ∧
                  (∃ s : ℤ, ∀ x : ℕ → Bool, f x + f (nvCantorInv x) = s)}
  zero_mem' := ⟨⟨0, fun _ _ _ => rfl⟩, ⟨0, fun _ => by simp⟩⟩
  add_mem' := by
    rintro f g ⟨⟨n1, hn1⟩, ⟨s1, hs1⟩⟩ ⟨⟨n2, hn2⟩, ⟨s2, hs2⟩⟩
    refine ⟨⟨max n1 n2, fun x y hxy => ?_⟩, ⟨s1 + s2, fun x => ?_⟩⟩
    · simp only [Pi.add_apply]
      rw [hn1 x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _))),
          hn2 x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_right _ _)))]
    · simp only [Pi.add_apply]
      linarith [hs1 x, hs2 x]
  neg_mem' := by
    rintro f ⟨⟨n, hn⟩, ⟨s, hs⟩⟩
    refine ⟨⟨n, fun x y hxy => by simp [hn x y hxy]⟩, ⟨-s, fun x => by
      simp only [Pi.neg_apply]; linarith [hs x]⟩⟩

private noncomputable def nvDepth (u : nvLCCM) : ℕ :=
  Classical.choose u.2.1

private lemma nvDepth_spec (u : nvLCCM) :
    ∀ x y : ℕ → Bool, (∀ i < nvDepth u, x i = y i) → u.1 x = u.1 y :=
  Classical.choose_spec u.2.1

private def nvEvalFin (N : ℕ) : nvLCCM →+ (Fin N → Bool) → ℤ where
  toFun u σ := u.1 (fun i => if h : i < N then σ ⟨i, h⟩ else false)
  map_zero' := by funext σ; rfl
  map_add' u v := by funext σ; rfl

private def nvIsDepthLe (N : ℕ) (u : nvLCCM) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i < N, x i = y i) → u.1 x = u.1 y

private lemma nvIsDepthLe_of_le {N : ℕ} {u : nvLCCM} (h : nvDepth u ≤ N) : nvIsDepthLe N u :=
  fun x y hxy => nvDepth_spec u x y (fun i hi => hxy i (lt_of_lt_of_le hi h))

private lemma nvEvalFin_inj_on_depth {N : ℕ} {u v : nvLCCM}
    (hu : nvIsDepthLe N u) (hv : nvIsDepthLe N v) (heq : nvEvalFin N u = nvEvalFin N v) :
    u = v := by
  apply Subtype.ext
  funext x
  let σ : Fin N → Bool := fun i => x i.1
  have h1 : u.1 x = nvEvalFin N u σ := hu x _ (fun i hi => by simp [σ, hi])
  have h2 : v.1 x = nvEvalFin N v σ := hv x _ (fun i hi => by simp [σ, hi])
  rw [h1, h2, heq]

private noncomputable def nvLexMap (N : ℕ) :
    nvLCCM →+ Lex (Fin (Fintype.card (Fin N → Bool)) → ℤ) where
  toFun u := toLex (fun j => nvEvalFin N u ((Fintype.equivFin (Fin N → Bool)).symm j))
  map_zero' := toLex.injective (by funext j; rfl)
  map_add' u v := toLex.injective (by funext j; rfl)

private lemma nvLexMap_inj_on {N : ℕ} {u v : nvLCCM}
    (hu : nvDepth u ≤ N) (hv : nvDepth v ≤ N) (heq : nvLexMap N u = nvLexMap N v) :
    u = v := by
  apply nvEvalFin_inj_on_depth (nvIsDepthLe_of_le hu) (nvIsDepthLe_of_le hv)
  funext σ
  have h := congrArg (fun f : Lex (Fin (Fintype.card (Fin N → Bool)) → ℤ) =>
    ofLex f (Fintype.equivFin (Fin N → Bool) σ)) heq
  simpa [nvLexMap] using h

private instance : TwoUniqueSums nvLCCM where
  uniqueAdd_of_one_lt_card := by
    classical
    intro A B hcard
    have hA : A.Nonempty := Finset.card_pos.mp (by
      by_contra h0; have : A.card = 0 := by omega
      simp [this] at hcard)
    have hB : B.Nonempty := Finset.card_pos.mp (by
      by_contra h0; have : B.card = 0 := by omega
      simp [this] at hcard)
    set N := (A ∪ B).sup nvDepth
    have hAN : ∀ u ∈ A, nvDepth u ≤ N := fun u hu =>
      Finset.le_sup (f := nvDepth) (Finset.mem_union_left B hu)
    have hBN : ∀ v ∈ B, nvDepth v ≤ N := fun v hv =>
      Finset.le_sup (f := nvDepth) (Finset.mem_union_right A hv)
    let f := nvLexMap N
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hA.image f)) with ⟨aMax, haMax, hfaMax⟩
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hA.image f)) with ⟨aMin, haMin, hfaMin⟩
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hB.image f)) with ⟨bMax, hbMax, hfbMax⟩
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hB.image f)) with ⟨bMin, hbMin, hfbMin⟩
    have hmax_uniq : UniqueAdd A B aMax bMax := by
      intro a b ha hb hab
      have ha_le : f a ≤ f aMax := hfaMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f ha)
      have hb_le : f b ≤ f bMax := hfbMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hb)
      have hsum : f a + f b = f aMax + f bMax := by rw [← map_add, ← map_add, hab]
      have ha_eq : f a = f aMax := by
        rcases lt_or_eq_of_le ha_le with hlt | heq
        · exfalso
          exact ne_of_lt (add_lt_add_of_lt_of_le hlt hb_le) hsum
        · exact heq
      have hb_eq : f b = f bMax := by rw [ha_eq] at hsum; exact add_left_cancel hsum
      exact ⟨nvLexMap_inj_on (hAN a ha) (hAN aMax haMax) ha_eq,
             nvLexMap_inj_on (hBN b hb) (hBN bMax hbMax) hb_eq⟩
    have hmin_uniq : UniqueAdd A B aMin bMin := by
      intro a b ha hb hab
      have ha_ge : f aMin ≤ f a := hfaMin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f ha)
      have hb_ge : f bMin ≤ f b := hfbMin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f hb)
      have hsum : f a + f b = f aMin + f bMin := by rw [← map_add, ← map_add, hab]
      have ha_eq : f a = f aMin := by
        rcases lt_or_eq_of_le ha_ge with hlt | heq
        · exfalso
          exact ne_of_gt (add_lt_add_of_lt_of_le hlt hb_ge) hsum
        · exact heq.symm
      have hb_eq : f b = f bMin := by rw [ha_eq] at hsum; exact add_left_cancel hsum
      exact ⟨nvLexMap_inj_on (hAN a ha) (hAN aMin haMin) ha_eq,
             nvLexMap_inj_on (hBN b hb) (hBN bMin hbMin) hb_eq⟩
    refine ⟨(aMax, bMax), Finset.mem_product.mpr ⟨haMax, hbMax⟩,
            (aMin, bMin), Finset.mem_product.mpr ⟨haMin, hbMin⟩, ?_, hmax_uniq, hmin_uniq⟩
    intro heq
    have ha_eq : aMax = aMin := congrArg Prod.fst heq
    have hb_eq : bMax = bMin := congrArg Prod.snd heq
    have hA1 : A.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u1 hu1 u2 hu2 => ?_
      have h1 : f u1 = f aMin := le_antisymm
        (by rw [← ha_eq]; exact hfaMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hu1))
        (hfaMin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f hu1))
      have h2 : f u2 = f aMin := le_antisymm
        (by rw [← ha_eq]; exact hfaMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hu2))
        (hfaMin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f hu2))
      exact nvLexMap_inj_on (hAN u1 hu1) (hAN u2 hu2) (h1.trans h2.symm)
    have hB1 : B.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun v1 hv1 v2 hv2 => ?_
      have h1 : f v1 = f bMin := le_antisymm
        (by rw [← hb_eq]; exact hfbMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hv1))
        (hfbMin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f hv1))
      have h2 : f v2 = f bMin := le_antisymm
        (by rw [← hb_eq]; exact hfbMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hv2))
        (hfbMin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f hv2))
      exact nvLexMap_inj_on (hBN v1 hv1) (hBN v2 hv2) (h1.trans h2.symm)
    have hle1 : A.card * B.card ≤ 1 := Nat.mul_le_mul hA1 hB1
    omega

private abbrev nvCMAlg : Type := AddMonoidAlgebra nvK nvLCCM
private abbrev nvCMFrac : Type := FractionRing nvCMAlg

private lemma nvCM_mul_eq_single {f g : nvCMAlg} {w : nvLCCM} {c : nvK} (hc : c ≠ 0)
    (hfg : f * g = AddMonoidAlgebra.single w c) :
    ∃ (u : nvLCCM) (lam : nvK), lam ≠ 0 ∧ f = AddMonoidAlgebra.single u lam := by
  classical
  have hfg_ne : f * g ≠ 0 := by
    rw [hfg]
    intro h0
    have := congrArg (fun z : nvCMAlg => z.coeff w) h0
    simp [AddMonoidAlgebra.coeff_single, hc] at this
  have hf_ne : f ≠ 0 := left_ne_zero_of_mul hfg_ne
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul hfg_ne
  have hf_supp : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hf_ne (AddMonoidAlgebra.coeff_injective (h0.trans (AddMonoidAlgebra.coeff_zero).symm))
  have hg_supp : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hg_ne (AddMonoidAlgebra.coeff_injective (h0.trans (AddMonoidAlgebra.coeff_zero).symm))
  have hcard1 : f.coeff.support.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hprod_gt : 1 < f.coeff.support.card * g.coeff.support.card := by
      have hg_pos : 1 ≤ g.coeff.support.card := Finset.card_pos.mpr hg_supp
      nlinarith
    rcases TwoUniqueSums.uniqueAdd_of_one_lt_card hprod_gt with
      ⟨p1, hp1, p2, hp2, hp_ne, huniq1, huniq2⟩
    have hp1' := Finset.mem_product.mp hp1
    have hp2' := Finset.mem_product.mp hp2
    have hc1 : (f * g).coeff (p1.1 + p1.2) ≠ 0 := by
      rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniq1]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hp1'.1) (Finsupp.mem_support_iff.mp hp1'.2)
    have hc2 : (f * g).coeff (p2.1 + p2.2) ≠ 0 := by
      rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniq2]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hp2'.1) (Finsupp.mem_support_iff.mp hp2'.2)
    rw [hfg] at hc1 hc2
    have heq1 : p1.1 + p1.2 = w := by
      by_contra h
      exact hc1 (by simp [AddMonoidAlgebra.coeff_single, h])
    have heq2 : p2.1 + p2.2 = w := by
      by_contra h
      exact hc2 (by simp [AddMonoidAlgebra.coeff_single, h])
    have hp_eq := huniq1 hp2'.1 hp2'.2 (heq2.trans heq1.symm)
    exact hp_ne (Prod.ext hp_eq.1.symm hp_eq.2.symm)
  rcases Finset.card_eq_one.mp (le_antisymm hcard1 (Finset.card_pos.mpr hf_supp)) with ⟨u, hu⟩
  refine ⟨u, f.coeff u, Finsupp.mem_support_iff.mp (hu.symm ▸ Finset.mem_singleton_self u), ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  ext v
  by_cases hvu : v = u
  · subst hvu; simp [AddMonoidAlgebra.coeff_single]
  · have hv : v ∉ f.coeff.support := by rw [hu]; simp [hvu]
    simp [Finsupp.notMem_support_iff.mp hv, AddMonoidAlgebra.coeff_single, Ne.symm hvu]

private def nvPiU : nvLCCM :=
  ⟨fun _ => 1, ⟨0, fun _ _ _ => rfl⟩, ⟨2, fun _ => rfl⟩⟩

open Classical in
private noncomputable def nvPR : Subalgebra nvK nvCMAlg where
  carrier := {f : nvCMAlg | ∀ u ∈ f.coeff.support, ∀ x : ℕ → Bool, 0 ≤ u.1 x}
  mul_mem' := by
    intro f g hf hg w hw x
    rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset f g hw) with
      ⟨u, hu, v, hv, rfl⟩
    exact add_nonneg (hf u hu x) (hg v hv x)
  one_mem' := by
    intro u hu x
    have h1 : (1 : nvCMAlg) = AddMonoidAlgebra.single 0 1 := rfl
    rw [h1, AddMonoidAlgebra.coeff_single] at hu
    have hu0 : u = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [hu0]; rfl
  add_mem' := by
    intro f g hf hg u hu x
    rw [AddMonoidAlgebra.coeff_add] at hu
    rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
    · exact hf u h x
    · exact hg u h x
  zero_mem' := fun u hu => by simp at hu
  algebraMap_mem' := fun c u hu x => by
    have : algebraMap nvK nvCMAlg c = AddMonoidAlgebra.single 0 c := rfl
    rw [this, AddMonoidAlgebra.coeff_single] at hu
    have hu0 : u = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [hu0]; rfl

private noncomputable def nvCMPloc : Subalgebra nvK nvCMFrac :=
  (IsScalarTower.toAlgHom nvK nvCMAlg nvCMFrac).range

private noncomputable def nvCMP : Subalgebra nvK nvCMFrac :=
  nvPR.map (IsScalarTower.toAlgHom nvK nvCMAlg nvCMFrac)

private noncomputable def nvCMPi : nvCMP :=
  ⟨algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single nvPiU 1),
    ⟨AddMonoidAlgebra.single nvPiU 1, fun u hu x => by
      rw [AddMonoidAlgebra.coeff_single] at hu
      have hu' : u = nvPiU := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      rw [hu']; norm_num [nvPiU], rfl⟩⟩

private lemma nvCMP_pi_pow (r : ℕ) :
    ((nvCMPi ^ r : nvCMP) : nvCMFrac) =
    algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (r • nvPiU) 1) := by
  induction r with
  | zero =>
    simp only [pow_zero, Subalgebra.coe_one, zero_smul]
    have h1 : AddMonoidAlgebra.single (0 : nvLCCM) (1 : nvK) = 1 := rfl
    rw [h1, map_one]
  | succ k ih =>
    rw [pow_succ, Subalgebra.coe_mul, ih, nvCMPi, ← map_mul, AddMonoidAlgebra.single_mul_single,
      mul_one, succ_nsmul]

private lemma nvCMP_dvd_pi_pow_single {r : ℕ} {a : nvCMP} (ha : a ∣ nvCMPi ^ r) :
    ∃ (u : nvLCCM) (lam : nvK), lam ≠ 0 ∧ (∀ x, 0 ≤ u.1 x) ∧
      (a : nvCMFrac) = algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single u lam) := by
  rcases ha with ⟨b, hab⟩
  rcases a.2 with ⟨fa, hfa_mem, hfa_eq⟩
  rcases b.2 with ⟨fb, hfb_mem, hfb_eq⟩
  have hfa_eq' : algebraMap nvCMAlg nvCMFrac fa = a.1 := hfa_eq
  have hfb_eq' : algebraMap nvCMAlg nvCMFrac fb = b.1 := hfb_eq
  have hmul : fa * fb = AddMonoidAlgebra.single (r • nvPiU) 1 := by
    apply IsFractionRing.injective nvCMAlg nvCMFrac
    rw [map_mul, hfa_eq', hfb_eq', ← Subalgebra.coe_mul, ← hab, nvCMP_pi_pow]
  rcases nvCM_mul_eq_single one_ne_zero hmul with ⟨u, lam, hlam, hfa_single⟩
  refine ⟨u, lam, hlam, ?_, ?_⟩
  · intro x
    apply hfa_mem u
    rw [hfa_single, AddMonoidAlgebra.coeff_single]
    exact Finsupp.mem_support_iff.mpr (by simp [hlam])
  · rw [← hfa_eq', hfa_single]

open Classical in
private noncomputable def nvCMWeight (a : nvCMP) : ℕ :=
  if h : ∃ (u : nvLCCM) (lam : nvK), lam ≠ 0 ∧
      (a : nvCMFrac) = algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single u lam) then
    ((Classical.choose h).1 (fun _ => false) + (Classical.choose h).1 (fun _ => true)).toNat
  else 0

private lemma nvCMWeight_single {a : nvCMP} {u : nvLCCM} {lam : nvK}
    (hlam : lam ≠ 0) (ha : (a : nvCMFrac) = algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single u lam)) :
    nvCMWeight a = (u.1 (fun _ => false) + u.1 (fun _ => true)).toNat := by
  have hex : ∃ (u : nvLCCM) (lam : nvK), lam ≠ 0 ∧
      (a : nvCMFrac) = algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single u lam) :=
    ⟨u, lam, hlam, ha⟩
  simp only [nvCMWeight, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨lam', _, ha'⟩
  have hsing : AddMonoidAlgebra.single (Classical.choose hex) lam' = AddMonoidAlgebra.single u lam :=
    IsFractionRing.injective nvCMAlg nvCMFrac (ha'.symm.trans ha)
  have hu_eq : Classical.choose hex = u := by
    by_contra hne
    have h1 := congrArg (fun z : nvCMAlg => z.coeff u) hsing
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same] at h1
    exact hlam h1.symm
  rw [hu_eq]

private lemma nvLCCM_conj_sum_eq (u : nvLCCM) (x : ℕ → Bool) :
    u.1 x + u.1 (nvCantorInv x) = u.1 (fun _ => false) + u.1 (fun _ => true) := by
  rcases u.2.2 with ⟨s, hs⟩
  have h1 := hs x
  have h2 := hs (fun _ => false)
  have hinv : nvCantorInv (fun _ => false) = fun _ => true := by funext i; rfl
  rw [hinv] at h2
  linarith

private abbrev nvGalGrp (n : ℕ) : Type := Multiplicative (Fin (n + 1) → ZMod 2)

private def nvInvGrp (n : ℕ) : InvolutionGroup (nvGalGrp n) where
  c := Multiplicative.ofAdd (fun _ => (1 : ZMod 2))
  c_sq :=
    congrArg Multiplicative.ofAdd (funext fun _ => (by decide : (1 : ZMod 2) + 1 = 0))
  c_ne_one := by
    intro h
    have h0 := congrArg (fun g : nvGalGrp n => Multiplicative.toAdd g ⟨0, Nat.succ_pos n⟩) h
    have h1 : (1 : ZMod 2) = 0 := h0
    revert h1; decide
  c_central g := mul_comm _ _

private def nvProj (n : ℕ) (x : ℕ → Bool) : nvGalGrp n :=
  Multiplicative.ofAdd (fun i : Fin (n + 1) => if x i.1 then (1 : ZMod 2) else 0)

private lemma nvProj_cantorInv (n : ℕ) (x : ℕ → Bool) :
    nvProj n (nvCantorInv x) = (nvInvGrp n).c * nvProj n x := by
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  congr 1; funext i
  change (if !(x i.1) then (1 : ZMod 2) else 0) = (1 : ZMod 2) + (if x i.1 then (1 : ZMod 2) else 0)
  cases x i.1 <;> decide

private lemma nvGalGrp_inv_self {n : ℕ} (g : nvGalGrp n) : g⁻¹ = g := by
  have h2 : g * g = 1 := by
    change Multiplicative.ofAdd (Multiplicative.toAdd g + Multiplicative.toAdd g) =
      Multiplicative.ofAdd 0
    congr 1; funext i
    have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hadd (Multiplicative.toAdd g i)
  exact inv_eq_of_mul_eq_one_right h2

private noncomputable def nvCMPeriodU (n : ℕ) (Ψ : Set (nvGalGrp n))
    (hΨ : IsCMType (nvInvGrp n) Ψ) : nvLCCM where
  val := fun x => @ite ℤ (nvProj n x ∈ Ψ) (Classical.propDecidable _) 1 0
  property := by
    refine ⟨⟨n + 1, fun x y hxy => ?_⟩, ⟨1, fun x => ?_⟩⟩
    · dsimp only
      have hproj : nvProj n x = nvProj n y := by
        unfold nvProj; congr 1; funext i; rw [hxy i.1 i.2]
      rw [hproj]
    · dsimp only
      rw [nvProj_cantorInv]
      by_cases hx : nvProj n x ∈ Ψ
      · have hcx : (nvInvGrp n).c * nvProj n x ∉ Ψ := (hΨ (nvProj n x)).mp hx
        simp [hx, hcx]
      · have hcx : (nvInvGrp n).c * nvProj n x ∈ Ψ := by
          by_contra hnot
          exact hx ((hΨ (nvProj n x)).mpr hnot)
        simp [hx, hcx]

private noncomputable def nvCMPeriod (n : ℕ) (Ψ : Set (nvGalGrp n))
    (hΨ : IsCMType (nvInvGrp n) Ψ) : nvCMP :=
  ⟨algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (nvCMPeriodU n Ψ hΨ) 1),
    ⟨AddMonoidAlgebra.single (nvCMPeriodU n Ψ hΨ) 1, fun u hu x => by
      classical
      rw [AddMonoidAlgebra.coeff_single] at hu
      have hu' : u = nvCMPeriodU n Ψ hΨ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      rw [hu']
      change 0 ≤ @ite ℤ (nvProj n x ∈ Ψ) (Classical.propDecidable _) 1 0
      split_ifs <;> norm_num, rfl⟩⟩

open Classical in
private lemma nvCM_poly_embed (S : Finset nvCMP) :
    ∃ (N : ℕ) (A : Subalgebra nvK nvCMP) (φ : A →ₐ[nvK] MvPolynomial (Fin N) nvK),
      (∀ x ∈ S, x ∈ A) ∧ Function.Injective φ := by
  let preF : nvCMP → nvCMAlg := fun x => Classical.choose x.2
  have hpreF_mem : ∀ x : nvCMP, preF x ∈ nvPR := fun x => (Classical.choose_spec x.2).1
  have hpreF_eq : ∀ x : nvCMP, algebraMap nvCMAlg nvCMFrac (preF x) = x.1 := fun x =>
    (Classical.choose_spec x.2).2
  let N : ℕ := S.sup (fun x => (preF x).coeff.support.sup nvDepth)
  let M : ℕ := Fintype.card (Fin N → Bool)
  let eN : (Fin N → Bool) ≃ Fin M := Fintype.equivFin (Fin N → Bool)
  let A_alg : Subalgebra nvK nvCMAlg :=
    { carrier := {f : nvCMAlg | f ∈ nvPR ∧ ∀ u ∈ f.coeff.support, nvIsDepthLe N u}
      mul_mem' := fun ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ => ⟨nvPR.mul_mem hf1 hg1, fun w hw x y hxy => by
        rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hw) with
          ⟨u, hu, v, hv, rfl⟩
        change u.1 x + v.1 x = u.1 y + v.1 y
        rw [hf2 u hu x y hxy, hg2 v hv x y hxy]⟩
      one_mem' := ⟨nvPR.one_mem, fun u hu x y _ => by
        have h1 : (1 : nvCMAlg) = AddMonoidAlgebra.single 0 1 := rfl
        rw [h1, AddMonoidAlgebra.coeff_single] at hu
        have hu0 : u = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
        rw [hu0]; rfl⟩
      add_mem' := fun ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ => ⟨nvPR.add_mem hf1 hg1, fun u hu => by
        rw [AddMonoidAlgebra.coeff_add] at hu
        rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
        · exact hf2 u h
        · exact hg2 u h⟩
      zero_mem' := ⟨nvPR.zero_mem, fun u hu => by simp at hu⟩
      algebraMap_mem' := fun c => ⟨nvPR.algebraMap_mem c, fun u hu x y _ => by
        have : algebraMap nvK nvCMAlg c = AddMonoidAlgebra.single 0 c := rfl
        rw [this, AddMonoidAlgebra.coeff_single] at hu
        have hu0 : u = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
        rw [hu0]; rfl⟩ }
  let A : Subalgebra nvK nvCMP :=
    { carrier := {x : nvCMP | ∃ f : nvCMAlg, f ∈ A_alg ∧ algebraMap nvCMAlg nvCMFrac f = x.1}
      mul_mem' := by
        rintro _ _ ⟨f, hf, hfeq⟩ ⟨g, hg, hgeq⟩
        exact ⟨f * g, A_alg.mul_mem hf hg, by rw [map_mul, hfeq, hgeq]; rfl⟩
      one_mem' := ⟨1, A_alg.one_mem, map_one _⟩
      add_mem' := by
        rintro _ _ ⟨f, hf, hfeq⟩ ⟨g, hg, hgeq⟩
        exact ⟨f + g, A_alg.add_mem hf hg, by rw [map_add, hfeq, hgeq]; rfl⟩
      zero_mem' := ⟨0, A_alg.zero_mem, map_zero _⟩
      algebraMap_mem' := fun c => ⟨algebraMap nvK nvCMAlg c, A_alg.algebraMap_mem c, rfl⟩ }
  let expOf (u : nvLCCM) : Fin M →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin M => (nvEvalFin N u (eN.symm i)).toNat)
  let monOf (u : nvLCCM) : MvPolynomial (Fin M) nvK := MvPolynomial.monomial (expOf u) 1
  let φFun (f : nvCMAlg) : MvPolynomial (Fin M) nvK :=
    ∑ u ∈ f.coeff.support, MvPolynomial.C (f.coeff u) * monOf u
  have hφFun_eq : ∀ (f : nvCMAlg) (s : Finset nvLCCM), f.coeff.support ⊆ s →
      φFun f = ∑ u ∈ s, MvPolynomial.C (f.coeff u) * monOf u := by
    intro f s hs
    refine Finset.sum_subset hs fun u _ hu => ?_
    rw [Finsupp.notMem_support_iff.mp hu, map_zero, zero_mul]
  have hφFun_add : ∀ f g : nvCMAlg, φFun (f + g) = φFun f + φFun g := by
    intro f g
    have hsub : (f + g).coeff.support ⊆ f.coeff.support ∪ g.coeff.support := by
      rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
    rw [hφFun_eq (f + g) (f.coeff.support ∪ g.coeff.support) hsub,
        hφFun_eq f (f.coeff.support ∪ g.coeff.support) Finset.subset_union_left,
        hφFun_eq g (f.coeff.support ∪ g.coeff.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]
  have hφFun_neg : ∀ f : nvCMAlg, φFun (-f) = -φFun f := by
    intro f
    have h0 : φFun (f + -f) = 0 := by rw [add_neg_cancel]; simp [φFun]
    rw [hφFun_add] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hφFun_sub : ∀ f g : nvCMAlg, φFun (f - g) = φFun f - φFun g := by
    intro f g; rw [sub_eq_add_neg, hφFun_add, hφFun_neg, ← sub_eq_add_neg]
  have hmon_mul : ∀ u v : nvLCCM, (∀ x, 0 ≤ u.1 x) → (∀ x, 0 ≤ v.1 x) →
      monOf (u + v) = monOf u * monOf v := by
    intro u v hu hv
    dsimp only [monOf]
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
    have hexp : expOf (u + v) = expOf u + expOf v := by
      ext i
      change (nvEvalFin N (u + v) (eN.symm i)).toNat =
        (nvEvalFin N u (eN.symm i)).toNat + (nvEvalFin N v (eN.symm i)).toNat
      rw [map_add, Pi.add_apply]
      have h1 : 0 ≤ nvEvalFin N u (eN.symm i) := hu _
      have h2 : 0 ≤ nvEvalFin N v (eN.symm i) := hv _
      omega
    rw [hexp]
  have hφFun_single : ∀ u : nvLCCM, ∀ c : nvK,
      φFun (AddMonoidAlgebra.single u c) = MvPolynomial.C c * monOf u := by
    intro u c
    by_cases hc : c = 0
    · subst hc; simp [φFun]
    · simp [φFun, AddMonoidAlgebra.coeff_single, Finsupp.support_single, hc]
  have hsum_single : ∀ f : nvCMAlg,
      f = ∑ u ∈ f.coeff.support, AddMonoidAlgebra.single u (f.coeff u) := by
    intro f
    apply AddMonoidAlgebra.coeff_injective
    ext u
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hu : u ∈ f.coeff.support
    · rw [Finset.sum_eq_single u]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro v _ hvu; simp [AddMonoidAlgebra.coeff_single, Ne.symm hvu]
      · intro hnot; exact False.elim (hnot hu)
    · rw [Finsupp.notMem_support_iff.mp hu]
      symm
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvu : v ≠ u := fun h => hu (h ▸ hv)
      simp [AddMonoidAlgebra.coeff_single, Ne.symm hvu]
  have hφFun_mul : ∀ f g : nvCMAlg, f ∈ nvPR → g ∈ nvPR →
      φFun (f * g) = φFun f * φFun g := by
    intro f g hf hg
    have hfg : f * g = ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
        AddMonoidAlgebra.single (u + v) (f.coeff u * g.coeff v) := by
      conv_lhs => rw [hsum_single f, hsum_single g]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [AddMonoidAlgebra.single_mul_single]
    have hφ_sum : ∀ {α : Type} (s : Finset α) (F : α → nvCMAlg),
        φFun (∑ a ∈ s, F a) = ∑ a ∈ s, φFun (F a) := by
      intro α s F
      induction s using Finset.induction_on with
      | empty => simp [φFun]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hφFun_add, ih]
    rw [hfg, hφ_sum]
    calc ∑ u ∈ f.coeff.support,
          φFun (∑ v ∈ g.coeff.support, AddMonoidAlgebra.single (u + v) (f.coeff u * g.coeff v))
        = ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
            MvPolynomial.C (f.coeff u * g.coeff v) * monOf (u + v) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hφ_sum]
          refine Finset.sum_congr rfl fun v _ => hφFun_single _ _
      _ = ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
            (MvPolynomial.C (f.coeff u) * monOf u) * (MvPolynomial.C (g.coeff v) * monOf v) := by
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
          rw [map_mul, hmon_mul u v (hf u hu) (hg v hv)]
          ring
      _ = φFun f * φFun g := by
          simp only [φFun, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
  let preA : A → nvCMAlg := fun x => Classical.choose x.2
  have hpreA_mem : ∀ x : A, preA x ∈ A_alg := fun x => (Classical.choose_spec x.2).1
  have hpreA_eq : ∀ x : A, algebraMap nvCMAlg nvCMFrac (preA x) = x.1.1 :=
    fun x => (Classical.choose_spec x.2).2
  let φ : A →ₐ[nvK] MvPolynomial (Fin M) nvK :=
    { toFun := fun x => φFun (preA x)
      map_one' := by
        have h1 : preA 1 = 1 := IsFractionRing.injective nvCMAlg nvCMFrac
          ((hpreA_eq 1).trans (map_one _).symm)
        rw [h1]
        change φFun (AddMonoidAlgebra.single 0 1) = 1
        rw [hφFun_single, map_one, one_mul]
        have h0 : expOf 0 = 0 := by ext i; simp [expOf]
        simp [monOf, h0, MvPolynomial.monomial_zero']
      map_mul' := fun x y => by
        have hmul : preA (x * y) = preA x * preA y := IsFractionRing.injective nvCMAlg nvCMFrac
          (by rw [hpreA_eq, map_mul, hpreA_eq, hpreA_eq]; rfl)
        rw [hmul, hφFun_mul _ _ (hpreA_mem x).1 (hpreA_mem y).1]
      map_zero' := by
        have h0 : preA 0 = 0 := IsFractionRing.injective nvCMAlg nvCMFrac
          ((hpreA_eq 0).trans (map_zero _).symm)
        rw [h0]; simp [φFun]
      map_add' := fun x y => by
        have hadd : preA (x + y) = preA x + preA y := IsFractionRing.injective nvCMAlg nvCMFrac
          (by rw [hpreA_eq, map_add, hpreA_eq, hpreA_eq]; rfl)
        rw [hadd, hφFun_add]
      commutes' := fun c => by
        have hc : preA (algebraMap nvK A c) = AddMonoidAlgebra.single 0 c :=
          IsFractionRing.injective nvCMAlg nvCMFrac ((hpreA_eq _).trans rfl)
        rw [hc, hφFun_single]
        have h0 : expOf 0 = 0 := by ext i; simp [expOf]
        simp [monOf, h0] }
  refine ⟨M, A, φ, ?_, ?_⟩
  · intro x hx
    refine ⟨preF x, ⟨hpreF_mem x, fun u hu => nvIsDepthLe_of_le ?_⟩, hpreF_eq x⟩
    exact le_trans (Finset.le_sup (f := nvDepth) hu)
      (Finset.le_sup (f := fun y => (preF y).coeff.support.sup nvDepth) hx)
  · intro x y hxy
    set f := preA x - preA y
    have hdiff : φFun f = 0 := by
      rw [hφFun_sub]
      exact sub_eq_zero.mpr hxy
    have hf_mem : ∀ u ∈ f.coeff.support, (∀ z, 0 ≤ u.1 z) ∧ nvIsDepthLe N u := by
      intro u hu
      have hu' : u ∈ (preA x).coeff.support ∪ (preA y).coeff.support := by
        have h1 : f = preA x + -(preA y) := sub_eq_add_neg _ _
        rw [h1, AddMonoidAlgebra.coeff_add] at hu
        rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
        · exact Finset.mem_union_left _ h
        · rw [AddMonoidAlgebra.coeff_neg] at h
          exact Finset.mem_union_right _ (by simpa using h)
      rcases Finset.mem_union.mp hu' with hx | hy
      · exact ⟨(hpreA_mem x).1 u hx, (hpreA_mem x).2 u hx⟩
      · exact ⟨(hpreA_mem y).1 u hy, (hpreA_mem y).2 u hy⟩
    have hf0 : f = 0 := by
      apply AddMonoidAlgebra.coeff_injective
      ext u
      by_cases hu : u ∈ f.coeff.support
      · exfalso
        have hcoeff := congrArg (fun P : MvPolynomial (Fin M) nvK => P.coeff (expOf u)) hdiff
        simp only [φFun, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, monOf, MvPolynomial.coeff_monomial] at hcoeff
        have hsum_eq : (∑ v ∈ f.coeff.support, f.coeff v * if expOf v = expOf u then 1 else 0) =
            f.coeff u := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro v hv hvu
            have hexp_ne : expOf v ≠ expOf u := by
              intro heq
              apply hvu
              apply nvEvalFin_inj_on_depth (hf_mem v hv).2 (hf_mem u hu).2
              funext σ
              have h1 := congrArg (fun d : Fin M →₀ ℕ => d (eN σ)) heq
              change (nvEvalFin N v (eN.symm (eN σ))).toNat =
                (nvEvalFin N u (eN.symm (eN σ))).toNat at h1
              rw [Equiv.symm_apply_apply] at h1
              have hnnv : 0 ≤ nvEvalFin N v σ := (hf_mem v hv).1 _
              have hnnu : 0 ≤ nvEvalFin N u σ := (hf_mem u hu).1 _
              omega
            simp [hexp_ne]
          · intro hnot; exact False.elim (hnot hu)
        rw [hsum_eq] at hcoeff
        exact Finsupp.mem_support_iff.mp hu hcoeff
      · exact Finsupp.notMem_support_iff.mp hu
    apply Subtype.ext; apply Subtype.ext
    rw [← hpreA_eq x, ← hpreA_eq y, sub_eq_zero.mp hf0]

open Classical in
private lemma nvCM_laurent_embed (a : nvCMPloc) (ha_trans : ∀ c : nvK, algebraMap nvK nvCMFrac c ≠ a.1) :
    LaurentEmbeddable nvCMPloc a := by
  intro S haS
  let preF : nvCMPloc → nvCMAlg := fun x => Classical.choose x.2
  have hpreF_eq : ∀ x : nvCMPloc, algebraMap nvCMAlg nvCMFrac (preF x) = x.1 := fun x =>
    Classical.choose_spec x.2
  let N : ℕ := S.sup (fun x => (preF x).coeff.support.sup nvDepth)
  have hex_u0 : ∃ u0 ∈ (preF a).coeff.support, u0 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hfa : preF a = AddMonoidAlgebra.single 0 ((preF a).coeff 0) := by
      apply AddMonoidAlgebra.coeff_injective
      ext u
      by_cases hu0 : u = 0
      · subst hu0; simp [AddMonoidAlgebra.coeff_single]
      · have hu : u ∉ (preF a).coeff.support := fun h => hu0 (hnone u h)
        simp [Finsupp.notMem_support_iff.mp hu, AddMonoidAlgebra.coeff_single, Ne.symm hu0]
    apply ha_trans ((preF a).coeff 0)
    change algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single 0 ((preF a).coeff 0)) = a.1
    rw [← hfa, hpreF_eq a]
  rcases hex_u0 with ⟨u0, hu0_supp, hu0_ne⟩
  have hu0_depth : nvIsDepthLe N u0 := nvIsDepthLe_of_le (le_trans
    (Finset.le_sup (f := nvDepth) hu0_supp)
    (Finset.le_sup (f := fun x => (preF x).coeff.support.sup nvDepth) haS))
  have hex_σ0 : ∃ σ0 : Fin N → Bool, nvEvalFin N u0 σ0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu0_ne
    apply nvEvalFin_inj_on_depth hu0_depth (fun _ _ _ => rfl)
    funext σ; exact hall σ
  rcases hex_σ0 with ⟨σ0, hσ0_ne⟩
  let T := {σ : Fin N → Bool // σ ≠ σ0}
  let BAlg := AddMonoidAlgebra nvK (T → ℤ)
  have : UniqueSums (T → ℤ) := by
    let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
    let fT : (T → ℤ) →+ Lex (Fin (Fintype.card T) → ℤ) :=
      { toFun := fun v => toLex (fun j => v (eT.symm j))
        map_zero' := toLex.injective (by funext j; rfl)
        map_add' := fun _ _ => toLex.injective (by funext j; rfl) }
    have hfT_inj : Function.Injective fT := by
      intro v1 v2 h
      funext τ
      have := congrArg (fun z : Lex (Fin (Fintype.card T) → ℤ) => ofLex z (eT τ)) h
      simpa [fT] using this
    refine ⟨fun {A B} hA hB => ?_⟩
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hA.image fT)) with ⟨aMax, haMax, hfaMax⟩
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hB.image fT)) with ⟨bMax, hbMax, hfbMax⟩
    refine ⟨aMax, haMax, bMax, hbMax, fun a b ha hb hab => ?_⟩
    have ha_le : fT a ≤ fT aMax := hfaMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem fT ha)
    have hb_le : fT b ≤ fT bMax := hfbMax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem fT hb)
    have hsum : fT a + fT b = fT aMax + fT bMax := by rw [← map_add, ← map_add, hab]
    have ha_eq : fT a = fT aMax := by
      rcases lt_or_eq_of_le ha_le with hlt | heq
      · exfalso; exact ne_of_lt (add_lt_add_of_lt_of_le hlt hb_le) hsum
      · exact heq
    have hb_eq : fT b = fT bMax := by rw [ha_eq] at hsum; exact add_left_cancel hsum
    exact ⟨hfT_inj ha_eq, hfT_inj hb_eq⟩
  let L0 := FractionRing BAlg
  let K := AlgebraicClosure L0
  have hL0_charZero : CharZero L0 := by
    have hinj : Function.Injective (algebraMap nvK L0) :=
      (IsFractionRing.injective BAlg L0).comp (fun c1 c2 h => by
        have := congrArg (fun z : BAlg => z.coeff 0) h
        simpa [AddMonoidAlgebra.coeff_single] using this)
    exact charZero_of_injective_algebraMap hinj
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L0 K).injective
  let A_alg : Subring nvCMAlg :=
    { carrier := {f : nvCMAlg | ∀ u ∈ f.coeff.support, nvIsDepthLe N u}
      mul_mem' := fun hf hg w hw x y hxy => by
        rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hw) with
          ⟨u, hu, v, hv, rfl⟩
        change u.1 x + v.1 x = u.1 y + v.1 y
        rw [hf u hu x y hxy, hg v hv x y hxy]
      one_mem' := fun u hu x y _ => by
        have h1 : (1 : nvCMAlg) = AddMonoidAlgebra.single 0 1 := rfl
        rw [h1, AddMonoidAlgebra.coeff_single] at hu
        have hu0 : u = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
        rw [hu0]; rfl
      add_mem' := fun hf hg u hu => by
        rw [AddMonoidAlgebra.coeff_add] at hu
        rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
        · exact hf u h
        · exact hg u h
      zero_mem' := fun u hu => by simp at hu
      neg_mem' := fun hf u hu => hf u (by simpa [AddMonoidAlgebra.coeff_neg] using hu) }
  let A : Subring nvCMPloc :=
    { carrier := {x : nvCMPloc | ∃ f : nvCMAlg, f ∈ A_alg ∧ algebraMap nvCMAlg nvCMFrac f = x.1}
      mul_mem' := by
        rintro _ _ ⟨f, hf, hfeq⟩ ⟨g, hg, hgeq⟩
        exact ⟨f * g, A_alg.mul_mem hf hg, by rw [map_mul, hfeq, hgeq]; rfl⟩
      one_mem' := ⟨1, A_alg.one_mem, map_one _⟩
      add_mem' := by
        rintro _ _ ⟨f, hf, hfeq⟩ ⟨g, hg, hgeq⟩
        exact ⟨f + g, A_alg.add_mem hf hg, by rw [map_add, hfeq, hgeq]; rfl⟩
      zero_mem' := ⟨0, A_alg.zero_mem, map_zero _⟩
      neg_mem' := by
        rintro _ ⟨f, hf, hfeq⟩
        exact ⟨-f, A_alg.neg_mem hf, by rw [map_neg, hfeq]; rfl⟩ }
  have haA : a ∈ A := ⟨preF a, fun u hu => nvIsDepthLe_of_le (le_trans
    (Finset.le_sup (f := nvDepth) hu)
    (Finset.le_sup (f := fun x => (preF x).coeff.support.sup nvDepth) haS)), hpreF_eq a⟩
  let evalT : nvLCCM →+ (T → ℤ) :=
    { toFun := fun u τ => nvEvalFin N u τ.1
      map_zero' := by funext τ; rfl
      map_add' := fun u v => by funext τ; rfl }
  let ιK : BAlg →+* K := (algebraMap L0 K).comp (algebraMap BAlg L0)
  have hιK_inj : Function.Injective ιK :=
    (algebraMap L0 K).injective.comp (IsFractionRing.injective BAlg L0)
  let gHom : Multiplicative nvLCCM →* LaurentPolynomial K :=
    { toFun := fun u =>
        LaurentPolynomial.C (ιK (AddMonoidAlgebra.single (evalT (Multiplicative.toAdd u)) 1)) *
        LaurentPolynomial.T (nvEvalFin N (Multiplicative.toAdd u) σ0)
      map_one' := by
        change LaurentPolynomial.C (ιK (AddMonoidAlgebra.single 0 1)) * LaurentPolynomial.T 0 = 1
        have h1 : AddMonoidAlgebra.single (0 : T → ℤ) (1 : nvK) = 1 := rfl
        rw [h1, map_one, map_one, LaurentPolynomial.T_zero, mul_one]
      map_mul' := fun u v => by
        have hadd : Multiplicative.toAdd (u * v) =
            Multiplicative.toAdd u + Multiplicative.toAdd v := toAdd_mul u v
        rw [hadd, map_add, map_add, Pi.add_apply, LaurentPolynomial.T_add]
        have hsing : AddMonoidAlgebra.single (evalT (Multiplicative.toAdd u) + evalT (Multiplicative.toAdd v)) (1 : nvK) =
            AddMonoidAlgebra.single (evalT (Multiplicative.toAdd u)) 1 *
            AddMonoidAlgebra.single (evalT (Multiplicative.toAdd v)) 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        rw [hsing, map_mul, map_mul]
        ring }
  let ψ0 : nvCMAlg →+* LaurentPolynomial K :=
    AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp (algebraMap nvK K)) gHom
      (fun _ _ => mul_comm _ _)
  have hsum_single : ∀ f : nvCMAlg,
      f = ∑ u ∈ f.coeff.support, AddMonoidAlgebra.single u (f.coeff u) := by
    intro f
    apply AddMonoidAlgebra.coeff_injective
    ext u
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hu : u ∈ f.coeff.support
    · rw [Finset.sum_eq_single u]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro v _ hvu; simp [AddMonoidAlgebra.coeff_single, Ne.symm hvu]
      · intro hnot; exact False.elim (hnot hu)
    · rw [Finsupp.notMem_support_iff.mp hu]
      symm
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvu : v ≠ u := fun h => hu (h ▸ hv)
      simp [AddMonoidAlgebra.coeff_single, Ne.symm hvu]
  have hψ0_coeff : ∀ (f : nvCMAlg) (m : ℤ),
      (ψ0 f).coeff m = ιK (∑ u ∈ f.coeff.support.filter (fun u => nvEvalFin N u σ0 = m),
        AddMonoidAlgebra.single (evalT u) (f.coeff u)) := by
    intro f m
    conv_lhs => rw [hsum_single f, map_sum]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsingle : ψ0 (AddMonoidAlgebra.single u (f.coeff u)) =
        LaurentPolynomial.C (algebraMap nvK K (f.coeff u)) * gHom (Multiplicative.ofAdd u) :=
      AddMonoidAlgebra.liftNCRingHom_single _ _ _ u (f.coeff u)
    rw [hsingle]
    simp only [gHom, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, ← mul_assoc, ← map_mul]
    have hmulC : algebraMap nvK K (f.coeff u) *
        ιK (AddMonoidAlgebra.single (evalT u) 1) =
        ιK (AddMonoidAlgebra.single (evalT u) (f.coeff u)) := by
      have h1 : algebraMap nvK K (f.coeff u) = ιK (AddMonoidAlgebra.single 0 (f.coeff u)) := rfl
      rw [h1, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hmulC]
    have hCT : LaurentPolynomial.C (ιK (AddMonoidAlgebra.single (evalT u) (f.coeff u))) *
        LaurentPolynomial.T (nvEvalFin N u σ0) =
        AddMonoidAlgebra.single (nvEvalFin N u σ0)
          (ιK (AddMonoidAlgebra.single (evalT u) (f.coeff u))) := by
      change AddMonoidAlgebra.single (0 : ℤ) (ιK (AddMonoidAlgebra.single (evalT u) (f.coeff u))) *
        AddMonoidAlgebra.single (nvEvalFin N u σ0) (1 : K) = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hCT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  let preA : A → nvCMAlg := fun x => Classical.choose x.2
  have hpreA_mem : ∀ x : A, preA x ∈ A_alg := fun x => (Classical.choose_spec x.2).1
  have hpreA_eq : ∀ x : A, algebraMap nvCMAlg nvCMFrac (preA x) = x.1.1 :=
    fun x => (Classical.choose_spec x.2).2
  let φ : A →+* LaurentPolynomial K :=
    { toFun := fun x => ψ0 (preA x)
      map_one' := by
        have h1 : preA 1 = 1 := IsFractionRing.injective nvCMAlg nvCMFrac
          ((hpreA_eq 1).trans (map_one _).symm)
        rw [h1, map_one]
      map_mul' := fun x y => by
        have hmul : preA (x * y) = preA x * preA y := IsFractionRing.injective nvCMAlg nvCMFrac
          (by rw [hpreA_eq, map_mul, hpreA_eq, hpreA_eq]; rfl)
        rw [hmul, map_mul]
      map_zero' := by
        have h0 : preA 0 = 0 := IsFractionRing.injective nvCMAlg nvCMFrac
          ((hpreA_eq 0).trans (map_zero _).symm)
        rw [h0, map_zero]
      map_add' := fun x y => by
        have hadd : preA (x + y) = preA x + preA y := IsFractionRing.injective nvCMAlg nvCMFrac
          (by rw [hpreA_eq, map_add, hpreA_eq, hpreA_eq]; rfl)
        rw [hadd, map_add] }
  refine ⟨K, inferInstance, inferInstance, inferInstance, A, φ, haA, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨preF x, fun u hu => nvIsDepthLe_of_le (le_trans
      (Finset.le_sup (f := nvDepth) hu)
      (Finset.le_sup (f := fun y => (preF y).coeff.support.sup nvDepth) hx)), hpreF_eq x⟩
  · intro x y hxy
    set f := preA x - preA y
    have hdiff : ψ0 f = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    have hf_mem : f ∈ A_alg := A_alg.sub_mem (hpreA_mem x) (hpreA_mem y)
    have hf0 : f = 0 := by
      apply AddMonoidAlgebra.coeff_injective
      ext u
      by_cases hu : u ∈ f.coeff.support
      · exfalso
        set m := nvEvalFin N u σ0
        have hcm : (ψ0 f).coeff m = 0 := by rw [hdiff]; simp
        rw [hψ0_coeff] at hcm
        have hsum0 : (∑ v ∈ f.coeff.support.filter (fun v => nvEvalFin N v σ0 = m),
            AddMonoidAlgebra.single (evalT v) (f.coeff v)) = 0 :=
          hιK_inj (hcm.trans (map_zero ιK).symm)
        have hcoeff_u := congrArg (fun z : BAlg => z.coeff (evalT u)) hsum0
        simp only [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum,
          Finsupp.zero_apply, Finsupp.finsetSum_apply] at hcoeff_u
        rw [Finset.sum_eq_single u] at hcoeff_u
        · simp [AddMonoidAlgebra.coeff_single] at hcoeff_u
          exact Finsupp.mem_support_iff.mp hu hcoeff_u
        · intro v hv hvu
          have hv_supp : v ∈ f.coeff.support := (Finset.mem_filter.mp hv).1
          have hv_m : nvEvalFin N v σ0 = m := (Finset.mem_filter.mp hv).2
          have hev_ne : evalT v ≠ evalT u := by
            intro heq
            apply hvu
            apply nvEvalFin_inj_on_depth (hf_mem v hv_supp) (hf_mem u hu)
            funext σ
            by_cases hσ : σ = σ0
            · rw [hσ, hv_m]
            · exact congrArg (fun g : T → ℤ => g ⟨σ, hσ⟩) heq
          simp [AddMonoidAlgebra.coeff_single, Ne.symm hev_ne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨hu, rfl⟩))
      · exact Finsupp.notMem_support_iff.mp hu
    apply Subtype.ext; apply Subtype.ext
    rw [← hpreA_eq x, ← hpreA_eq y, sub_eq_zero.mp hf0]
  · intro c hc
    set m0 := nvEvalFin N u0 σ0
    have hm0_ne : m0 ≠ 0 := hσ0_ne
    have hpre_a : preA ⟨a, haA⟩ = preF a :=
      IsFractionRing.injective nvCMAlg nvCMFrac ((hpreA_eq ⟨a, haA⟩).trans (hpreF_eq a).symm)
    have hcm : (ψ0 (preF a)).coeff m0 = 0 := by
      have h1 : ψ0 (preF a) = LaurentPolynomial.C c := by rw [← hpre_a]; exact hc
      rw [h1]
      change (AddMonoidAlgebra.single (0 : ℤ) c).coeff m0 = 0
      simp [hm0_ne]
    rw [hψ0_coeff] at hcm
    have hsum0 : (∑ v ∈ (preF a).coeff.support.filter (fun v => nvEvalFin N v σ0 = m0),
        AddMonoidAlgebra.single (evalT v) ((preF a).coeff v)) = 0 :=
      hιK_inj (hcm.trans (map_zero ιK).symm)
    have hcoeff_u0 := congrArg (fun z : BAlg => z.coeff (evalT u0)) hsum0
    simp only [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum,
      Finsupp.zero_apply, Finsupp.finsetSum_apply] at hcoeff_u0
    rw [Finset.sum_eq_single u0] at hcoeff_u0
    · simp [AddMonoidAlgebra.coeff_single] at hcoeff_u0
      exact Finsupp.mem_support_iff.mp hu0_supp hcoeff_u0
    · intro v hv hvu
      have hv_supp : v ∈ (preF a).coeff.support := (Finset.mem_filter.mp hv).1
      have hv_m : nvEvalFin N v σ0 = m0 := (Finset.mem_filter.mp hv).2
      have hv_depth : nvIsDepthLe N v := nvIsDepthLe_of_le (le_trans
        (Finset.le_sup (f := nvDepth) hv_supp)
        (Finset.le_sup (f := fun x => (preF x).coeff.support.sup nvDepth) haS))
      have hev_ne : evalT v ≠ evalT u0 := by
        intro heq
        apply hvu
        apply nvEvalFin_inj_on_depth hv_depth hu0_depth
        funext σ
        by_cases hσ : σ = σ0
        · rw [hσ, hv_m]
        · exact congrArg (fun g : T → ℤ => g ⟨σ, hσ⟩) heq
      simp [AddMonoidAlgebra.coeff_single, Ne.symm hev_ne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨hu0_supp, rfl⟩))

open Classical in
private noncomputable def nvCMPeriodRing : CMPeriodRingInputs.{0} where
  k := nvK
  F := nvCMFrac
  P := nvCMP
  Ploc := nvCMPloc
  piVal := nvCMPi
  pi_ne_zero := by
    change algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single nvPiU 1) ≠ 0
    refine (map_ne_zero_iff _ (IsFractionRing.injective nvCMAlg nvCMFrac)).mpr ?_
    intro h0
    have := congrArg (fun z : nvCMAlg => z.coeff nvPiU) h0
    simp [AddMonoidAlgebra.coeff_single] at this
  pi_transcendental := by
    intro c hc
    have h1 : AddMonoidAlgebra.single (0 : nvLCCM) c = AddMonoidAlgebra.single nvPiU 1 :=
      IsFractionRing.injective nvCMAlg nvCMFrac hc
    have hne : (0 : nvLCCM) ≠ nvPiU := by
      intro h0
      have := congrArg (fun u : nvLCCM => u.1 (fun _ => false)) h0
      simp [nvPiU] at this
    have := congrArg (fun z : nvCMAlg => z.coeff nvPiU) h1
    simp [AddMonoidAlgebra.coeff_single, hne] at this
  P_le_Ploc := by
    rintro _ ⟨f, _, rfl⟩
    exact ⟨f, rfl⟩
  pi_inv_mem_Ploc := by
    refine ⟨AddMonoidAlgebra.single (-nvPiU) 1, ?_⟩
    change algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (-nvPiU) 1) = (nvCMPi : nvCMFrac)⁻¹
    symm
    apply inv_eq_of_mul_eq_one_right
    change algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single nvPiU 1) *
      algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (-nvPiU) 1) = 1
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    exact map_one _
  Ploc_denom := by
    rintro _ ⟨f, rfl⟩
    classical
    have hbd : ∀ u : nvLCCM, ∃ M : ℕ, ∀ x : ℕ → Bool, -(M : ℤ) ≤ u.1 x := by
      intro u
      let vals : Finset ℤ := Finset.univ.image (nvEvalFin (nvDepth u) u)
      refine ⟨(vals.sup (fun z => (-z).toNat)), fun x => ?_⟩
      let σ : Fin (nvDepth u) → Bool := fun i => x i.1
      have hux : u.1 x = nvEvalFin (nvDepth u) u σ := by
        apply nvDepth_spec u
        intro i hi; simp [σ, hi]
      rw [hux]
      have hle : (-nvEvalFin (nvDepth u) u σ).toNat ≤ vals.sup (fun z => (-z).toNat) :=
        Finset.le_sup (f := fun z => (-z).toNat) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
      omega
    let r : ℕ := f.coeff.support.sup (fun u => Classical.choose (hbd u))
    refine ⟨r, AddMonoidAlgebra.single (r • nvPiU) 1 * f, ?_, ?_⟩
    · intro w hw x
      rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hw) with
        ⟨u1, hu1, u2, hu2, rfl⟩
      rw [AddMonoidAlgebra.coeff_single] at hu1
      have hu1' : u1 = r • nvPiU := Finset.mem_singleton.mp (Finsupp.support_single_subset hu1)
      rw [hu1']
      have hM : -((Classical.choose (hbd u2) : ℕ) : ℤ) ≤ u2.1 x := Classical.choose_spec (hbd u2) x
      have hMr : Classical.choose (hbd u2) ≤ r := Finset.le_sup (f := fun u => Classical.choose (hbd u)) hu2
      have h1 : (r • nvPiU).1 x = (r : ℤ) := by
        change r • (1 : ℤ) = (r : ℤ); simp
      change 0 ≤ (r • nvPiU).1 x + u2.1 x
      rw [h1]
      omega
    · change algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (r • nvPiU) 1 * f) =
        (nvCMPi : nvCMFrac) ^ r * algebraMap nvCMAlg nvCMFrac f
      rw [map_mul, ← nvCMP_pi_pow r]
      rfl
  poly_embed := nvCM_poly_embed
  laurent_embed := nvCM_laurent_embed
  CMField := ℕ
  GalGrp := nvGalGrp
  invGrp := nvInvGrp
  cmPeriod := nvCMPeriod
  cmWeight := nvCMWeight
  cmWeight_pi := by
    rw [nvCMWeight_single one_ne_zero rfl]
    norm_num [nvPiU]
  cmWeight_mul := by
    rintro a b ⟨ra, ha⟩ ⟨rb, hb⟩
    rcases nvCMP_dvd_pi_pow_single ha with ⟨ua, lama, hlama, hua_nn, ha_eq⟩
    rcases nvCMP_dvd_pi_pow_single hb with ⟨ub, lamb, hlamb, hub_nn, hb_eq⟩
    have hab_eq : ((a * b : nvCMP) : nvCMFrac) =
        algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (ua + ub) (lama * lamb)) := by
      rw [Subalgebra.coe_mul, ha_eq, hb_eq, ← map_mul, AddMonoidAlgebra.single_mul_single]
    rw [nvCMWeight_single (mul_ne_zero hlama hlamb) hab_eq,
        nvCMWeight_single hlama ha_eq, nvCMWeight_single hlamb hb_eq]
    have ha1 : 0 ≤ ua.1 (fun _ => false) + ua.1 (fun _ => true) := add_nonneg (hua_nn _) (hua_nn _)
    have hb1 : 0 ≤ ub.1 (fun _ => false) + ub.1 (fun _ => true) := add_nonneg (hub_nn _) (hub_nn _)
    change (ua.1 (fun _ => false) + ub.1 (fun _ => false) +
      (ua.1 (fun _ => true) + ub.1 (fun _ => true))).toNat = _
    omega
  cmWeight_zero_iff := by
    rintro a ⟨r, ha⟩
    rcases nvCMP_dvd_pi_pow_single ha with ⟨u, lam, hlam, hu_nn, ha_eq⟩
    rw [nvCMWeight_single hlam ha_eq]
    constructor
    · intro h0
      have hsum0 : u.1 (fun _ => false) + u.1 (fun _ => true) = 0 := by
        have := add_nonneg (hu_nn (fun _ => false)) (hu_nn (fun _ => true))
        omega
      have hu0 : u = 0 := by
        apply Subtype.ext; funext x
        change u.1 x = 0
        have h1 := nvLCCM_conj_sum_eq u x
        rw [hsum0] at h1
        have := hu_nn x
        have := hu_nn (nvCantorInv x)
        omega
      rw [hu0] at ha_eq
      refine isUnit_iff_exists_inv.mpr ⟨algebraMap nvK nvCMP lam⁻¹, ?_⟩
      apply Subtype.ext
      change (a : nvCMFrac) * algebraMap nvK nvCMFrac lam⁻¹ = 1
      rw [ha_eq]
      have hlam_eq : algebraMap nvK nvCMFrac lam⁻¹ =
          algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single 0 lam⁻¹) := rfl
      rw [hlam_eq, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero,
        mul_inv_cancel₀ hlam]
      exact map_one _
    · intro hunit
      rcases isUnit_iff_exists_inv.mp hunit with ⟨b, hab⟩
      rcases b.2 with ⟨fb, hfb_mem, hfb_eq⟩
      have hfb_eq' : algebraMap nvCMAlg nvCMFrac fb = b.1 := hfb_eq
      have hmul : AddMonoidAlgebra.single u lam * fb = AddMonoidAlgebra.single 0 1 := by
        apply IsFractionRing.injective nvCMAlg nvCMFrac
        rw [map_mul, ← ha_eq, hfb_eq', ← Subalgebra.coe_mul, hab]
        exact (map_one (algebraMap nvCMAlg nvCMFrac)).symm
      have hmul' : fb * AddMonoidAlgebra.single u lam = AddMonoidAlgebra.single 0 1 := by
        rw [mul_comm]; exact hmul
      rcases nvCM_mul_eq_single one_ne_zero hmul' with ⟨v, mu, hmu, hfb_single⟩
      rw [hfb_single, AddMonoidAlgebra.single_mul_single] at hmul
      have huv : u + v = 0 := by
        by_contra hne
        have := congrArg (fun z : nvCMAlg => z.coeff 0) hmul
        simp [AddMonoidAlgebra.coeff_single, hne] at this
      have hv_nn : ∀ x, 0 ≤ v.1 x := fun x => hfb_mem v (by
        rw [hfb_single, AddMonoidAlgebra.coeff_single]
        exact Finsupp.mem_support_iff.mpr (by simp [hmu])) x
      have hu_f : u.1 (fun _ => false) = 0 := by
        have h1 := congrArg (fun z : nvLCCM => z.1 (fun _ => false)) huv
        change u.1 (fun _ => false) + v.1 (fun _ => false) = 0 at h1
        linarith [hu_nn (fun _ => false), hv_nn (fun _ => false)]
      have hu_t : u.1 (fun _ => true) = 0 := by
        have h1 := congrArg (fun z : nvLCCM => z.1 (fun _ => true)) huv
        change u.1 (fun _ => true) + v.1 (fun _ => true) = 0 at h1
        linarith [hu_nn (fun _ => true), hv_nn (fun _ => true)]
      simp [hu_f, hu_t]
  cmPeriod_weight := by
    intro n Ψ hΨ
    rw [nvCMWeight_single one_ne_zero rfl]
    have h2 : (nvCMPeriodU n Ψ hΨ).1 (fun _ => false) + (nvCMPeriodU n Ψ hΨ).1 (fun _ => true) = 1 := by
      have hinv : nvCantorInv (fun _ => false) = fun _ => true := by funext i; rfl
      rw [← hinv]
      change @ite ℤ _ _ 1 0 + @ite ℤ _ _ 1 0 = 1
      rw [nvProj_cantorInv]
      by_cases hx : nvProj n (fun _ => false) ∈ Ψ
      · have hcx : (nvInvGrp n).c * nvProj n (fun _ => false) ∉ Ψ := (hΨ _).mp hx
        simp [hx, hcx]
      · have hcx : (nvInvGrp n).c * nvProj n (fun _ => false) ∈ Ψ := by
          by_contra hnot; exact hx ((hΨ _).mpr hnot)
        simp [hx, hcx]
    rw [h2]; rfl
  cmPeriod_complement_pi := by
    intro n Ψ hΨ hcΨ
    refine ⟨1, one_ne_zero, ?_⟩
    apply Subtype.ext
    change algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (nvCMPeriodU n Ψ hΨ) 1) *
      algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (nvCMPeriodU n {τ | (nvInvGrp n).c * τ ∈ Ψ} hcΨ) 1) =
      algebraMap nvK nvCMFrac 1 * algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single nvPiU 1)
    rw [map_one, one_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 2
    apply Subtype.ext; funext x
    change @ite ℤ (nvProj n x ∈ Ψ) _ 1 0 + @ite ℤ ((nvInvGrp n).c * nvProj n x ∈ Ψ) _ 1 0 = 1
    by_cases hx : nvProj n x ∈ Ψ
    · have hcx : (nvInvGrp n).c * nvProj n x ∉ Ψ := (hΨ _).mp hx
      simp [hx, hcx]
    · have hcx : (nvInvGrp n).c * nvProj n x ∈ Ψ := by
        by_contra hnot; exact hx ((hΨ _).mpr hnot)
      simp [hx, hcx]
  divisor_weight_fn := by
    intro r a ha
    rcases nvCMP_dvd_pi_pow_single ha with ⟨u, lam, hlam, hu_nn, ha_eq⟩
    set n := nvDepth u
    let liftG : nvGalGrp n → (ℕ → Bool) := fun σ i =>
      if h : i < n + 1 then (Multiplicative.toAdd σ ⟨i, h⟩ == (1 : ZMod 2)) else false
    have hlift_proj : ∀ x : ℕ → Bool, ∀ i < n, liftG (nvProj n x) i = x i := by
      intro x i hi
      have hi' : i < n + 1 := Nat.lt_succ_of_lt hi
      simp only [liftG, hi', ↓reduceDIte, nvProj, toAdd_ofAdd]
      cases x i <;> rfl
    have hlift_c : ∀ σ : nvGalGrp n, ∀ i < n,
        liftG ((nvInvGrp n).c * σ) i = nvCantorInv (liftG σ) i := by
      intro σ i hi
      have hi' : i < n + 1 := Nat.lt_succ_of_lt hi
      simp only [liftG, hi', ↓reduceDIte, nvCantorInv, nvInvGrp]
      change ((1 : ZMod 2) + Multiplicative.toAdd σ ⟨i, hi'⟩ == (1 : ZMod 2)) =
        !(Multiplicative.toAdd σ ⟨i, hi'⟩ == (1 : ZMod 2))
      have hdec : ∀ a : ZMod 2, ((1 : ZMod 2) + a == (1 : ZMod 2)) = !(a == (1 : ZMod 2)) := by decide
      exact hdec _
    let w : nvGalGrp n → ℕ := fun σ => (u.1 (liftG σ)).toNat
    refine ⟨n, w, ?_, ?_⟩
    · intro σ
      rw [nvCMWeight_single hlam ha_eq]
      have h1 : u.1 (liftG ((nvInvGrp n).c * σ)) = u.1 (nvCantorInv (liftG σ)) :=
        nvDepth_spec u _ _ (hlift_c σ)
      have h2 := nvLCCM_conj_sum_eq u (liftG σ)
      have hnn1 := hu_nn (liftG σ)
      have hnn2 := hu_nn (nvCantorInv (liftG σ))
      dsimp only [w]
      rw [h1]
      omega
    · intro Φs _hΦ hΨ hw
      refine ⟨lam, hlam, ?_⟩
      apply Subtype.ext
      rw [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, ha_eq]
      have hprod : (∏ j : Fin (nvCMWeight a),
          (nvCMPeriod n (cmReflex (Φs j)) (hΨ j) : nvCMFrac)) =
          algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single
            (∑ j : Fin (nvCMWeight a), nvCMPeriodU n (cmReflex (Φs j)) (hΨ j)) 1) := by
        have h1 : ∀ s : Finset (Fin (nvCMWeight a)),
            (∏ j ∈ s, algebraMap nvCMAlg nvCMFrac
              (AddMonoidAlgebra.single (nvCMPeriodU n (cmReflex (Φs j)) (hΨ j)) 1)) =
            algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single
              (∑ j ∈ s, nvCMPeriodU n (cmReflex (Φs j)) (hΨ j)) 1) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty, Finset.sum_empty]
            have h1 : AddMonoidAlgebra.single (0 : nvLCCM) (1 : nvK) = 1 := rfl
            rw [h1, map_one]
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← map_mul,
              AddMonoidAlgebra.single_mul_single, mul_one]
        exact h1 Finset.univ
      rw [hprod]
      have hlam_eq : (algebraMap nvK nvCMP lam : nvCMFrac) =
          algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single 0 lam) := rfl
      rw [hlam_eq, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      congr 2
      apply Subtype.ext; funext x
      have hux : u.1 x = u.1 (liftG (nvProj n x)) :=
        nvDepth_spec u x (liftG (nvProj n x)) (fun i hi => (hlift_proj x i hi).symm)
      have hwx : u.1 x = (w (nvProj n x) : ℤ) := by
        rw [hux]
        exact (Int.toNat_of_nonneg (hu_nn _)).symm
      rw [hwx, hw (nvProj n x)]
      simp only [Nat.cast_sum]
      change (∑ j : Fin (nvCMWeight a), (cmIndicator (Φs j) (nvProj n x) : ℤ)) =
        (∑ j : Fin (nvCMWeight a), nvCMPeriodU n (cmReflex (Φs j)) (hΨ j)).1 x
      have hsum_eval : ∀ s : Finset (Fin (nvCMWeight a)),
          (∑ j ∈ s, nvCMPeriodU n (cmReflex (Φs j)) (hΨ j)).1 x =
          ∑ j ∈ s, (nvCMPeriodU n (cmReflex (Φs j)) (hΨ j)).1 x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          change (nvCMPeriodU n (cmReflex (Φs j)) (hΨ j)).1 x +
            (∑ k ∈ s, nvCMPeriodU n (cmReflex (Φs k)) (hΨ k)).1 x = _
          rw [ih]
      rw [hsum_eval]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrefl : nvProj n x ∈ cmReflex (Φs j) ↔ nvProj n x ∈ Φs j := by
        simp [cmReflex, nvGalGrp_inv_self]
      change (@ite ℕ (nvProj n x ∈ Φs j) (Classical.propDecidable _) 1 0 : ℤ) =
        @ite ℤ (nvProj n x ∈ cmReflex (Φs j)) (Classical.propDecidable _) 1 0
      by_cases hmem : nvProj n x ∈ Φs j
      · have hmem' : nvProj n x ∈ cmReflex (Φs j) := hrefl.mpr hmem
        simp [hmem, hmem']
      · have hmem' : nvProj n x ∉ cmReflex (Φs j) := fun h => hmem (hrefl.mp h)
        simp [hmem, hmem']
  cm_elliptic_nonassoc := by
    let ωU : ℕ → nvLCCM := fun D =>
      ⟨fun x => if x D then 1 else 0,
       ⟨D + 1, fun x y hxy => by dsimp only; rw [hxy D (Nat.lt_succ_self D)]⟩,
       ⟨1, fun x => by simp [nvCantorInv]; cases x D <;> norm_num⟩⟩
    let ωU' : ℕ → nvLCCM := fun D =>
      ⟨fun x => if x D then 0 else 1,
       ⟨D + 1, fun x y hxy => by dsimp only; rw [hxy D (Nat.lt_succ_self D)]⟩,
       ⟨1, fun x => by simp [nvCantorInv]; cases x D <;> norm_num⟩⟩
    let ω : ℕ → nvCMP := fun D =>
      ⟨algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (ωU D) 1),
       ⟨AddMonoidAlgebra.single (ωU D) 1, fun u hu x => by
         rw [AddMonoidAlgebra.coeff_single] at hu
         have hu' : u = ωU D := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
         rw [hu']; change 0 ≤ if x D then (1 : ℤ) else 0; split_ifs <;> norm_num, rfl⟩⟩
    let ω' : ℕ → nvCMP := fun D =>
      ⟨algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (ωU' D) 1),
       ⟨AddMonoidAlgebra.single (ωU' D) 1, fun u hu x => by
         rw [AddMonoidAlgebra.coeff_single] at hu
         have hu' : u = ωU' D := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
         rw [hu']; change 0 ≤ if x D then (0 : ℤ) else 1; split_ifs <;> norm_num, rfl⟩⟩
    refine ⟨ω, ω', fun _ => 1, fun _ => one_ne_zero, ?_, ?_, ?_⟩
    · intro D
      apply Subtype.ext
      change algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single nvPiU 1) =
        algebraMap nvK nvCMFrac 1 *
        algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (ωU D) 1) *
        algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single (ωU' D) 1)
      rw [map_one, one_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 2
      apply Subtype.ext; funext x
      change (1 : ℤ) = (if x D then 1 else 0) + (if x D then 0 else 1)
      cases x D <;> norm_num
    · intro D
      constructor
      · rw [nvCMWeight_single one_ne_zero rfl]; simp [ωU]
      · rw [nvCMWeight_single one_ne_zero rfl]; simp [ωU']
    · intro D₁ D₂ hne
      have hassoc_eq : ∀ u1 u2 : nvLCCM,
          (∃ (a1 a2 : nvCMP),
            (a1 : nvCMFrac) = algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single u1 1) ∧
            (a2 : nvCMFrac) = algebraMap nvCMAlg nvCMFrac (AddMonoidAlgebra.single u2 1) ∧
            Associated a1 a2) → u1 = u2 := by
        rintro u1 u2 ⟨a1, a2, ha1, ha2, ⟨u, hu⟩⟩
        have hu_dvd : (u : nvCMP) ∣ nvCMPi ^ 0 := ⟨(u⁻¹ : nvCMPˣ), by simp⟩
        rcases nvCMP_dvd_pi_pow_single hu_dvd with ⟨uu, lam, hlam, huu_nn, hu_eq⟩
        have huu0 : uu = 0 := by
          rcases nvCMP_dvd_pi_pow_single (a := (u⁻¹ : nvCMPˣ)) (r := 0) ⟨u, by simp⟩ with
            ⟨uv, lamv, _, huv_nn, huv_eq⟩
          have hmul : AddMonoidAlgebra.single uu lam * AddMonoidAlgebra.single uv lamv =
              AddMonoidAlgebra.single 0 1 := by
            apply IsFractionRing.injective nvCMAlg nvCMFrac
            rw [map_mul, ← hu_eq, ← huv_eq, ← Subalgebra.coe_mul]
            have : ((u : nvCMP) * (u⁻¹ : nvCMPˣ) : nvCMP) = 1 := u.mul_inv
            rw [this]
            exact (map_one (algebraMap nvCMAlg nvCMFrac)).symm
          rw [AddMonoidAlgebra.single_mul_single] at hmul
          have h0 : uu + uv = 0 := by
            by_contra hne0
            have := congrArg (fun z : nvCMAlg => z.coeff 0) hmul
            simp [AddMonoidAlgebra.coeff_single, hne0] at this
          apply Subtype.ext; funext x
          change uu.1 x = 0
          have h1 := congrArg (fun z : nvLCCM => z.1 x) h0
          change uu.1 x + uv.1 x = 0 at h1
          linarith [huu_nn x, huv_nn x]
        have hsing : AddMonoidAlgebra.single u1 lam = AddMonoidAlgebra.single u2 1 := by
          apply IsFractionRing.injective nvCMAlg nvCMFrac
          have h1 := congrArg (Subtype.val : nvCMP → nvCMFrac) hu
          rw [Subalgebra.coe_mul, ha1, ha2, hu_eq, huu0, ← map_mul,
            AddMonoidAlgebra.single_mul_single, add_zero, one_mul] at h1
          exact h1
        by_contra hne'
        have := congrArg (fun z : nvCMAlg => z.coeff u2) hsing
        simp [AddMonoidAlgebra.coeff_single, hne'] at this
      constructor
      · intro h
        have heq := hassoc_eq (ωU D₁) (ωU D₂) ⟨ω D₁, ω D₂, rfl, rfl, h⟩
        have h1 := congrArg (fun u : nvLCCM => u.1 (fun i => decide (i = D₁))) heq
        simp [ωU] at h1
        exact hne h1.symm
      · intro h
        have heq := hassoc_eq (ωU D₁) (ωU' D₂) ⟨ω D₁, ω' D₂, rfl, rfl, h⟩
        have h1 := congrArg (fun u : nvLCCM => u.1 (fun _ => false)) heq
        simp [ωU, ωU'] at h1

/-- Concrete non-vacuity witness for `PureTransInputs`, `MTFamilyInputs`, and `CMPeriodRingInputs`
(`CLAIM_MAP.tsv` declaration 12). -/
theorem nv_geometric_period_inputs :
    (∃ I : PureTransInputs.{0}, Nonempty (MTFamilyInputs.{0} I)) ∧
    Nonempty CMPeriodRingInputs.{0} :=
  ⟨⟨nvPureTrans, ⟨nvMTFamily⟩⟩, ⟨nvCMPeriodRing⟩⟩

end PeriodFieldH10

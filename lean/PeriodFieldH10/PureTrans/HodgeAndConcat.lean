/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Hodge-Jump Stabilization, Countable Pure-Transcendence Concatenation, and Multiquadratic Independence

Unconditional pure-Mathlib proofs of the algebraic and field-theoretic engines for
Section 3 (global pure transcendence of `F / k`, uniformly Hodge-bounded finite algebraic
jumps, countable concatenation of pure transcendence bases, radical exclusion `π^{1/n} ∉ F`,
downward dimension stabilization, and multiquadratic character orthogonality).
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open scoped BigOperators

/-! ### Private Helpers for Bounded-Degree Directed Stabilization -/

private lemma isIntegral_of_isIntegral_restrict {k F : Type u} [Field k] [Field F] [Algebra k F]
    {K : IntermediateField k F} (M : IntermediateField K F) [Module.Finite K M]
    {x : F} (hx : IsIntegral (M.restrictScalars k) x) : IsIntegral K x := by
  have hxM : IsIntegral M x := by
    rcases hx with ⟨P, hPmonic, hPeval⟩
    let e : (M.restrictScalars k) ≃+* M := RingEquiv.refl _
    refine ⟨P.map e.toRingHom, hPmonic.map e.toRingHom, ?_⟩
    have hcomp : (algebraMap M F).comp e.toRingHom = algebraMap (M.restrictScalars k) F := by
      ext y; rfl
    rw [Polynomial.eval₂_map, hcomp]
    exact hPeval
  have : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
  exact isIntegral_trans (A := M) x hxM

private lemma exists_max_finrank {Idx : Type u} [Nonempty Idx] (D : ℕ) (hD : 0 < D)
    (r : Idx → ℕ) (hr : ∀ i, r i ∣ D) :
    ∃ i₀ : Idx, ∀ j : Idx, r j ≤ r i₀ := by
  have hle : ∀ i, r i ≤ D := fun i => Nat.le_of_dvd hD (hr i)
  have hex : ∃ n : ℕ, ∀ i : Idx, r i ≤ n := ⟨D, hle⟩
  classical
  let m := Nat.find hex
  have hm_ub : ∀ i : Idx, r i ≤ m := Nat.find_spec hex
  have hm_att : ∃ i₀ : Idx, r i₀ = m := by
    by_cases hm0 : m = 0
    · obtain ⟨i₀⟩ := ‹Nonempty Idx›
      exact ⟨i₀, by rw [hm0]; exact Nat.le_zero.mp (hm0 ▸ hm_ub i₀)⟩
    · by_contra hno
      have hlt : ∀ i : Idx, r i ≤ m - 1 := by
        intro i
        have h1 : r i ≤ m := hm_ub i
        have h2 : r i ≠ m := fun h => hno ⟨i, h⟩
        omega
      have hmin := Nat.find_min hex (show m - 1 < m by omega)
      exact hmin hlt
  rcases hm_att with ⟨i₀, hi₀⟩
  exact ⟨i₀, fun j => hi₀ ▸ hm_ub j⟩

/-! ### Private Helpers for Countable Pure-Transcendence Concatenation -/

private lemma step_disjoint {k F : Type u} [Field k] [Field F] [Algebra k F]
    {L : IntermediateField k F} {A B : Set F}
    (hAL : A ⊆ (L : Set F)) (hB : AlgebraicIndependent L ((↑) : B → F)) :
    Disjoint A B := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have h1 : MvPolynomial.aeval ((↑) : B → F)
      (MvPolynomial.X (⟨x, hxB⟩ : B) - MvPolynomial.C (⟨x, hAL hxA⟩ : L)) = 0 := by
    simp
  have hzero : MvPolynomial.X (⟨x, hxB⟩ : B) - MvPolynomial.C (⟨x, hAL hxA⟩ : L) = 0 :=
    algebraicIndependent_iff.mp hB _ h1
  have hev0 := congrArg (MvPolynomial.eval (fun _ : B => (0 : L))) hzero
  have hev1 := congrArg (MvPolynomial.eval (fun _ : B => (1 : L))) hzero
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at hev0 hev1
  have h10 : (1 : L) = 0 := by
    have hx0 : (⟨x, hAL hxA⟩ : L) = 0 := by simpa using hev0
    rw [hx0, sub_zero] at hev1
    exact hev1
  exact one_ne_zero h10

private lemma algIndep_union_step {k F : Type u} [Field k] [Field F] [Algebra k F]
    {L₀ L : IntermediateField k F} (hL₀L : L₀ ≤ L) {A B : Set F}
    (hAL : A ⊆ (L : Set F))
    (hA : AlgebraicIndependent L₀ ((↑) : A → F))
    (hB : AlgebraicIndependent L ((↑) : B → F)) :
    AlgebraicIndependent L₀ ((↑) : (A ∪ B : Set F) → F) := by
  classical
  have hdisj : Disjoint A B := step_disjoint hAL hB
  let e : B ⊕ A ≃ (A ∪ B : Set F) :=
    (Equiv.sumComm B A).trans (Equiv.Set.union hdisj).symm
  rw [algebraicIndependent_iff]
  intro p hp
  let q : MvPolynomial (B ⊕ A) L₀ := MvPolynomial.rename e.symm p
  let q' : MvPolynomial B (MvPolynomial A L₀) := MvPolynomial.sumAlgEquiv L₀ B A q
  let incl : L₀ →+* L :=
    { toFun := fun c => ⟨c.1, hL₀L c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let evA : MvPolynomial A L₀ →+* L :=
    MvPolynomial.eval₂Hom incl (fun a => ⟨a.1, hAL a.2⟩)
  have hevA_alg : (algebraMap L F).comp evA =
      (MvPolynomial.aeval ((↑) : A → F) : MvPolynomial A L₀ →ₐ[L₀] F).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evA, incl]
    · intro a; simp [evA]
  let r : MvPolynomial B L := MvPolynomial.map evA q'
  have hr_eval : MvPolynomial.aeval ((↑) : B → F) r = MvPolynomial.aeval ((↑) : (A ∪ B : Set F) → F) p := by
    have hcomp_eq :
        ((MvPolynomial.aeval ((↑) : B → F) : MvPolynomial B L →ₐ[L] F).toRingHom.comp
          (MvPolynomial.map evA)).comp (MvPolynomial.sumAlgEquiv L₀ B A).toRingHom =
        (MvPolynomial.aeval (fun s : B ⊕ A => ((e s : (A ∪ B : Set F)) : F)) :
          MvPolynomial (B ⊕ A) L₀ →ₐ[L₀] F).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [evA, incl]
      · intro s
        cases s with
        | inl b =>
          simp [e]
        | inr a =>
          simp [e, evA]
    have h1 := RingHom.congr_fun hcomp_eq q
    change MvPolynomial.aeval ((↑) : B → F) r =
      MvPolynomial.aeval (fun s : B ⊕ A => ((e s : (A ∪ B : Set F)) : F))
        (MvPolynomial.rename e.symm p) at h1
    rw [h1, MvPolynomial.aeval_rename]
    congr 1
    ext x
    simp
  rw [hp] at hr_eval
  have hr0 : r = 0 := algebraicIndependent_iff.mp hB r hr_eval
  have hq'0 : q' = 0 := by
    apply MvPolynomial.ext
    intro m
    have hm : r.coeff m = 0 := by rw [hr0]; simp
    rw [MvPolynomial.coeff_map] at hm
    have hzeroF : MvPolynomial.aeval ((↑) : A → F) (q'.coeff m) = 0 := by
      have := RingHom.congr_fun hevA_alg (q'.coeff m)
      dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [← this, hm, map_zero]
    exact algebraicIndependent_iff.mp hA (q'.coeff m) hzeroF
  have hq0 : q = 0 := (MvPolynomial.sumAlgEquiv L₀ B A).injective (by rw [map_zero]; exact hq'0)
  exact MvPolynomial.rename_injective e.symm e.symm.injective (by rw [map_zero]; exact hq0)

private lemma union_lt_algIndep {k F : Type u} [Field k] [Field F] [Algebra k F]
    (L : ℕ → IntermediateField k F) (B : ℕ → Set F)
    (hmono : ∀ m, L m ≤ L (m + 1))
    (hstep : ∀ m, IsStepPureTransBasis (L m) (L (m + 1)) (B m)) :
    ∀ N : ℕ,
      (⋃ (m : ℕ) (_ : m < N), B m) ⊆ (L N : Set F) ∧
      AlgebraicIndependent (L 0) ((↑) : (⋃ (m : ℕ) (_ : m < N), B m : Set F) → F) := by
  have hle : ∀ a b : ℕ, a ≤ b → L a ≤ L b := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (hmono _)
  intro N
  induction N with
  | zero =>
    have hempty : (⋃ (m : ℕ) (_ : m < 0), B m) = ∅ := by simp
    refine ⟨by rw [hempty]; exact Set.empty_subset _, ?_⟩
    rw [algebraicIndependent_iff]
    intro p hp
    have : IsEmpty (⋃ (m : ℕ) (_ : m < 0), B m : Set F) := by
      rw [Set.isEmpty_coe_sort]; exact hempty
    let e := MvPolynomial.isEmptyAlgEquiv (L 0) (⋃ (m : ℕ) (_ : m < 0), B m : Set F)
    have hpe : p = MvPolynomial.C (e p) := by
      apply e.injective
      simp [e]
    rw [hpe, MvPolynomial.aeval_C] at hp
    have h0 : e p = 0 := (algebraMap (L 0) F).injective (by rw [map_zero]; exact hp)
    rw [hpe, h0, map_zero]
  | succ N ih =>
    rcases ih with ⟨hsubN, hindN⟩
    have hunion : (⋃ (m : ℕ) (_ : m < N + 1), B m) =
        (⋃ (m : ℕ) (_ : m < N), B m) ∪ B N := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨m, hm, hxm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · left; exact ⟨m, hlt, hxm⟩
        · right; exact hxm
      · rintro (⟨m, hm, hxm⟩ | hxN)
        · exact ⟨m, Nat.lt_succ_of_lt hm, hxm⟩
        · exact ⟨N, Nat.lt_succ_self N, hxN⟩
    have hsub_succ : (⋃ (m : ℕ) (_ : m < N + 1), B m) ⊆ (L (N + 1) : Set F) := by
      rw [hunion]
      exact Set.union_subset (Set.Subset.trans hsubN (hmono N)) (hstep N).2.1
    refine ⟨hsub_succ, ?_⟩
    have hstep_ind : AlgebraicIndependent (L 0)
        ((↑) : ((⋃ (m : ℕ) (_ : m < N), B m) ∪ B N : Set F) → F) :=
      algIndep_union_step (hle 0 N (Nat.zero_le N)) hsubN hindN (hstep N).2.2.1
    rw [hunion]
    exact hstep_ind

/-! ### Private Helper for `π^{1/n} ∉ F` -/

private lemma mem_adjoin_singleton_div_poly {k F : Type u} [Field k] [Field F] [Algebra k F]
    (pi : F) {y : F} (hy : y ∈ IntermediateField.adjoin k ({pi} : Set F)) :
    ∃ p q : Polynomial k, Polynomial.aeval pi q ≠ 0 ∧
      y = Polynomial.aeval pi p / Polynomial.aeval pi q := by
  let S : IntermediateField k F :=
    { carrier := {z : F | ∃ p q : Polynomial k,
        Polynomial.aeval pi q ≠ 0 ∧ z = Polynomial.aeval pi p / Polynomial.aeval pi q}
      mul_mem' := by
        rintro a b ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * p2, q1 * q2, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hq1 hq2
        · rw [map_mul, map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, ?_, ?_⟩
        · rw [map_mul]; exact mul_ne_zero hq1 hq2
        · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq1 hq2]; ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by
        rintro a ⟨p1, q1, hq1, rfl⟩
        by_cases hp1 : Polynomial.aeval pi p1 = 0
        · refine ⟨0, 1, by simp, ?_⟩
          simp [hp1]
        · exact ⟨q1, p1, hp1, by rw [inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, by simp, by simp⟩ }
  have hle : IntermediateField.adjoin k ({pi} : Set F) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hle hy

/-! ### Declaration 6: Hodge-Jump Stabilization & Pure-Transcendence Concatenation -/

/-- Section 3 (Lattice index divisibility, bounded-degree directed stabilization, countable
pure-transcendence basis concatenation, `π^{1/n} ∉ F`, downward dimension stabilization,
and multiquadratic character orthogonality). -/
theorem hodge_jump_stabilization_and_pure_transcendence_concat :
    (∀ {G : Type u} [AddCommGroup G] (Λ H : AddSubgroup G),
      Λ ≤ H → H.index ∣ Λ.index) ∧
    (∀ {k F : Type u} [Field k] [Field F] [Algebra k F]
      (K : IntermediateField k F) (Idx : Type u) (Fs : Idx → IntermediateField k F) (D : ℕ),
      0 < D →
      (∀ i, K ≤ Fs i) →
      (∀ x : F, ∃ i, x ∈ Fs i) →
      (∀ i j, ∃ l, Fs i ≤ Fs l ∧ Fs j ≤ Fs l) →
      (∀ i, ∃ M : IntermediateField K F,
        IsRelAlgClosedIn (M.restrictScalars k) (Fs i) ∧
        Module.Finite K M ∧ Module.finrank K M ∣ D) →
      ∃ (i₀ : Idx) (M₀ : IntermediateField K F),
        (M₀.restrictScalars k) ≤ Fs i₀ ∧
        IsRelAlgClosed (M₀.restrictScalars k) ∧
        Module.Finite K M₀ ∧ Module.finrank K M₀ ∣ D) ∧
    (∀ {k F : Type u} [Field k] [Field F] [Algebra k F]
      (L : ℕ → IntermediateField k F) (B : ℕ → Set F),
      (∀ m, L m ≤ L (m + 1)) →
      (⨆ m, L m) = ⊤ →
      (∀ m, IsStepPureTransBasis (L m) (L (m + 1)) (B m)) →
      IsPureTransBasis (L 0) (⋃ m, B m) ∧
      ((∀ m, (B m).Countable) → (⋃ m, B m).Countable)) ∧
    (∀ {k F : Type u} [Field k] [Field F] [Algebra k F] (pi : F),
      (¬ IsAlgebraic k pi) →
      IsRelAlgClosed (IntermediateField.adjoin k ({pi} : Set F)) →
      ∀ (n : ℕ) (x : F), 2 ≤ n → x ^ n ≠ pi) ∧
    (∀ {Idx : Type u} [Nonempty Idx] (le : Idx → Idx → Prop) (dimK : Idx → ℕ),
      (∀ i j, ∃ l, le i l ∧ le j l) →
      (∀ i j, le i j → dimK j ≤ dimK i) →
      ∃ i₀ : Idx, ∀ j : Idx, le i₀ j → dimK j = dimK i₀) ∧
    (∀ s : ℕ,
      LinearIndependent ℚ
        (fun idx : Option (Fin s) =>
          Option.elim'
            (fun _ : Fin s → ZMod 2 => (1 : ℚ))
            (fun i => fun x : Fin s → ZMod 2 => if x i = 0 then (1 : ℚ) else 0)
            idx)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Lattice index divisibility
    intro G _ Λ H hle
    exact ⟨Λ.relIndex H, by rw [mul_comm, AddSubgroup.relIndex_mul_index hle]⟩
  · -- Part 2: Bounded-degree directed stabilization
    intro k F _ _ _ K Idx Fs D hD _hK hexhaust hdir hM
    have hne : Nonempty Idx := by
      obtain ⟨i, _⟩ := hexhaust 0
      exact ⟨i⟩
    choose M hMclosed hMfin hMdvd using hM
    obtain ⟨i₀, hi₀_max⟩ := exists_max_finrank D hD (fun i => Module.finrank K (M i)) hMdvd
    refine ⟨i₀, M i₀, (hMclosed i₀).1, ?_, hMfin i₀, hMdvd i₀⟩
    intro x hx
    have : Module.Finite K (M i₀) := hMfin i₀
    have hxK : IsIntegral K x := isIntegral_of_isIntegral_restrict (M i₀) hx
    obtain ⟨ix, hix⟩ := hexhaust x
    obtain ⟨l, hl0, hlx⟩ := hdir i₀ ix
    have : Module.Finite K (M l) := hMfin l
    have hM0_le_Ml : M i₀ ≤ M l := by
      intro y hy
      have hy_Fsl : y ∈ Fs l := hl0 ((hMclosed i₀).1 hy)
      have hy_int_K : IsIntegral K y := by
        have h1 : IsIntegral K (⟨y, hy⟩ : M i₀) := Algebra.IsIntegral.isIntegral _
        exact h1.map (IsScalarTower.toAlgHom K (M i₀) F)
      have hy_int_Ml : IsIntegral ((M l).restrictScalars k) y := by
        rcases hy_int_K with ⟨P, hPmonic, hPeval⟩
        let ι : K →+* (M l).restrictScalars k :=
          { toFun := fun c => ⟨c.1, (M l).algebraMap_mem c⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        refine ⟨P.map ι, hPmonic.map ι, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hPeval
      exact (hMclosed l).2 y hy_Fsl hy_int_Ml
    have hsub_le : (M i₀).toSubmodule ≤ (M l).toSubmodule := hM0_le_Ml
    have hfin_le : Module.finrank K (M i₀) ≤ Module.finrank K (M l) :=
      Submodule.finrank_mono hsub_le
    have hfin_ge : Module.finrank K (M l) ≤ Module.finrank K (M i₀) := hi₀_max l
    have hsub_eq : (M i₀).toSubmodule = (M l).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hsub_le (le_antisymm hfin_le hfin_ge)
    have hx_Ml : x ∈ M l := by
      have hx_int_Ml : IsIntegral ((M l).restrictScalars k) x := by
        rcases hxK with ⟨P, hPmonic, hPeval⟩
        let ι : K →+* (M l).restrictScalars k :=
          { toFun := fun c => ⟨c.1, (M l).algebraMap_mem c⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        refine ⟨P.map ι, hPmonic.map ι, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hPeval
      exact (hMclosed l).2 x (hlx hix) hx_int_Ml
    have hx_sub : x ∈ (M i₀).toSubmodule := hsub_eq ▸ hx_Ml
    exact hx_sub
  · -- Part 3: Countable pure-transcendence basis concatenation
    intro k F _ _ _ L B hmono htop hstep
    refine ⟨⟨?_, ?_⟩, fun hc => Set.countable_iUnion hc⟩
    · -- Algebraic independence of `⋃ m, B m` over `L 0`
      classical
      rw [algebraicIndependent_iff]
      intro p hp
      have hvars : ∀ x : (⋃ m, B m : Set F), ∃ m : ℕ, x.1 ∈ B m := fun x => Set.mem_iUnion.mp x.2
      choose idxOf hidxOf using hvars
      let N : ℕ := p.vars.sup idxOf + 1
      let B_ltN : Set F := ⋃ (m : ℕ) (_ : m < N), B m
      have hmemN : ∀ x ∈ p.vars, x.1 ∈ B_ltN := by
        intro x hx
        rw [Set.mem_iUnion₂]
        refine ⟨idxOf x, ?_, hidxOf x⟩
        have hle : idxOf x ≤ p.vars.sup idxOf := Finset.le_sup hx
        omega
      let g : B_ltN → (⋃ m, B m : Set F) := fun y =>
        ⟨y.1, by
          rcases Set.mem_iUnion₂.mp y.2 with ⟨m, _, hxm⟩
          exact Set.mem_iUnion.mpr ⟨m, hxm⟩⟩
      let q : MvPolynomial B_ltN (L 0) :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun x => if h : x.1 ∈ B_ltN then MvPolynomial.X (⟨x.1, h⟩ : B_ltN) else 0) p
      have hren : MvPolynomial.rename g q = p := by
        have hq_eq : MvPolynomial.rename g q =
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun x : (⋃ m, B m : Set F) =>
                if x.1 ∈ B_ltN then MvPolynomial.X x else 0) p := by
          dsimp only [q]
          have hcomp : (MvPolynomial.rename (R := L 0) g).toRingHom.comp
              (MvPolynomial.eval₂Hom MvPolynomial.C
                (fun x : (⋃ m, B m : Set F) =>
                  if h : x.1 ∈ B_ltN then MvPolynomial.X (⟨x.1, h⟩ : B_ltN) else 0)) =
              MvPolynomial.eval₂Hom MvPolynomial.C
                (fun x : (⋃ m, B m : Set F) =>
                  if x.1 ∈ B_ltN then MvPolynomial.X x else 0) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro x
              by_cases hx : x.1 ∈ B_ltN
              · simp [hx, g]
              · simp [hx]
          exact RingHom.congr_fun hcomp p
        rw [hq_eq]
        have hid : MvPolynomial.eval₂Hom (MvPolynomial.C (σ := (⋃ m, B m : Set F)) (R := L 0))
            MvPolynomial.X p = p := by
          have hcomp : MvPolynomial.eval₂Hom (MvPolynomial.C (σ := (⋃ m, B m : Set F)) (R := L 0))
              MvPolynomial.X = RingHom.id _ := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro x; simp
          exact RingHom.congr_fun hcomp p
        conv_rhs => rw [← hid]
        apply MvPolynomial.eval₂_congr
        intro i c hi hc
        have hiv : i ∈ p.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨c, MvPolynomial.mem_support_iff.mpr hc, hi⟩
        simp [hmemN i hiv]
      have hq_eval : MvPolynomial.aeval ((↑) : B_ltN → F) q = 0 := by
        have h1 : MvPolynomial.aeval ((↑) : (⋃ m, B m : Set F) → F) (MvPolynomial.rename g q) = 0 := by
          rw [hren]; exact hp
        rw [MvPolynomial.aeval_rename] at h1
        exact h1
      have hq0 : q = 0 := algebraicIndependent_iff.mp (union_lt_algIndep L B hmono hstep N).2 q hq_eval
      rw [← hren, hq0, map_zero]
    · -- `IntermediateField.adjoin (L 0) (⋃ m, B m) = ⊤`
      rw [eq_top_iff]
      have hle_m : ∀ m : ℕ, L m ≤ (IntermediateField.adjoin (L 0) (⋃ n, B n)).restrictScalars k := by
        intro m
        induction m with
        | zero =>
          intro x hx
          exact (IntermediateField.adjoin (L 0) (⋃ n, B n)).algebraMap_mem ⟨x, hx⟩
        | succ m ih =>
          rw [← (hstep m).2.2.2]
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hxL | hxB)
          · exact ih hxL
          · exact IntermediateField.subset_adjoin (L 0) (⋃ n, B n) (Set.mem_iUnion.mpr ⟨m, hxB⟩)
      have hsup : (⨆ m, L m) ≤ (IntermediateField.adjoin (L 0) (⋃ n, B n)).restrictScalars k :=
        iSup_le hle_m
      rw [htop] at hsup
      intro x _
      exact hsup trivial
  · -- Part 4: `π^{1/n} ∉ F`
    intro k F _ _ _ pi htrans hrac n x hn hxn
    have hx_int : IsIntegral (IntermediateField.adjoin k ({pi} : Set F)) x := by
      let Kpi := IntermediateField.adjoin k ({pi} : Set F)
      have hpi_mem : pi ∈ Kpi := IntermediateField.subset_adjoin k _ (Set.mem_singleton pi)
      refine ⟨Polynomial.X ^ n - Polynomial.C (⟨pi, hpi_mem⟩ : Kpi), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ (by omega)
      · simp [hxn]
    have hx_mem : x ∈ IntermediateField.adjoin k ({pi} : Set F) := hrac x hx_int
    obtain ⟨p, q, hqne, hx_eq⟩ := mem_adjoin_singleton_div_poly pi hx_mem
    have hq_poly_ne : q ≠ 0 := fun h0 => hqne (by rw [h0, map_zero])
    have haeval_inj : Function.Injective (Polynomial.aeval (R := k) pi) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      by_contra hfne
      exact htrans ⟨f, hfne, hf⟩
    have hpow_eq : Polynomial.aeval pi (p ^ n) = Polynomial.aeval pi (Polynomial.X * q ^ n) := by
      rw [map_pow, map_mul, Polynomial.aeval_X, map_pow]
      have h1 : (Polynomial.aeval pi p / Polynomial.aeval pi q) ^ n = pi := by
        rw [← hx_eq]; exact hxn
      rw [div_pow] at h1
      have hqn_ne : (Polynomial.aeval pi q) ^ n ≠ 0 := pow_ne_zero n hqne
      exact (div_eq_iff hqn_ne).mp h1
    have hpoly_eq : p ^ n = Polynomial.X * q ^ n := haeval_inj hpow_eq
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, zero_pow (by omega)] at hpoly_eq
      have hXne : (Polynomial.X : Polynomial k) ≠ 0 := Polynomial.X_ne_zero
      have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq_poly_ne
      exact mul_ne_zero hXne hqn_ne hpoly_eq.symm
    have hdeg := congrArg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero n hq_poly_ne),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
    have hmod := congrArg (fun t => t % n) hdeg
    simp [Nat.mul_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)] at hmod
  · -- Part 5: Downward `ℕ`-valued stabilization
    intro Idx _ le dimK _hdir hanti
    classical
    have hex : ∃ n : ℕ, ∃ i : Idx, dimK i = n := by
      obtain ⟨i⟩ := ‹Nonempty Idx›
      exact ⟨dimK i, i, rfl⟩
    let m := Nat.find hex
    obtain ⟨i₀, hi₀⟩ := Nat.find_spec hex
    refine ⟨i₀, ?_⟩
    intro j hj
    have hle : dimK j ≤ dimK i₀ := hanti i₀ j hj
    have hge : m ≤ dimK j := Nat.find_min' hex ⟨j, rfl⟩
    omega
  · -- Part 6: Multiquadratic character orthogonality
    intro s
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnone : c none = 0 := by
      have h1 := congr_fun hc (fun _ : Fin s => (1 : ZMod 2))
      rw [Fintype.sum_option] at h1
      simp only [Option.elim'_none, Option.elim'_some, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h1
      have hsum0 : ∑ i : Fin s, c (some i) * (if (1 : ZMod 2) = 0 then (1 : ℚ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
        simp [h10]
      linarith
    intro idx
    cases idx with
    | none => exact hnone
    | some j =>
      have hj := congr_fun hc (fun i : Fin s => if i = j then (0 : ZMod 2) else 1)
      rw [Fintype.sum_option] at hj
      simp only [Option.elim'_none, Option.elim'_some, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, hnone, zero_add] at hj
      have hsum : (∑ i : Fin s,
          c (some i) * (if (if i = j then (0 : ZMod 2) else 1) = 0 then (1 : ℚ) else 0)) =
          c (some j) := by
        have hterm : ∀ i : Fin s,
            c (some i) * (if (if i = j then (0 : ZMod 2) else 1) = 0 then (1 : ℚ) else 0) =
            if i = j then c (some j) else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
            simp [hij, h10]
        rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq']
        simp
      rw [hsum] at hj
      exact hj

end PeriodFieldH10

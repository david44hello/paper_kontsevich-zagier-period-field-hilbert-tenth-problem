/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Explicit Elliptic Curve `E : y^2 = x^3 + x + 1`, Conic Parity, Kummer Bound, and Shift Engine

Unconditional pure-Mathlib proofs of all algebraic and arithmetic components of Appendix B:
1. Explicit invariants and point doubling on `E : y^2 = x^3 + x + 1`:
   `Δ = -496 ≠ 0`, `j(E) = 6912 / 31 ∉ ℤ`, `T = (0, 1) ∈ E`, `2 T = (1/4, -9/8) ∈ E`, `1/4 ∉ ℤ`.
2. Discrete-valuation conic parity obstruction: `val(u) = 0, val(x) = 1, u Y^2 + x Z^2 = 1`
   forces `val(Y) = 0`, `0 ≤ val(Z)`, and `IsSquare (res u)`.
3. Elementary Kummer `2^{D+1} > D` square-class degree obstruction in characteristic zero.
4. Finite exceptional-set elimination via `q₀ * m + h`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open scoped BigOperators

/-! ### Private Helpers for Discrete-Valuation Conic Parity -/

private lemma val_neg_one {F κ : Type u} [Field F] [Field κ] (V : AdditiveDiscreteVal F κ) :
    V.val (-1) = 0 := by
  have h1 : V.val ((-1 : F) * (-1 : F)) = V.val 1 := by simp
  rw [V.val_mul, V.val_one] at h1
  cases h : V.val (-1) with
  | top =>
    rw [h] at h1
    exact absurd h1 (by simp)
  | coe z =>
    rw [h] at h1
    have hz : z + z = 0 := by exact_mod_cast h1
    have hz0 : z = 0 := by omega
    subst hz0; rfl

private lemma val_neg {F κ : Type u} [Field F] [Field κ] (V : AdditiveDiscreteVal F κ) (x : F) :
    V.val (-x) = V.val x := by
  have h : -x = (-1 : F) * x := by ring
  rw [h, V.val_mul, val_neg_one V, zero_add]

private lemma val_add_eq_left_of_lt {F κ : Type u} [Field F] [Field κ]
    (V : AdditiveDiscreteVal F κ) {a b : F} (h : V.val a < V.val b) :
    V.val (a + b) = V.val a := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmin : min (V.val (a + b)) (V.val (-b)) ≤ V.val ((a + b) + (-b)) :=
      V.val_add_ge (a + b) (-b)
    rw [add_neg_cancel_right, val_neg V] at hmin
    have hlt_min : V.val a < min (V.val (a + b)) (V.val b) := lt_min hgt h
    exact not_lt_of_ge hmin hlt_min
  · have hge := V.val_add_ge a b
    rwa [min_eq_left (le_of_lt h)] at hge

/-! ### Private Helpers for Elementary Kummer `2^m` Linear Independence -/

private def kummerProd {E : Type u} [CommMonoid E] {m : ℕ}
    (r : Fin m → E) (S : Finset (Fin m)) : E :=
  ∏ i ∈ S, r i

private lemma kummerProd_mul {F E : Type u} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (f : Fin m → F) (r : Fin m → E)
    (hr : ∀ i, r i ^ 2 = algebraMap F E (f i)) (S T : Finset (Fin m)) :
    kummerProd r S * kummerProd r T =
      algebraMap F E (∏ i ∈ S ∩ T, f i) * kummerProd r (symmDiff S T) := by
  classical
  dsimp only [kummerProd]
  have hS : S = (S ∩ T) ∪ (S \ T) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hT : x ∈ T <;> simp [hT]
  have hT : T = (S ∩ T) ∪ (T \ S) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hS : x ∈ S <;> simp [hS]
  have hSd : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hTd : Disjoint (S ∩ T) (T \ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hSTd : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hsymm : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  conv_lhs => arg 1; rw [hS, Finset.prod_union hSd]
  conv_lhs => arg 2; rw [hT, Finset.prod_union hTd]
  rw [hsymm, Finset.prod_union hSTd]
  have hsq : (∏ i ∈ S ∩ T, r i) * (∏ i ∈ S ∩ T, r i) = algebraMap F E (∏ i ∈ S ∩ T, f i) := by
    rw [← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [← sq, hr i]
  calc ((∏ i ∈ S ∩ T, r i) * (∏ i ∈ S \ T, r i)) * ((∏ i ∈ S ∩ T, r i) * (∏ i ∈ T \ S, r i))
      = ((∏ i ∈ S ∩ T, r i) * (∏ i ∈ S ∩ T, r i)) *
        ((∏ i ∈ S \ T, r i) * (∏ i ∈ T \ S, r i)) := by ring
    _ = algebraMap F E (∏ i ∈ S ∩ T, f i) *
        ((∏ i ∈ S \ T, r i) * (∏ i ∈ T \ S, r i)) := by rw [hsq]

private lemma kummer_span_mul_mem {F E : Type u} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (f : Fin m → F) (r : Fin m → E)
    (hr : ∀ i, r i ^ 2 = algebraMap F E (f i)) :
    let L : Submodule F E := Submodule.span F (Set.range (kummerProd r))
    ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L := by
  intro L a ha b hb
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨S, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨T, rfl⟩
      rw [kummerProd_mul f r hr S T, ← Algebra.smul_def]
      exact Submodule.smul_mem L _ (Submodule.subset_span ⟨symmDiff S T, rfl⟩)
    · rw [mul_zero]; exact Submodule.zero_mem L
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem L hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem L c hx
  · rw [zero_mul]; exact Submodule.zero_mem L
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem L hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem L c hx

private lemma kummer_span_inv_mem {F E : Type u} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (f : Fin m → F) (r : Fin m → E)
    (hr : ∀ i, r i ^ 2 = algebraMap F E (f i)) :
    let L : Submodule F E := Submodule.span F (Set.range (kummerProd r))
    ∀ a ∈ L, a⁻¹ ∈ L := by
  intro L a ha
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hfin : Module.Finite F L :=
      Module.Finite.span_of_finite F (Set.finite_range (kummerProd r))
    let mulA : L →ₗ[F] L :=
      { toFun := fun x => ⟨a * x.1, kummer_span_mul_mem f r hr a ha x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (mul_add a x.1 y.1)
        map_smul' := fun c x => Subtype.ext (mul_smul_comm c a x.1) }
    have hinj : Function.Injective mulA := by
      intro x y hxy
      have h1 : a * x.1 = a * y.1 := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel₀ ha0 h1)
    have hsurj : Function.Surjective mulA :=
      LinearMap.surjective_of_injective hinj
    have h1L : (1 : E) ∈ L := by
      have : kummerProd r ∅ = 1 := by simp [kummerProd]
      rw [← this]
      exact Submodule.subset_span ⟨∅, rfl⟩
    obtain ⟨b, hb⟩ := hsurj ⟨1, h1L⟩
    have hab : a * b.1 = 1 := congrArg Subtype.val hb
    have hinv : a⁻¹ = b.1 := by
      apply mul_left_cancel₀ ha0
      rw [mul_inv_cancel₀ ha0, hab]
    rw [hinv]
    exact b.2

private lemma kummer_indep_and_sq {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E] :
    ∀ (m : ℕ) (f : Fin m → F) (r : Fin m → E),
      SquareClassIndep f →
      (∀ i, r i ^ 2 = algebraMap F E (f i)) →
      LinearIndependent F (kummerProd r) ∧
      ∀ x ∈ Submodule.span F (Set.range (kummerProd r)),
        (∃ d : F, x ^ 2 = algebraMap F E d) →
        ∃ (c : F) (S : Finset (Fin m)), x = algebraMap F E c * kummerProd r S := by
  intro m
  induction m with
  | zero =>
    intro f r _ _
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc S
      have hS : S = ∅ := Subsingleton.elim S ∅
      subst hS
      have hsum : ∑ T : Finset (Fin 0), c T • kummerProd r T = c ∅ • (1 : E) := by
        rw [Finset.sum_eq_single ∅]
        · simp [kummerProd]
        · intro T _ hT; exact absurd (Subsingleton.elim T ∅) hT
        · intro h; exact absurd (Finset.mem_univ ∅) h
      rw [hsum, Algebra.smul_def, mul_one] at hc
      exact (algebraMap F E).injective (by rw [map_zero]; exact hc)
    · intro x hx _
      have hspan : Submodule.span F (Set.range (kummerProd r)) =
          Submodule.span F {(1 : E)} := by
        congr 1
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨S, rfl⟩
          have hS : S = ∅ := Subsingleton.elim S ∅
          subst hS; simp [kummerProd]
        · rintro rfl; exact ⟨∅, by simp [kummerProd]⟩
      rw [hspan, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      exact ⟨c, ∅, by simp [kummerProd, Algebra.smul_def]⟩
  | succ m ih =>
    intro f r hsci hr
    let f' : Fin m → F := fun i => f i.castSucc
    let r' : Fin m → E := fun i => r i.castSucc
    have hsci' : SquareClassIndep f' := by
      refine ⟨fun i => hsci.1 i.castSucc, ?_⟩
      intro S hSne hsq
      let S' : Finset (Fin (m + 1)) := S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩
      have hS'ne : S'.Nonempty := hSne.map
      have hprod : ∏ i ∈ S', f i = ∏ i ∈ S, f' i := by
        simp [S', f']
      exact hsci.2 S' hS'ne (hprod.symm ▸ hsq)
    have hr' : ∀ i : Fin m, r' i ^ 2 = algebraMap F E (f' i) := fun i => hr i.castSucc
    obtain ⟨hind', hsq'⟩ := ih f' r' hsci' hr'
    let L' : Submodule F E := Submodule.span F (Set.range (kummerProd r'))
    let rl : E := r (Fin.last m)
    have hrl_not_mem : rl ∉ L' := by
      intro hmem
      obtain ⟨c, S, hEq⟩ := hsq' rl hmem ⟨f (Fin.last m), hr (Fin.last m)⟩
      let S' : Finset (Fin (m + 1)) :=
        insert (Fin.last m) (S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
      have hlast_not : Fin.last m ∉ S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
        simp [Fin.castSucc_ne_last]
      have hsq_eq : algebraMap F E (∏ i ∈ S', f i) =
          algebraMap F E ((c * ∏ i ∈ S, f' i) ^ 2) := by
        have hsqE := congrArg (fun z : E => z ^ 2) hEq
        rw [hr (Fin.last m), mul_pow, ← map_pow] at hsqE
        have hPsq : (kummerProd r' S) ^ 2 = algebraMap F E (∏ i ∈ S, f' i) := by
          dsimp only [kummerProd]
          rw [← Finset.prod_pow, map_prod]
          exact Finset.prod_congr rfl (fun i _ => hr' i)
        rw [hPsq, ← map_mul] at hsqE
        have hprodS' : ∏ i ∈ S', f i = f (Fin.last m) * ∏ i ∈ S, f' i := by
          rw [Finset.prod_insert hlast_not]
          simp [f']
        rw [hprodS', map_mul, hsqE, ← map_mul]
        congr 1; ring
      have hF_eq : ∏ i ∈ S', f i = (c * ∏ i ∈ S, f' i) ^ 2 :=
        (algebraMap F E).injective hsq_eq
      exact hsci.2 S' (Finset.insert_nonempty _ _) ⟨c * ∏ i ∈ S, f' i, by rw [← sq]; exact hF_eq⟩
    have hdecomp : ∀ a ∈ L', ∀ b ∈ L', a + b * rl = 0 → a = 0 ∧ b = 0 := by
      intro a ha b hb hab
      have hb0 : b = 0 := by
        by_contra hbne
        have hrl_eq : rl = -(a * b⁻¹) := by
          apply mul_left_cancel₀ hbne
          have : b * -(a * b⁻¹) = -a := by
            calc b * -(a * b⁻¹) = -a * (b * b⁻¹) := by ring
              _ = -a * 1 := by rw [mul_inv_cancel₀ hbne]
              _ = -a := mul_one _
          rw [this]
          have : b * rl = -a := eq_neg_of_add_eq_zero_right hab
          exact this
        have hmem : rl ∈ L' := by
          rw [hrl_eq]
          exact Submodule.neg_mem L' (kummer_span_mul_mem f' r' hr' a ha b⁻¹
            (kummer_span_inv_mem f' r' hr' b hb))
        exact hrl_not_mem hmem
      subst hb0
      simp only [zero_mul, add_zero] at hab
      exact ⟨hab, rfl⟩
    let splitEquiv : Finset (Fin m) ⊕ Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
      { toFun := fun s => match s with
          | Sum.inl S => S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩
          | Sum.inr S => insert (Fin.last m) (S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
        invFun := fun T =>
          let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ T)
          if Fin.last m ∈ T then Sum.inr S else Sum.inl S
        left_inv := by
          intro s
          cases s with
          | inl S =>
            have hnot : Fin.last m ∉ S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
              simp [Fin.castSucc_ne_last]
            simp only [hnot, ↓reduceIte, Sum.inl.injEq]
            ext i; simp
          | inr S =>
            have hmem : Fin.last m ∈ insert (Fin.last m) (S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) :=
              Finset.mem_insert_self _ _
            simp only [hmem, ↓reduceIte, Sum.inr.injEq]
            ext i; simp [Fin.castSucc_ne_last]
        right_inv := by
          intro T
          by_cases hlast : Fin.last m ∈ T
          · simp only [hlast, ↓reduceIte]
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [hlast]
            · intro j; simp [Fin.castSucc_ne_last]
          · simp only [hlast, ↓reduceIte]
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [hlast, Fin.castSucc_ne_last]
            · intro j; simp }
    have hprod_inl : ∀ S : Finset (Fin m), kummerProd r (splitEquiv (Sum.inl S)) = kummerProd r' S := by
      intro S; simp [kummerProd, splitEquiv, r']
    have hprod_inr : ∀ S : Finset (Fin m),
        kummerProd r (splitEquiv (Sum.inr S)) = kummerProd r' S * rl := by
      intro S
      have hnot : Fin.last m ∉ S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
        simp [Fin.castSucc_ne_last]
      simp [kummerProd, splitEquiv, Finset.prod_insert hnot, r', rl, mul_comm]
    refine ⟨?_, ?_⟩
    · -- Linear independence for `m + 1`
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : ∑ T : Finset (Fin (m + 1)), c T • kummerProd r T =
          (∑ S : Finset (Fin m), c (splitEquiv (Sum.inl S)) • kummerProd r' S) +
          (∑ S : Finset (Fin m), c (splitEquiv (Sum.inr S)) • kummerProd r' S) * rl := by
        rw [← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl (fun S _ => by rw [hprod_inl])
        · exact Finset.sum_congr rfl (fun S _ => by rw [hprod_inr, smul_mul_assoc])
      rw [hsum] at hc
      have haL : (∑ S : Finset (Fin m), c (splitEquiv (Sum.inl S)) • kummerProd r' S) ∈ L' :=
        Submodule.sum_mem L' (fun S _ => Submodule.smul_mem L' _ (Submodule.subset_span ⟨S, rfl⟩))
      have hbL : (∑ S : Finset (Fin m), c (splitEquiv (Sum.inr S)) • kummerProd r' S) ∈ L' :=
        Submodule.sum_mem L' (fun S _ => Submodule.smul_mem L' _ (Submodule.subset_span ⟨S, rfl⟩))
      obtain ⟨ha0, hb0⟩ := hdecomp _ haL _ hbL hc
      have hca := Fintype.linearIndependent_iff.mp hind' _ ha0
      have hcb := Fintype.linearIndependent_iff.mp hind' _ hb0
      intro T
      have hT : splitEquiv (splitEquiv.symm T) = T := splitEquiv.apply_symm_apply T
      rw [← hT]
      cases splitEquiv.symm T with
      | inl S => exact hca S
      | inr S => exact hcb S
    · -- Square characterization for `m + 1`
      intro x hx ⟨d, hxd⟩
      have hx_ab : ∃ a ∈ L', ∃ b ∈ L', x = a + b * rl := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨T, rfl⟩
          have hT : splitEquiv (splitEquiv.symm T) = T := splitEquiv.apply_symm_apply T
          rw [← hT]
          cases splitEquiv.symm T with
          | inl S =>
            rw [hprod_inl]
            exact ⟨kummerProd r' S, Submodule.subset_span ⟨S, rfl⟩, 0, Submodule.zero_mem L', by ring⟩
          | inr S =>
            rw [hprod_inr]
            exact ⟨0, Submodule.zero_mem L', kummerProd r' S, Submodule.subset_span ⟨S, rfl⟩, by ring⟩
        · exact ⟨0, Submodule.zero_mem L', 0, Submodule.zero_mem L', by ring⟩
        · rintro _ _ _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
          exact ⟨a1 + a2, Submodule.add_mem L' ha1 ha2, b1 + b2, Submodule.add_mem L' hb1 hb2, by ring⟩
        · rintro c _ _ ⟨a1, ha1, b1, hb1, rfl⟩
          exact ⟨c • a1, Submodule.smul_mem L' c ha1, c • b1, Submodule.smul_mem L' c hb1,
            by rw [smul_add, smul_mul_assoc]⟩
      rcases hx_ab with ⟨a, ha, b, hb, rfl⟩
      have hsq_exp : (a ^ 2 + b ^ 2 * algebraMap F E (f (Fin.last m)) - algebraMap F E d) +
          (2 * a * b) * rl = 0 := by
        have h1 : (a + b * rl) ^ 2 - algebraMap F E d = 0 := sub_eq_zero.mpr hxd
        have h2 : (a + b * rl) ^ 2 = a ^ 2 + b ^ 2 * rl ^ 2 + (2 * a * b) * rl := by ring
        rw [h2, hr (Fin.last m)] at h1
        rw [← h1]; ring
      have h1L : (1 : E) ∈ L' := by
        have : kummerProd r' ∅ = 1 := by simp [kummerProd]
        rw [← this]; exact Submodule.subset_span ⟨∅, rfl⟩
      have hscalarL : ∀ c : F, algebraMap F E c ∈ L' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem L' c h1L
      have hA_mem : a ^ 2 + b ^ 2 * algebraMap F E (f (Fin.last m)) - algebraMap F E d ∈ L' := by
        have ha2 : a ^ 2 ∈ L' := by rw [sq]; exact kummer_span_mul_mem f' r' hr' a ha a ha
        have hb2 : b ^ 2 ∈ L' := by rw [sq]; exact kummer_span_mul_mem f' r' hr' b hb b hb
        exact Submodule.sub_mem L'
          (Submodule.add_mem L' ha2 (kummer_span_mul_mem f' r' hr' _ hb2 _ (hscalarL _)))
          (hscalarL d)
      have hB_mem : 2 * a * b ∈ L' := by
        have h2a : 2 * a ∈ L' := by
          have : (2 : E) * a = (2 : F) • a := by rw [Algebra.smul_def, map_ofNat]
          rw [this]; exact Submodule.smul_mem L' 2 ha
        exact kummer_span_mul_mem f' r' hr' _ h2a b hb
      have h2ab0 : 2 * a * b = 0 := (hdecomp _ hA_mem _ hB_mem hsq_exp).2
      have h2ne : (2 : E) ≠ 0 := by
        have : (2 : E) = algebraMap F E 2 := (map_ofNat (algebraMap F E) 2).symm
        rw [this]
        intro h0
        have h2F : (2 : F) = 0 := (algebraMap F E).injective (by rw [map_zero]; exact h0)
        exact two_ne_zero h2F
      have hab0 : a * b = 0 := by
        have : (2 : E) * (a * b) = 0 := by rw [← mul_assoc]; exact h2ab0
        exact (mul_eq_zero.mp this).resolve_left h2ne
      rcases mul_eq_zero.mp hab0 with rfl | rfl
      · -- `a = 0`
        simp only [zero_add] at hxd ⊢
        have hfl_ne : f (Fin.last m) ≠ 0 := hsci.1 (Fin.last m)
        have hb2 : b ^ 2 = algebraMap F E (d / f (Fin.last m)) := by
          rw [mul_pow, hr (Fin.last m)] at hxd
          rw [map_div₀]
          have hflE : algebraMap F E (f (Fin.last m)) ≠ 0 :=
            fun h0 => hfl_ne ((algebraMap F E).injective (by rw [map_zero]; exact h0))
          exact eq_div_of_mul_eq hflE hxd
        obtain ⟨c, S, hb_eq⟩ := hsq' b hb ⟨d / f (Fin.last m), hb2⟩
        refine ⟨c, splitEquiv (Sum.inr S), ?_⟩
        rw [hprod_inr, hb_eq, mul_assoc]
      · -- `b = 0`
        simp only [zero_mul, add_zero] at hxd ⊢
        obtain ⟨c, S, ha_eq⟩ := hsq' a ha ⟨d, hxd⟩
        refine ⟨c, splitEquiv (Sum.inl S), ?_⟩
        rw [hprod_inl, ha_eq]

/-! ### Declaration 11: Elliptic Curve `E`, Conic Parity, Kummer Bound, and Shift Engine -/

/-- Appendix B (Elliptic curve `E : y^2 = x^3 + x + 1`, discrete-valuation conic parity
obstruction, Kummer `2^{D+1} > D` square-class degree bound, and finite exceptional-set
elimination `q₀ m + h`). -/
theorem elliptic_curve_conic_valuation_and_shift_engine :
    (ellipticDiscE = -496 ∧
     ellipticDiscE ≠ 0 ∧
     ellipticJInvE = 6912 / 31 ∧
     (∀ z : ℤ, (z : ℚ) ≠ ellipticJInvE) ∧
     ellipticOnE (0, 1) ∧
     ellipticDoubleE (0, 1) = (1 / 4, -9 / 8) ∧
     ellipticOnE (ellipticDoubleE (0, 1)) ∧
     (∀ z : ℤ, (z : ℚ) ≠ (ellipticDoubleE (0, 1)).1)) ∧
    (∀ {F κ : Type u} [Field F] [Field κ] (V : AdditiveDiscreteVal F κ)
      (u x Y Z : F),
      V.val u = (0 : ℤ) → V.val x = (1 : ℤ) → u * Y ^ 2 + x * Z ^ 2 = 1 →
      V.val Y = (0 : ℤ) ∧ (0 : WithTop ℤ) ≤ V.val Z ∧ IsSquare (V.res u)) ∧
    (∀ {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
      (D : ℕ) (f : Fin (D + 1) → F),
      Module.Finite F E → Module.finrank F E ≤ D →
      SquareClassIndep f →
      ¬ ∀ i : Fin (D + 1), IsSquare (algebraMap F E (f i))) ∧
    (∀ B : Finset ℤ, ∃ (h : ℤ) (q₀ : ℕ),
      h ≠ 0 ∧ 0 < q₀ ∧ h ∉ B ∧
      (∀ m : ℤ, (q₀ : ℤ) * m + h ∉ B) ∧
      (∀ m n r : ℤ, (q₀ : ℤ) * n + h * r = ((q₀ : ℤ) * m + h) * r ↔ n = m * r)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Explicit arithmetic on `E : y^2 = x^3 + x + 1`
    have hdisc : ellipticDiscE = -496 := by norm_num [ellipticDiscE]
    have hj : ellipticJInvE = 6912 / 31 := by norm_num [ellipticJInvE, ellipticDiscE]
    have h2T : ellipticDoubleE (0, 1) = (1 / 4, -9 / 8) := by
      ext <;> norm_num [ellipticDoubleE]
    refine ⟨hdisc, by rw [hdisc]; norm_num, hj, ?_, ?_, h2T, ?_, ?_⟩
    · intro z hz
      rw [hj] at hz
      have h1 : (z : ℚ) * 31 = 6912 := by linarith
      have h2 : z * 31 = 6912 := by exact_mod_cast h1
      omega
    · norm_num [ellipticOnE, ellipticPolyE]
    · rw [h2T]; norm_num [ellipticOnE, ellipticPolyE]
    · intro z hz
      rw [h2T] at hz
      have h1 : (z : ℚ) * 4 = 1 := by linarith
      have h2 : z * 4 = 1 := by exact_mod_cast h1
      omega
  · -- Part 2: Discrete-valuation conic parity obstruction
    intro F κ _ _ V u x Y Z hvu hvx heq
    have hvuY : V.val (u * Y ^ 2) = V.val Y + V.val Y := by
      rw [V.val_mul, sq, V.val_mul, hvu, WithTop.coe_zero, zero_add]
    have hvxZ : V.val (x * Z ^ 2) = (1 : ℤ) + (V.val Z + V.val Z) := by
      rw [V.val_mul, sq, V.val_mul, hvx]
    have hne : V.val (u * Y ^ 2) ≠ V.val (x * Z ^ 2) := by
      intro hsame
      cases hY : V.val Y with
      | top =>
        cases hZ : V.val Z with
        | top =>
          have hY0 : Y = 0 := (V.val_eq_top_iff Y).mp hY
          have hZ0 : Z = 0 := (V.val_eq_top_iff Z).mp hZ
          rw [hY0, hZ0] at heq
          simp at heq
        | coe b =>
          rw [hY] at hvuY
          rw [hZ] at hvxZ
          rw [hvuY, hvxZ] at hsame
          norm_cast at hsame
      | coe a =>
        cases hZ : V.val Z with
        | top =>
          rw [hY] at hvuY
          rw [hZ] at hvxZ
          rw [hvuY, hvxZ] at hsame
          exact absurd hsame (by simp)
        | coe b =>
          rw [hY] at hvuY
          rw [hZ] at hvxZ
          rw [hvuY, hvxZ] at hsame
          have hInt : a + a = 1 + (b + b) := by exact_mod_cast hsame
          omega
    have hsum_val : V.val (u * Y ^ 2 + x * Z ^ 2) = 0 := by
      rw [heq]; exact V.val_one
    have hlt_xZ : V.val (u * Y ^ 2) < V.val (x * Z ^ 2) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso
        have h1 := val_add_eq_left_of_lt V hgt
        rw [add_comm, hsum_val] at h1
        cases hZ : V.val Z with
        | top =>
          rw [hZ] at hvxZ
          rw [hvxZ] at h1
          exact absurd h1 (by simp)
        | coe b =>
          rw [hZ] at hvxZ
          rw [hvxZ] at h1
          have hInt : (0 : ℤ) = 1 + (b + b) := by exact_mod_cast h1
          omega
    have hv_uY0 : V.val (u * Y ^ 2) = 0 := by
      rw [← val_add_eq_left_of_lt V hlt_xZ, hsum_val]
    have hvY0 : V.val Y = (0 : ℤ) := by
      cases hY : V.val Y with
      | top =>
        rw [hY] at hvuY
        rw [hvuY] at hv_uY0
        exact absurd hv_uY0 (by simp)
      | coe a =>
        rw [hY] at hvuY
        rw [hvuY] at hv_uY0
        have ha : a + a = 0 := by exact_mod_cast hv_uY0
        have ha0 : a = 0 := by omega
        subst ha0; rfl
    have hvZ0 : (0 : WithTop ℤ) ≤ V.val Z := by
      cases hZ : V.val Z with
      | top => exact le_top
      | coe b =>
        rw [hZ] at hvxZ
        rw [hv_uY0, hvxZ] at hlt_xZ
        have hb : (0 : ℤ) < 1 + (b + b) := by exact_mod_cast hlt_xZ
        have hb0 : (0 : ℤ) ≤ b := by omega
        exact_mod_cast hb0
    have hvxZ_pos : (0 : WithTop ℤ) < V.val (x * Z ^ 2) := by
      rw [← hv_uY0]; exact hlt_xZ
    have hres_eq : V.res u * (V.res Y) ^ 2 = 1 := by
      have h1 : V.res (u * Y ^ 2 + x * Z ^ 2) = V.res 1 := congrArg V.res heq
      have hvuY_ge : (0 : WithTop ℤ) ≤ V.val (u * Y ^ 2) := by rw [hv_uY0]
      have hvu_ge : (0 : WithTop ℤ) ≤ V.val u := by rw [hvu]; exact le_refl _
      have hvY_ge : (0 : WithTop ℤ) ≤ V.val Y := by rw [hvY0]; exact le_refl _
      have hvY2_ge : (0 : WithTop ℤ) ≤ V.val (Y ^ 2) := by
        rw [sq, V.val_mul, hvY0]; exact le_refl _
      rw [V.res_one, V.res_add _ _ hvuY_ge (le_of_lt hvxZ_pos),
        V.res_eq_zero_of_pos _ hvxZ_pos, add_zero] at h1
      rw [V.res_mul u (Y ^ 2) hvu_ge hvY2_ge, sq, V.res_mul Y Y hvY_ge hvY_ge, ← sq] at h1
      exact h1
    have hresY_ne : V.res Y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), mul_zero] at hres_eq
      exact zero_ne_one hres_eq
    have hsq : IsSquare (V.res u) := by
      refine ⟨(V.res Y)⁻¹, ?_⟩
      apply mul_right_cancel₀ (pow_ne_zero 2 hresY_ne)
      calc V.res u * (V.res Y) ^ 2 = 1 := hres_eq
        _ = (V.res Y)⁻¹ * (V.res Y)⁻¹ * (V.res Y) ^ 2 := by field_simp [hresY_ne]
    exact ⟨hvY0, hvZ0, hsq⟩
  · -- Part 3: Kummer `2^{D+1} > D` square-class degree obstruction
    intro F E _ _ _ _ D f hfin hrank hsci hall
    choose r hr using hall
    have hr_sq : ∀ i : Fin (D + 1), r i ^ 2 = algebraMap F E (f i) := fun i => by
      rw [sq, (hr i).symm]
    have hind : LinearIndependent F (kummerProd r) :=
      (kummer_indep_and_sq (D + 1) f r hsci hr_sq).1
    have hcard : Fintype.card (Finset (Fin (D + 1))) ≤ Module.finrank F E :=
      hind.fintype_card_le_finrank
    rw [Fintype.card_finset, Fintype.card_fin] at hcard
    have hlt : D < 2 ^ (D + 1) := by
      have h1 : D < 2 ^ D := Nat.lt_two_pow_self
      have h2 : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ D)
      omega
    omega
  · -- Part 4: Finite exceptional-set elimination via `q₀ * m + h`
    intro B
    let M : ℕ := B.sup Int.natAbs
    let h : ℤ := (M : ℤ) + 1
    let q₀ : ℕ := 2 * M + 2
    have hbound : ∀ b ∈ B, |b| ≤ (M : ℤ) := by
      intro b hb
      have h1 : b.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hb
      have h2 : |b| = (b.natAbs : ℤ) := Int.abs_eq_natAbs b
      rw [h2]
      exact_mod_cast h1
    refine ⟨h, q₀, by omega, by omega, ?_, ?_, ?_⟩
    · intro hh
      have := hbound h hh
      have h1 : (M : ℤ) + 1 ≤ |h| := by
        dsimp only [h]
        rw [abs_of_nonneg (by omega)]
      omega
    · intro m hm
      have hle := hbound ((q₀ : ℤ) * m + h) hm
      have hge : (M : ℤ) + 1 ≤ |(q₀ : ℤ) * m + h| := by
        rcases lt_trichotomy m 0 with hneg | rfl | hpos
        · have h1 : (q₀ : ℤ) * m + h ≤ -((M : ℤ) + 1) := by
            have hm1 : m ≤ -1 := by omega
            have hq : (q₀ : ℤ) = 2 * (M : ℤ) + 2 := by dsimp only [q₀]; omega
            dsimp only [h]
            nlinarith
          rw [abs_of_neg (by omega)]
          omega
        · simp only [mul_zero, zero_add]
          dsimp only [h]
          rw [abs_of_nonneg (by omega)]
        · have h1 : (M : ℤ) + 1 ≤ (q₀ : ℤ) * m + h := by
            have hm1 : 1 ≤ m := by omega
            have hq : (q₀ : ℤ) = 2 * (M : ℤ) + 2 := by dsimp only [q₀]; omega
            dsimp only [h]
            nlinarith
          rw [abs_of_nonneg (by omega)]
          omega
      omega
    · intro m n r
      constructor
      · intro heq
        have h1 : (q₀ : ℤ) * n = (q₀ : ℤ) * (m * r) := by linarith
        exact mul_left_cancel₀ (by omega : (q₀ : ℤ) ≠ 0) h1
      · intro heq
        rw [heq]; ring

end PeriodFieldH10

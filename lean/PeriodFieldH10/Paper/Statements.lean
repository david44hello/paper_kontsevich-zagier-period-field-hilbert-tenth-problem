/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core
public import PeriodFieldH10.Defs.Inputs
public import PeriodFieldH10.Laurent.PellForward
public import PeriodFieldH10.Laurent.WidthAndNonsquare
public import PeriodFieldH10.Laurent.Chebyshev
public import PeriodFieldH10.Laurent.TwoPellConverse
public import PeriodFieldH10.Laurent.ThresholdsAndEncoding
public import PeriodFieldH10.PureTrans.HodgeAndConcat
public import PeriodFieldH10.CM.Slicing
public import PeriodFieldH10.CM.HalfFactorial
public import PeriodFieldH10.FieldH10.TransferAndSpec
public import PeriodFieldH10.FieldH10.EllipticConicEngine
public import PeriodFieldH10.Paper.NonVacuity

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Headline Theorems 1.1--1.5 for Kontsevich--Zagier Period Field Structure and Hilbert's Tenth Problem

Assembles all five headline theorems of the paper from the eleven unconditional pure-Mathlib
engines and the explicit non-vacuous external-input interfaces in `PeriodFieldH10.Defs.Inputs`:
1. `thm_1_1_pure_transcendence_hodge_jumps_and_mixed_tate` (Theorems 1.1, 3.3, 3.4)
2. `thm_1_2_poly_models_localized_units_and_cm_factorization` (Theorems 1.2, 4.1, 4.3, Cor. 4.2)
3. `thm_1_3_uniform_single_fold_laurent_curves_and_fg_domains` (Theorems 1.3, 5.1, 5.2, Cor. 5.3)
4. `thm_1_4_sharp_period_ring_dichotomy_and_adjunctions` (Theorems 1.4, 6.1, App. A Thm. A.1)
5. `thm_1_5_ae_undecidability_and_field_h10` (Theorems 1.5, 6.2, 6.3, App. B Thm. B.1)
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open scoped BigOperators Cardinal

/-! ### Helper Lemmas for Theorem 1.1 -/

/-- If `IsPureTransBasis (⊥ : IntermediateField k F) B`, then `IsPureTransBasis k B`. -/
private lemma isPureTransBasis_of_bot {k F : Type u} [Field k] [Field F] [Algebra k F]
    {B : Set F} (h : IsPureTransBasis (⊥ : IntermediateField k F) B) :
    IsPureTransBasis k B := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    rw [algebraicIndependent_iff] at h1 ⊢
    intro P hP
    let ι : k →+* (⊥ : IntermediateField k F) := algebraMap k (⊥ : IntermediateField k F)
    have hmap : MvPolynomial.aeval ((↑) : B → F) (MvPolynomial.map ι P) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hP
    exact MvPolynomial.map_injective ι ι.injective ((h1 _ hmap).trans (map_zero _).symm)
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin (⊥ : IntermediateField k F) B := h.2.symm ▸ trivial
    let K0 : IntermediateField (⊥ : IntermediateField k F) F :=
      { carrier := (IntermediateField.adjoin k B : Set F)
        mul_mem' := fun ha hb => (IntermediateField.adjoin k B).mul_mem ha hb
        one_mem' := (IntermediateField.adjoin k B).one_mem
        add_mem' := fun ha hb => (IntermediateField.adjoin k B).add_mem ha hb
        zero_mem' := (IntermediateField.adjoin k B).zero_mem
        inv_mem' := fun _ ha => (IntermediateField.adjoin k B).inv_mem ha
        algebraMap_mem' := fun a => by
          rcases IntermediateField.mem_bot.mp a.2 with ⟨c, hc⟩
          change (a : F) ∈ IntermediateField.adjoin k B
          rw [← hc]
          exact (IntermediateField.adjoin k B).algebraMap_mem c }
    have hsub : IntermediateField.adjoin (⊥ : IntermediateField k F) B ≤ K0 := by
      rw [IntermediateField.adjoin_le_iff]
      intro b hb
      exact IntermediateField.subset_adjoin k B hb
    exact hsub hx

/-- If `IsPureTransBasis K B` and for every `n : ℕ` there is an algebraically independent
`n`-tuple in `F` over `K`, then `B` is infinite. -/
private lemma infinite_of_pureTransBasis_and_unbounded_indep
    {K F : Type u} [Field K] [Field F] [Algebra K F] {B : Set F}
    (hB : IsPureTransBasis K B)
    (hunb : ∀ n : ℕ, ∃ f : Fin n → F, AlgebraicIndependent K f) :
    B.Infinite := by
  intro hfin
  have : Fintype B := hfin.fintype
  have hB_tb : IsTranscendenceBasis K ((↑) : B → F) := by
    rw [hB.1.isTranscendenceBasis_iff_isAlgebraic]
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin K B := hB.2.symm ▸ trivial
    let Kalg : IntermediateField K F :=
      { carrier := {z : F | IsAlgebraic (Algebra.adjoin K B) z}
        mul_mem' := fun ha hb => ha.mul hb
        one_mem' := isAlgebraic_one
        add_mem' := fun ha hb => ha.add hb
        zero_mem' := isAlgebraic_zero
        inv_mem' := fun _ ha => ha.inv
        algebraMap_mem' := fun c => isAlgebraic_algebraMap (⟨algebraMap K F c,
          Subalgebra.algebraMap_mem _ c⟩ : Algebra.adjoin K B) }
    have hle : IntermediateField.adjoin K B ≤ Kalg := by
      rw [IntermediateField.adjoin_le_iff]
      intro b hb
      exact isAlgebraic_algebraMap (⟨b, Algebra.subset_adjoin hb⟩ : Algebra.adjoin K B)
    have hmem : IsAlgebraic (Algebra.adjoin K B) x := hle hx
    rwa [Subtype.range_coe]
  rcases hunb (Fintype.card B + 1) with ⟨f, hf⟩
  have hf_inj : Function.Injective f := hf.injective
  have hrange_ind : AlgebraicIndependent K ((↑) : Set.range f → F) := by
    let e : Fin (Fintype.card B + 1) ≃ Set.range f := Equiv.ofInjective f hf_inj
    exact (algebraicIndependent_equiv e).mp hf
  rcases exists_isTranscendenceBasis_superset (R := K) (A := F) hrange_ind with ⟨T, hsub, hT⟩
  have hcard_eq : #B = #T := by
    rw [hB_tb.cardinalMk_eq_trdeg, hT.cardinalMk_eq_trdeg]
  let emb : Fin (Fintype.card B + 1) → T := fun i => ⟨f i, hsub ⟨i, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun i j h => hf_inj (congrArg Subtype.val h)
  have hle : Cardinal.lift.{u} #(Fin (Fintype.card B + 1)) ≤ #T := by
    have h1 := Cardinal.mk_le_of_injective (f := fun i : ULift.{u} (Fin (Fintype.card B + 1)) => emb i.down)
      (fun x y h => by cases x; cases y; exact congrArg ULift.up (hemb_inj h))
    simpa [Cardinal.mk_uLift] using h1
  rw [← hcard_eq, Cardinal.mk_fin, Cardinal.mk_fintype B, Cardinal.lift_natCast] at hle
  have hnat : Fintype.card B + 1 ≤ Fintype.card B := by exact_mod_cast hle
  omega

/-- Existence of `n` distinct primes as a `Finset ℕ`. -/
private lemma exists_finset_primes (n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧ ∀ p ∈ S, Nat.Prime p := by
  induction n with
  | zero => exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | succ k ih =>
    rcases ih with ⟨S, hcard, hprimes⟩
    rcases Nat.exists_infinite_primes (S.sup id + 1) with ⟨p, hpge, hpprime⟩
    have hpnot : p ∉ S := fun hmem => by
      have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hpnot, hcard], fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact hpprime
    · exact hprimes q hqS

/-- Congruence of `IsPureTransBasis` along an equality of intermediate fields. -/
private lemma isPureTransBasis_congr {k F : Type u} [Field k] [Field F] [Algebra k F]
    {K₁ K₂ : IntermediateField k F} (h : K₁ = K₂) {B : Set F} :
    IsPureTransBasis K₁ B → IsPureTransBasis K₂ B := by
  subst h; exact id

/-- Bundled finite relatively algebraically closed jump above a stage `V`. -/
private structure StageJump (I : PureTransInputs.{u}) (V : I.Stage) where
  W₀ : I.Stage
  Kstar : IntermediateField (I.stageField V) I.F
  le_stage : Kstar.restrictScalars I.k ≤ I.stageField W₀
  relAlgClosed : IsRelAlgClosed (Kstar.restrictScalars I.k)
  finite : Module.Finite (I.stageField V) Kstar
  finrank_dvd : Module.finrank (I.stageField V) Kstar ∣ I.hodgeIndex V

/-- Core stabilization helper for `PureTransInputs`. -/
private noncomputable def stageJump (I : PureTransInputs.{u}) (V : I.Stage) : StageJump I V := by
  let Idx := {W : I.Stage // I.stageField V ≤ I.stageField W}
  have hstab := hodge_jump_stabilization_and_pure_transcendence_concat.2.1
    (I.stageField V) Idx (fun W => I.stageField W.1) (I.hodgeIndex V) (I.hodgeIndex_pos V)
    (fun W => W.2)
    (fun x => by
      rcases I.stage_exhaust x with ⟨W1, hx⟩
      rcases I.stage_directed V W1 with ⟨W, hVW, hW1W⟩
      exact ⟨⟨W, hVW⟩, hW1W hx⟩)
    (fun W1 W2 => by
      rcases I.stage_directed W1.1 W2.1 with ⟨W, h1, h2⟩
      exact ⟨⟨W, W1.2.trans h1⟩, h1, h2⟩)
    (fun W => I.stage_hodge_jump V W.1 W.2)
  exact Classical.choice (by
    rcases hstab with ⟨W₀, Kstar, hle, hrac, hfin, hdvd⟩
    exact ⟨⟨W₀.1, Kstar, hle, hrac, hfin, hdvd⟩⟩)

/-- Push integrality from `K : IntermediateField L F` with `Module.Finite L K` to any `M ≥ L`. -/
private lemma mem_of_finite_stage_le_relAlgClosed {k F : Type u} [Field k] [Field F] [Algebra k F]
    {L M : IntermediateField k F} (K : IntermediateField L F)
    (hfin : Module.Finite L K) (hLM : L ≤ M) (hMrac : IsRelAlgClosed M) :
    K.restrictScalars k ≤ M := by
  intro x hx
  have h1 : IsIntegral L (⟨x, hx⟩ : K) := IsIntegral.of_finite L (⟨x, hx⟩ : K)
  rcases h1 with ⟨f, hf_monic, hfeval⟩
  have hval : ∀ g : Polynomial L,
      (Polynomial.eval₂ (algebraMap L K) (⟨x, hx⟩ : K) g).1 =
      Polynomial.eval₂ (algebraMap L F) x g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add f1 f2 hf1 hf2 =>
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, K.coe_add, hf1, hf2]
    | monomial n c => simp [Polynomial.eval₂_monomial]
  have hx_intL : Polynomial.eval₂ (algebraMap L F) x f = 0 := by
    rw [← hval f, hfeval]; rfl
  let ι : L →+* M := IntermediateField.inclusion hLM
  refine hMrac x ⟨f.map ι, hf_monic.map ι, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hx_intL

/-- If `hodgeIndex V = 1`, then `stageField V` itself is `IsRelAlgClosed` in `I.F`. -/
private lemma stage_relAlgClosed_of_hodgeIndex_one (I : PureTransInputs.{u}) {V : I.Stage}
    (h1 : I.hodgeIndex V = 1) :
    IsRelAlgClosed (I.stageField V) := by
  let J := stageJump I V
  have hdvd : Module.finrank (I.stageField V) J.Kstar ∣ 1 := h1 ▸ J.finrank_dvd
  have hfr : Module.finrank (I.stageField V) J.Kstar = 1 := Nat.dvd_one.mp hdvd
  have hKeq : J.Kstar.restrictScalars I.k = I.stageField V := by
    apply le_antisymm
    · intro x hx
      have htop : J.Kstar = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfr
      have hxbot : x ∈ (⊥ : IntermediateField (I.stageField V) I.F) := htop ▸ hx
      rcases IntermediateField.mem_bot.mp hxbot with ⟨c, hc⟩
      exact hc ▸ c.2
    · intro x hx
      exact J.Kstar.algebraMap_mem ⟨x, hx⟩
  exact hKeq ▸ J.relAlgClosed

/-- Ascending chain of relatively algebraically closed finite-jump stages starting from `(V₀, K₀)`. -/
private lemma exists_countable_pureTransBasis_over_jump (I : PureTransInputs.{u})
    (V₀ W₀ : I.Stage) (K₀ : IntermediateField (I.stageField V₀) I.F)
    (hK₀_le : K₀.restrictScalars I.k ≤ I.stageField W₀)
    (hK₀_rac : IsRelAlgClosed (K₀.restrictScalars I.k))
    (hK₀_fin : Module.Finite (I.stageField V₀) K₀) :
    ∃ B : Set I.F, B.Countable ∧ IsPureTransBasis (K₀.restrictScalars I.k) B := by
  classical
  rcases I.stage_countable_cofinal W₀ with ⟨seq, hseq0, hseq_mono, hseq_top⟩
  let Kseq : ℕ → IntermediateField I.k I.F := fun m =>
    match m with
    | 0 => K₀.restrictScalars I.k
    | n + 1 => (stageJump I (seq (n + 1))).Kstar.restrictScalars I.k
  have hKseq_rac : ∀ m, IsRelAlgClosed (Kseq m) := fun m => by
    cases m with
    | zero => exact hK₀_rac
    | succ n => exact (stageJump I (seq (n + 1))).relAlgClosed
  have hKseq_ge_stage : ∀ n : ℕ, I.stageField (seq (n + 1)) ≤ Kseq (n + 1) := fun n x hx =>
    (stageJump I (seq (n + 1))).Kstar.algebraMap_mem ⟨x, hx⟩
  have hKseq_mono : ∀ m, Kseq m ≤ Kseq (m + 1) := fun m => by
    cases m with
    | zero => exact hK₀_le.trans ((hseq0 ▸ hseq_mono 0).trans (hKseq_ge_stage 0))
    | succ n =>
      exact mem_of_finite_stage_le_relAlgClosed (stageJump I (seq (n + 1))).Kstar
        (stageJump I (seq (n + 1))).finite
        ((hseq_mono (n + 1)).trans (hKseq_ge_stage (n + 1)))
        (hKseq_rac (n + 2))
  have hKseq_top : (⨆ m, Kseq m) = ⊤ := by
    rw [eq_top_iff, ← hseq_top]
    refine iSup_le fun m => ?_
    exact (hseq_mono m).trans ((hKseq_ge_stage m).trans (le_iSup Kseq (m + 1)))
  have hstep : ∀ m : ℕ, ∃ B : Set I.F, B.Countable ∧
      IsStepPureTransBasis (Kseq m) (Kseq (m + 1)) B := fun m => by
    cases m with
    | zero =>
      exact I.conn_kernel_pure_trans V₀ (seq 1) K₀ (stageJump I (seq 1)).Kstar
        hK₀_fin (stageJump I (seq 1)).finite (hKseq_mono 0) (hKseq_rac 0) (hKseq_rac 1)
    | succ n =>
      exact I.conn_kernel_pure_trans (seq (n + 1)) (seq (n + 2))
        (stageJump I (seq (n + 1))).Kstar (stageJump I (seq (n + 2))).Kstar
        (stageJump I (seq (n + 1))).finite (stageJump I (seq (n + 2))).finite
        (hKseq_mono (n + 1)) (hKseq_rac (n + 1)) (hKseq_rac (n + 2))
  let B : ℕ → Set I.F := fun m => Classical.choose (hstep m)
  have hB_cnt : ∀ m, (B m).Countable := fun m => (Classical.choose_spec (hstep m)).1
  have hB_step : ∀ m, IsStepPureTransBasis (Kseq m) (Kseq (m + 1)) (B m) :=
    fun m => (Classical.choose_spec (hstep m)).2
  have hconcat := hodge_jump_stabilization_and_pure_transcendence_concat.2.2.1
    Kseq B hKseq_mono hKseq_top hB_step
  exact ⟨⋃ m, B m, hconcat.2 hB_cnt, hconcat.1⟩

/-- Theorem 1.1 (Theorems 3.3 and 3.4 — Global pure transcendence of `F / k`, uniformly
Hodge-bounded finite algebraic jumps, and relative algebraic closure / nested pure
transcendence over `F_D`). -/
theorem thm_1_1_pure_transcendence_hodge_jumps_and_mixed_tate
    (I : PureTransInputs.{u}) :
    (∃ B : Set I.F, I.piVal ∈ B ∧ I.log2Val ∈ B ∧ B.Countable ∧ B.Infinite ∧
      IsPureTransBasis I.k B) ∧
    (∀ V : I.Stage, ∃ (W₀ : I.Stage) (Kstar : IntermediateField (I.stageField V) I.F),
      (Kstar.restrictScalars I.k) ≤ I.stageField W₀ ∧
      IsRelAlgClosed (Kstar.restrictScalars I.k) ∧
      Module.Finite (I.stageField V) Kstar ∧
      Module.finrank (I.stageField V) Kstar ∣ I.hodgeIndex V ∧
      IsPurelyTranscendental (Kstar.restrictScalars I.k) I.F) ∧
    (∀ M : MTFamilyInputs.{u} I,
      let F_D : IntermediateField I.k I.F := ⨆ i : M.Idx, M.mtField i
      IsRelAlgClosed F_D ∧
      (∀ (n : ℕ) (x : I.F), 2 ≤ n → x ^ n ≠ I.piVal) ∧
      IsPurelyTranscendental I.k F_D ∧
      ∃ B : Set I.F, B.Countable ∧ B.Infinite ∧ IsPureTransBasis F_D B) := by
  classical
  have hPart2 : ∀ V : I.Stage, ∃ (W₀ : I.Stage) (Kstar : IntermediateField (I.stageField V) I.F),
      (Kstar.restrictScalars I.k) ≤ I.stageField W₀ ∧
      IsRelAlgClosed (Kstar.restrictScalars I.k) ∧
      Module.Finite (I.stageField V) Kstar ∧
      Module.finrank (I.stageField V) Kstar ∣ I.hodgeIndex V ∧
      IsPurelyTranscendental (Kstar.restrictScalars I.k) I.F := by
    intro V
    let J := stageJump I V
    rcases exists_countable_pureTransBasis_over_jump I V J.W₀ J.Kstar J.le_stage J.relAlgClosed
        J.finite with ⟨B, _, hB⟩
    exact ⟨J.W₀, J.Kstar, J.le_stage, J.relAlgClosed, J.finite, J.finrank_dvd, ⟨B, hB⟩⟩
  refine ⟨?_, hPart2, ?_⟩
  · -- Part 1: Countable infinite pure transcendence basis of F / k containing π and log 2
    rcases I.base_kummer_stage with ⟨V₀, hV₀_eq, hV₀_h1, hV₀_ind⟩
    have hV₀_rac : IsRelAlgClosed (I.stageField V₀) := stage_relAlgClosed_of_hodgeIndex_one I hV₀_h1
    rcases I.stage_countable_cofinal V₀ with ⟨seq, hseq0, hseq_mono, hseq_top⟩
    let L : ℕ → IntermediateField I.k I.F := fun m =>
      match m with
      | 0 => ⊥
      | 1 => I.stageField V₀
      | n + 2 => (stageJump I (seq (n + 1))).Kstar.restrictScalars I.k
    have hL_rac : ∀ m, 1 ≤ m → IsRelAlgClosed (L m) := by
      intro m hm
      match m with
      | 0 => omega
      | 1 => exact hV₀_rac
      | n + 2 => exact (stageJump I (seq (n + 1))).relAlgClosed
    have hL_ge_stage : ∀ n : ℕ, I.stageField (seq (n + 1)) ≤ L (n + 2) := fun n x hx =>
      (stageJump I (seq (n + 1))).Kstar.algebraMap_mem ⟨x, hx⟩
    have hL_mono : ∀ m, L m ≤ L (m + 1) := by
      intro m
      match m with
      | 0 => exact bot_le
      | 1 => exact (hseq0 ▸ hseq_mono 0).trans (hL_ge_stage 0)
      | n + 2 =>
        exact mem_of_finite_stage_le_relAlgClosed (stageJump I (seq (n + 1))).Kstar
          (stageJump I (seq (n + 1))).finite
          ((hseq_mono (n + 1)).trans (hL_ge_stage (n + 1)))
          (hL_rac (n + 3) (by omega))
    have hL_top : (⨆ m, L m) = ⊤ := by
      rw [eq_top_iff, ← hseq_top]
      refine iSup_le fun m => ?_
      exact (hseq_mono m).trans ((hL_ge_stage m).trans (le_iSup L (m + 2)))
    have hstep0 : IsStepPureTransBasis (L 0) (L 1) ({I.piVal, I.log2Val} : Set I.F) := by
      refine ⟨bot_le, ?_, ?_, ?_⟩
      · change ({I.piVal, I.log2Val} : Set I.F) ⊆ (I.stageField V₀ : Set I.F)
        rw [hV₀_eq]
        exact IntermediateField.subset_adjoin I.k _
      · have hpi_ne : I.piVal ≠ I.log2Val := fun heq => by
          have h1 := hV₀_ind.injective (a₁ := true) (a₂ := false) (by simpa using heq)
          cases h1
        let e : Bool ≃ ({I.piVal, I.log2Val} : Set I.F) :=
          { toFun := fun b => if b then ⟨I.piVal, by simp⟩ else ⟨I.log2Val, by simp⟩
            invFun := fun x => decide (x.1 = I.piVal)
            left_inv := fun b => by cases b <;> simp [Ne.symm hpi_ne]
            right_inv := fun ⟨x, hx⟩ => by
              rcases hx with rfl | rfl <;> simp [Ne.symm hpi_ne] }
        have hind_k : AlgebraicIndependent I.k ((↑) : ({I.piVal, I.log2Val} : Set I.F) → I.F) := by
          have hcomp : ((↑) : ({I.piVal, I.log2Val} : Set I.F) → I.F) ∘ e =
              fun b : Bool => if b then I.piVal else I.log2Val := by
            funext b; cases b <;> rfl
          exact (algebraicIndependent_equiv (R := I.k) e).mp (hcomp.symm ▸ hV₀_ind)
        -- Transfer from I.k to (⊥ : IntermediateField I.k I.F)
        let ebotFun : (⊥ : IntermediateField I.k I.F) → I.k :=
          fun c => Classical.choose (IntermediateField.mem_bot.mp c.2)
        have hebot_spec : ∀ c : (⊥ : IntermediateField I.k I.F), algebraMap I.k I.F (ebotFun c) = c.1 :=
          fun c => Classical.choose_spec (IntermediateField.mem_bot.mp c.2)
        let ebot : (⊥ : IntermediateField I.k I.F) →+* I.k :=
          { toFun := ebotFun
            map_one' := (algebraMap I.k I.F).injective (by rw [hebot_spec, map_one]; rfl)
            map_mul' := fun a b => (algebraMap I.k I.F).injective (by
              rw [hebot_spec, map_mul, hebot_spec, hebot_spec]; rfl)
            map_zero' := (algebraMap I.k I.F).injective (by rw [hebot_spec, map_zero]; rfl)
            map_add' := fun a b => (algebraMap I.k I.F).injective (by
              rw [hebot_spec, map_add, hebot_spec, hebot_spec]; rfl) }
        rw [algebraicIndependent_iff] at hind_k ⊢
        intro P hP
        have hcomm : ∀ Q : MvPolynomial ({I.piVal, I.log2Val} : Set I.F) (⊥ : IntermediateField I.k I.F),
            MvPolynomial.aeval ((↑) : ({I.piVal, I.log2Val} : Set I.F) → I.F) (MvPolynomial.map ebot Q) =
            MvPolynomial.aeval ((↑) : ({I.piVal, I.log2Val} : Set I.F) → I.F) Q := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C c =>
            simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
            exact hebot_spec c
          | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
          | mul_X f x hf => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hf]
        have hmap : MvPolynomial.aeval ((↑) : ({I.piVal, I.log2Val} : Set I.F) → I.F)
            (MvPolynomial.map ebot P) = 0 := by
          rw [hcomm, hP]
        exact MvPolynomial.map_injective ebot ebot.injective ((hind_k _ hmap).trans (map_zero _).symm)
      · change IntermediateField.adjoin I.k (((⊥ : IntermediateField I.k I.F) : Set I.F) ∪
            {I.piVal, I.log2Val}) = I.stageField V₀
        rw [hV₀_eq]
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · rcases IntermediateField.mem_bot.mp hx with ⟨c, rfl⟩
            exact (IntermediateField.adjoin I.k _).algebraMap_mem c
          · exact IntermediateField.subset_adjoin I.k _ hx
        · exact IntermediateField.adjoin.mono I.k _ _ Set.subset_union_right
    have hstep_hi : ∀ m : ℕ, ∃ B : Set I.F, B.Countable ∧
        IsStepPureTransBasis (L (m + 1)) (L (m + 2)) B := by
      intro m
      match m with
      | 0 =>
        have hbot : (⊥ : IntermediateField (I.stageField V₀) I.F).restrictScalars I.k = L 1 := by
          ext x; simp [L]
        have h := I.conn_kernel_pure_trans V₀ (seq 1) ⊥ (stageJump I (seq 1)).Kstar
          inferInstance (stageJump I (seq 1)).finite
          (by rw [hbot]; exact hL_mono 1)
          (by rw [hbot]; exact hL_rac 1 le_rfl)
          (hL_rac 2 (by omega))
        simpa [hbot] using h
      | n + 1 =>
        exact I.conn_kernel_pure_trans (seq (n + 1)) (seq (n + 2))
          (stageJump I (seq (n + 1))).Kstar (stageJump I (seq (n + 2))).Kstar
          (stageJump I (seq (n + 1))).finite (stageJump I (seq (n + 2))).finite
          (hL_mono (n + 2)) (hL_rac (n + 2) (by omega)) (hL_rac (n + 3) (by omega))
    let Bseq : ℕ → Set I.F := fun m =>
      match m with
      | 0 => {I.piVal, I.log2Val}
      | n + 1 => Classical.choose (hstep_hi n)
    have hBseq_cnt : ∀ m, (Bseq m).Countable := by
      intro m
      cases m with
      | zero => exact (Set.countable_singleton _).insert _
      | succ n => exact (Classical.choose_spec (hstep_hi n)).1
    have hBseq_step : ∀ m, IsStepPureTransBasis (L m) (L (m + 1)) (Bseq m) := by
      intro m
      cases m with
      | zero => exact hstep0
      | succ n => exact (Classical.choose_spec (hstep_hi n)).2
    have hconcat := hodge_jump_stabilization_and_pure_transcendence_concat.2.2.1
      L Bseq hL_mono hL_top hBseq_step
    have hB_pt : IsPureTransBasis I.k (⋃ m, Bseq m) := isPureTransBasis_of_bot hconcat.1
    have hB_inf : (⋃ m, Bseq m).Infinite := by
      refine infinite_of_pureTransBasis_and_unbounded_indep hB_pt fun n => ?_
      rcases exists_finset_primes n with ⟨S, hcard, hprimes⟩
      have hind := I.kummer_primes_indep S hprimes
      let e : Fin n → Option S :=
        fun i => some ((Fintype.equivFin S).symm (i.cast (by rw [Fintype.card_coe, hcard])))
      have he : Function.Injective e := fun i j h => by
        have h1 := Option.some.inj h
        have h2 := (Fintype.equivFin S).symm.injective h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      exact ⟨_, hind.comp e he⟩
    refine ⟨⋃ m, Bseq m, ?_, ?_, hconcat.2 hBseq_cnt, hB_inf, hB_pt⟩
    · exact Set.mem_iUnion.mpr ⟨0, by simp [Bseq]⟩
    · exact Set.mem_iUnion.mpr ⟨0, by simp [Bseq]⟩
  · -- Part 3: MTFamilyInputs
    intro M
    dsimp only
    set F_D : IntermediateField I.k I.F := ⨆ i : M.Idx, M.mtField i
    have hmt_rac : ∀ i : M.Idx, IsRelAlgClosed (M.mtField i) := by
      intro i
      rcases M.mt_stage_hodge_one i with ⟨V, hVeq, hVh1⟩
      exact hVeq ▸ stage_relAlgClosed_of_hodgeIndex_one I hVh1
    have hFD_mem : ∀ x : I.F, x ∈ F_D ↔ ∃ i : M.Idx, x ∈ M.mtField i := by
      intro x
      constructor
      · intro hx
        let U : IntermediateField I.k I.F :=
          { carrier := {y : I.F | ∃ i : M.Idx, y ∈ M.mtField i}
            mul_mem' := by
              rintro a b ⟨i, hi⟩ ⟨j, hj⟩
              rcases M.mt_directed i j with ⟨l, hil, hjl⟩
              exact ⟨l, (M.mtField l).mul_mem (hil hi) (hjl hj)⟩
            one_mem' := by
              rcases M.instNonemptyIdx with ⟨i⟩
              exact ⟨i, (M.mtField i).one_mem⟩
            add_mem' := by
              rintro a b ⟨i, hi⟩ ⟨j, hj⟩
              rcases M.mt_directed i j with ⟨l, hil, hjl⟩
              exact ⟨l, (M.mtField l).add_mem (hil hi) (hjl hj)⟩
            zero_mem' := by
              rcases M.instNonemptyIdx with ⟨i⟩
              exact ⟨i, (M.mtField i).zero_mem⟩
            inv_mem' := by
              rintro a ⟨i, hi⟩
              exact ⟨i, (M.mtField i).inv_mem hi⟩
            algebraMap_mem' := fun c => by
              rcases M.instNonemptyIdx with ⟨i⟩
              exact ⟨i, (M.mtField i).algebraMap_mem c⟩ }
        have hle : F_D ≤ U := iSup_le fun i y hy => ⟨i, hy⟩
        exact hle hx
      · rintro ⟨i, hi⟩
        exact le_iSup M.mtField i hi
    have hFD_finset : ∀ (s : Finset F_D), ∃ i : M.Idx, ∀ c ∈ s, c.1 ∈ M.mtField i := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rcases M.instNonemptyIdx with ⟨i⟩
        exact ⟨i, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      | insert a s ha ih =>
        rcases ih with ⟨i, hi⟩
        rcases (hFD_mem a.1).mp a.2 with ⟨j, hj⟩
        rcases M.mt_directed i j with ⟨l, hil, hjl⟩
        refine ⟨l, fun c hc => ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact hjl hj
        · exact hil (hi c hcs)
    -- 3(a): IsRelAlgClosed F_D
    have hFD_rac : IsRelAlgClosed F_D := by
      intro x ⟨f, hf_monic, hfeval⟩
      rcases hFD_finset (f.support.image f.coeff) with ⟨i, hi⟩
      let f_i : Polynomial (M.mtField i) := Polynomial.ofFinsupp
        ⟨f.support, fun n => if h : n ∈ f.support then
            ⟨(f.coeff n).1, hi (f.coeff n) (Finset.mem_image_of_mem _ h)⟩ else 0, by
          intro n
          constructor
          · intro hn h0
            simp only [hn, ↓reduceDIte] at h0
            exact Polynomial.mem_support_iff.mp hn
              (Subtype.ext (congrArg (Subtype.val : M.mtField i → I.F) h0))
          · intro hne
            by_contra hnot
            simp only [hnot, ↓reduceDIte] at hne
            exact hne rfl⟩
      have hf_i_coeff : ∀ n, (f_i.coeff n).1 = (f.coeff n).1 := by
        intro n
        change (if h : n ∈ f.support then _ else (0 : M.mtField i)).1 = (f.coeff n).1
        split_ifs with h
        · rfl
        · simp [Polynomial.notMem_support_iff.mp h]
      have hf_i_deg : f_i.natDegree = f.natDegree := by
        apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => Subtype.ext ?_
          rw [hf_i_coeff]
          have h0 : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hn
          simp [h0]
        · intro h0
          have h1 := congrArg Subtype.val h0
          rw [hf_i_coeff, hf_monic.coeff_natDegree] at h1
          simp at h1
      have hf_i_monic : f_i.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_i_deg]
        apply Subtype.ext
        rw [hf_i_coeff, hf_monic.coeff_natDegree]
        rfl
      have hfeval_i : Polynomial.eval₂ (algebraMap (M.mtField i) I.F) x f_i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range, hf_i_deg]
        rw [Polynomial.eval₂_eq_sum_range] at hfeval
        convert hfeval using 1
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 1
        exact hf_i_coeff n
      exact le_iSup M.mtField i (hmt_rac i x ⟨f_i, hf_i_monic, hfeval_i⟩)
    -- 3(b): π^{1/n} ∉ F
    have hpi_no_root : ∀ (n : ℕ) (x : I.F), 2 ≤ n → x ^ n ≠ I.piVal := by
      rcases I.base_kummer_stage with ⟨_, _, _, hV₀_ind⟩
      rcases I.pi_stage with ⟨Vpi, hVpi_eq, hVpi_h1⟩
      have hpi_trans : ¬ IsAlgebraic I.k I.piVal := by
        intro halg
        rcases halg with ⟨p, hp0, hpeval⟩
        let P : MvPolynomial Bool I.k := Polynomial.aeval (MvPolynomial.X true) p
        have hP_eval : MvPolynomial.aeval (fun b : Bool => if b then I.piVal else I.log2Val) P = 0 := by
          have hcomm : ∀ q : Polynomial I.k,
              MvPolynomial.aeval (fun b : Bool => if b then I.piVal else I.log2Val)
                (Polynomial.aeval (MvPolynomial.X true : MvPolynomial Bool I.k) q) =
              Polynomial.aeval I.piVal q := by
            intro q
            induction q using Polynomial.induction_on' with
            | add f g hf hg => simp [map_add, hf, hg]
            | monomial n c => simp
          rw [hcomm p, hpeval]
        have hP0 : P = 0 := algebraicIndependent_iff.mp hV₀_ind P hP_eval
        apply hp0
        have hcomp : Polynomial.aeval (Polynomial.X : Polynomial I.k) p = 0 := by
          have := congrArg (MvPolynomial.aeval (fun _ : Bool => (Polynomial.X : Polynomial I.k))) hP0
          simp only [map_zero] at this
          rw [← this]
          have hcomm2 : ∀ q : Polynomial I.k,
              MvPolynomial.aeval (fun _ : Bool => (Polynomial.X : Polynomial I.k))
                (Polynomial.aeval (MvPolynomial.X true : MvPolynomial Bool I.k) q) =
              Polynomial.aeval (Polynomial.X : Polynomial I.k) q := by
            intro q
            induction q using Polynomial.induction_on' with
            | add f g hf hg => simp [map_add, hf, hg]
            | monomial n c => simp [Polynomial.C_mul_X_pow_eq_monomial]
          exact (hcomm2 p).symm
        simpa using hcomp
      have hpi_rac : IsRelAlgClosed (IntermediateField.adjoin I.k ({I.piVal} : Set I.F)) :=
        hVpi_eq ▸ stage_relAlgClosed_of_hodgeIndex_one I hVpi_h1
      exact hodge_jump_stabilization_and_pure_transcendence_concat.2.2.2.1 I.piVal hpi_trans hpi_rac
    -- 3(c): IsPurelyTranscendental I.k F_D
    have hFD_pt : IsPurelyTranscendental I.k F_D := by
      rcases M.mt_countable_cofinal with ⟨seq, hseq_mono, hseq_top⟩
      rcases I.bot_stage with ⟨Vbot, hVbot_eq, hVbot_h1⟩
      have hVbot_rac : IsRelAlgClosed (I.stageField Vbot) :=
        stage_relAlgClosed_of_hodgeIndex_one I hVbot_h1
      let L_F : ℕ → IntermediateField I.k I.F := fun m =>
        match m with
        | 0 => ⊥
        | n + 1 => M.mtField (seq n)
      have hL_F_le : ∀ m, L_F m ≤ F_D := by
        intro m
        cases m with
        | zero => exact bot_le
        | succ n => exact le_iSup M.mtField (seq n)
      let L_D : ℕ → IntermediateField I.k F_D := fun m =>
        { carrier := {x : F_D | x.1 ∈ L_F m}
          mul_mem' := fun ha hb => (L_F m).mul_mem ha hb
          one_mem' := (L_F m).one_mem
          add_mem' := fun ha hb => (L_F m).add_mem ha hb
          zero_mem' := (L_F m).zero_mem
          inv_mem' := fun _ ha => (L_F m).inv_mem ha
          algebraMap_mem' := fun c => (L_F m).algebraMap_mem c }
      have hL_D_mono : ∀ m, L_D m ≤ L_D (m + 1) := by
        intro m x hx
        cases m with
        | zero => exact (bot_le : L_F 0 ≤ L_F 1) hx
        | succ n => exact hseq_mono n hx
      have hL_D_top : (⨆ m, L_D m) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x.1 ∈ ⨆ n, M.mtField (seq n) := hseq_top.symm ▸ x.2
        have hx' : ∃ n, x.1 ∈ M.mtField (seq n) := by
          let U : IntermediateField I.k I.F :=
            { carrier := {y : I.F | ∃ n : ℕ, y ∈ M.mtField (seq n)}
              mul_mem' := by
                rintro a b ⟨n1, h1⟩ ⟨n2, h2⟩
                have hmono : ∀ i j, i ≤ j → M.mtField (seq i) ≤ M.mtField (seq j) := by
                  intro i j hij
                  induction hij with
                  | refl => exact le_rfl
                  | step _ ih => exact ih.trans (hseq_mono _)
                exact ⟨max n1 n2, (M.mtField _).mul_mem
                  (hmono _ _ (le_max_left _ _) h1) (hmono _ _ (le_max_right _ _) h2)⟩
              one_mem' := ⟨0, (M.mtField _).one_mem⟩
              add_mem' := by
                rintro a b ⟨n1, h1⟩ ⟨n2, h2⟩
                have hmono : ∀ i j, i ≤ j → M.mtField (seq i) ≤ M.mtField (seq j) := by
                  intro i j hij
                  induction hij with
                  | refl => exact le_rfl
                  | step _ ih => exact ih.trans (hseq_mono _)
                exact ⟨max n1 n2, (M.mtField _).add_mem
                  (hmono _ _ (le_max_left _ _) h1) (hmono _ _ (le_max_right _ _) h2)⟩
              zero_mem' := ⟨0, (M.mtField _).zero_mem⟩
              inv_mem' := by rintro a ⟨n, hn⟩; exact ⟨n, (M.mtField _).inv_mem hn⟩
              algebraMap_mem' := fun c => ⟨0, (M.mtField _).algebraMap_mem c⟩ }
          have hle : (⨆ n, M.mtField (seq n)) ≤ U := iSup_le fun n y hy => ⟨n, hy⟩
          exact hle hx
        rcases hx' with ⟨n, hn⟩
        exact le_iSup L_D (n + 1) hn
      have hbot_rs : ∀ V : I.Stage,
          (⊥ : IntermediateField (I.stageField V) I.F).restrictScalars I.k = I.stageField V :=
        fun V => by ext x; simp
      have hstep_F : ∀ m : ℕ, ∃ B : Set I.F, IsStepPureTransBasis (L_F m) (L_F (m + 1)) B := by
        intro m
        cases m with
        | zero =>
          rcases M.mt_stage_hodge_one (seq 0) with ⟨V1, hV1, hV1h1⟩
          have h1 := I.conn_kernel_pure_trans Vbot V1 ⊥ ⊥ inferInstance inferInstance
            (by rw [hbot_rs, hbot_rs, hVbot_eq]; exact bot_le)
            (by rw [hbot_rs]; exact hVbot_rac)
            (by rw [hbot_rs]; exact stage_relAlgClosed_of_hodgeIndex_one I hV1h1)
          rcases h1 with ⟨B, _, hB⟩
          rw [hbot_rs, hbot_rs, hVbot_eq, hV1] at hB
          exact ⟨B, hB⟩
        | succ n =>
          rcases M.mt_stage_hodge_one (seq n) with ⟨V1, hV1, hV1h1⟩
          rcases M.mt_stage_hodge_one (seq (n + 1)) with ⟨V2, hV2, hV2h1⟩
          have h1 := I.conn_kernel_pure_trans V1 V2 ⊥ ⊥ inferInstance inferInstance
            (by rw [hbot_rs, hbot_rs, hV1, hV2]; exact hseq_mono n)
            (by rw [hbot_rs]; exact stage_relAlgClosed_of_hodgeIndex_one I hV1h1)
            (by rw [hbot_rs]; exact stage_relAlgClosed_of_hodgeIndex_one I hV2h1)
          rcases h1 with ⟨B, _, hB⟩
          rw [hbot_rs, hbot_rs, hV1, hV2] at hB
          exact ⟨B, hB⟩
      let B_F : ℕ → Set I.F := fun m => Classical.choose (hstep_F m)
      let B_D : ℕ → Set F_D := fun m => {x : F_D | x.1 ∈ B_F m}
      have hstep_D : ∀ m, IsStepPureTransBasis (L_D m) (L_D (m + 1)) (B_D m) := by
        intro m
        have hB : IsStepPureTransBasis (L_F m) (L_F (m + 1)) (B_F m) := Classical.choose_spec (hstep_F m)
        refine ⟨hL_D_mono m, fun x hx => hB.2.1 hx, ?_, ?_⟩
        · have hind := hB.2.2.1
          rw [algebraicIndependent_iff] at hind ⊢
          intro P hP
          let eL : L_D m ≃+* L_F m :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hL_F_le m x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl
              map_add' := fun _ _ => rfl }
          let eB : B_D m ≃ B_F m :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hL_F_le (m + 1) (hB.2.1 x.2)⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          let P' : MvPolynomial (B_F m) (L_F m) :=
            MvPolynomial.rename eB (MvPolynomial.map eL.toRingHom P)
          have hP'0 : MvPolynomial.aeval ((↑) : B_F m → I.F) P' = 0 := by
            have hcomm : ∀ Q : MvPolynomial (B_D m) (L_D m),
                MvPolynomial.aeval ((↑) : B_F m → I.F)
                  (MvPolynomial.rename eB (MvPolynomial.map eL.toRingHom Q)) =
                (MvPolynomial.aeval ((↑) : B_D m → F_D) Q : I.F) := by
              intro Q
              induction Q using MvPolynomial.induction_on with
              | C c => simp [eL]
              | add f g hf hg => rw [map_add, map_add, map_add, map_add, F_D.coe_add, hf, hg]
              | mul_X f x hf =>
                rw [map_mul, map_mul, map_mul, map_mul, F_D.coe_mul, hf]
                simp [eB]
            rw [hcomm, hP]; rfl
          have h0 := hind P' hP'0
          have h1 : MvPolynomial.map eL.toRingHom P = 0 :=
            MvPolynomial.rename_injective eB eB.injective (h0.trans (map_zero _).symm)
          exact MvPolynomial.map_injective eL.toRingHom eL.injective (h1.trans (map_zero _).symm)
        · apply le_antisymm
          · rw [IntermediateField.adjoin_le_iff]
            rintro x (hx | hx)
            · exact hL_D_mono m hx
            · exact hB.2.1 hx
          · intro x hx
            have hxF : x.1 ∈ IntermediateField.adjoin I.k
                ((L_F m : Set I.F) ∪ B_F m) :=
              hB.2.2.2.symm ▸ hx
            let K_sub : IntermediateField I.k I.F :=
              (IntermediateField.adjoin I.k ((L_D m : Set F_D) ∪ B_D m)).map F_D.val
            have hleF : IntermediateField.adjoin I.k
                ((L_F m : Set I.F) ∪ B_F m) ≤ K_sub := by
              rw [IntermediateField.adjoin_le_iff]
              rintro y (hy | hy)
              · exact ⟨⟨y, hL_F_le m hy⟩,
                  IntermediateField.subset_adjoin I.k _ (Or.inl hy), rfl⟩
              · exact ⟨⟨y, hL_F_le (m + 1) (hB.2.1 hy)⟩,
                  IntermediateField.subset_adjoin I.k _ (Or.inr hy), rfl⟩
            rcases hleF hxF with ⟨y, hy, hyx⟩
            have : y = x := Subtype.ext hyx
            exact this ▸ hy
      have hconcat := hodge_jump_stabilization_and_pure_transcendence_concat.2.2.1
        L_D B_D hL_D_mono hL_D_top hstep_D
      have hLD0_bot : L_D 0 = ⊥ := by
        ext x; simp [L_D, L_F, IntermediateField.mem_bot]
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
        · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
      have hpt_bot : IsPureTransBasis (⊥ : IntermediateField I.k F_D) (⋃ m, B_D m) :=
        isPureTransBasis_congr hLD0_bot hconcat.1
      exact ⟨⋃ m, B_D m, isPureTransBasis_of_bot hpt_bot⟩
    -- 3(d): Countable infinite pure transcendence basis of F / F_D
    have hF_over_FD : ∃ B : Set I.F, B.Countable ∧ B.Infinite ∧ IsPureTransBasis F_D B := by
      rcases I.pi_stage with ⟨Vpi, hVpi_eq, hVpi_h1⟩
      have hVpi_rac : IsRelAlgClosed (I.stageField Vpi) :=
        stage_relAlgClosed_of_hodgeIndex_one I hVpi_h1
      rcases I.stage_countable_cofinal Vpi with ⟨seq, hseq0, hseq_mono, hseq_top⟩
      let Kseq : ℕ → IntermediateField I.k I.F := fun m =>
        match m with
        | 0 => I.stageField Vpi
        | n + 1 => (stageJump I (seq (n + 1))).Kstar.restrictScalars I.k
      have hKseq_rac : ∀ m, IsRelAlgClosed (Kseq m) := fun m => by
        cases m with
        | zero => exact hVpi_rac
        | succ n => exact (stageJump I (seq (n + 1))).relAlgClosed
      have hKseq_ge_stage : ∀ n : ℕ, I.stageField (seq (n + 1)) ≤ Kseq (n + 1) := fun n x hx =>
        (stageJump I (seq (n + 1))).Kstar.algebraMap_mem ⟨x, hx⟩
      have hKseq_mono : ∀ m, Kseq m ≤ Kseq (m + 1) := fun m => by
        cases m with
        | zero => exact (hseq0 ▸ hseq_mono 0).trans (hKseq_ge_stage 0)
        | succ n =>
          exact mem_of_finite_stage_le_relAlgClosed (stageJump I (seq (n + 1))).Kstar
            (stageJump I (seq (n + 1))).finite
            ((hseq_mono (n + 1)).trans (hKseq_ge_stage (n + 1)))
            (hKseq_rac (n + 2))
      have hKseq_pi : ∀ m, I.piVal ∈ Kseq m := by
        intro m
        induction m with
        | zero =>
          change I.piVal ∈ I.stageField Vpi
          rw [hVpi_eq]
          exact IntermediateField.subset_adjoin I.k _ (Set.mem_singleton I.piVal)
        | succ n ih => exact hKseq_mono n ih
      let Lseq : ℕ → IntermediateField I.k I.F := fun m => Kseq m ⊔ F_D
      have hLseq_mono : ∀ m, Lseq m ≤ Lseq (m + 1) := fun m => sup_le_sup_right (hKseq_mono m) F_D
      have hLseq_top : (⨆ m, Lseq m) = ⊤ := by
        rw [eq_top_iff, ← hseq_top]
        refine iSup_le fun m => ?_
        exact (hseq_mono m).trans ((hKseq_ge_stage m).trans
          (le_sup_left.trans (le_iSup Lseq (m + 1))))
      have hLseq0 : Lseq 0 = F_D := by
        apply le_antisymm
        · refine sup_le ?_ le_rfl
          change I.stageField Vpi ≤ F_D
          rw [hVpi_eq, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          rcases M.instNonemptyIdx with ⟨i⟩
          exact le_iSup M.mtField i (M.mt_contains_pi i)
        · exact le_sup_right
      have hstep : ∀ m : ℕ, ∃ B : Set I.F, B.Countable ∧
          IsStepPureTransBasis (Lseq m) (Lseq (m + 1)) B := by
        intro m
        have hstab_ex : ∃ (dimK : M.Idx → ℕ),
            (∀ i j : M.Idx, M.mtField i ≤ M.mtField j → dimK j ≤ dimK i) ∧
            (∀ i₀ : M.Idx, (∀ j : M.Idx, M.mtField i₀ ≤ M.mtField j → dimK j = dimK i₀) →
              ∃ y : Fin (dimK i₀) → I.F,
                (∀ t, y t ∈ (Kseq (m + 1) ⊔ M.mtField i₀ : IntermediateField I.k I.F)) ∧
                IntermediateField.adjoin I.k
                  (((Kseq m ⊔ M.mtField i₀ : IntermediateField I.k I.F) : Set I.F) ∪ Set.range y) =
                  (Kseq (m + 1) ⊔ M.mtField i₀ : IntermediateField I.k I.F) ∧
                (∀ j : M.Idx, M.mtField i₀ ≤ M.mtField j →
                  AlgebraicIndependent (Kseq m ⊔ M.mtField j : IntermediateField I.k I.F) y)) := by
          cases m with
          | zero =>
            have hbot : (⊥ : IntermediateField (I.stageField Vpi) I.F).restrictScalars I.k = Kseq 0 := by
              ext x; simp [Kseq]
            have h := M.mt_step_stabilization Vpi (seq 1) ⊥ (stageJump I (seq 1)).Kstar
              inferInstance (stageJump I (seq 1)).finite
              (by rw [hbot]; exact hKseq_mono 0)
              (by rw [hbot]; exact hKseq_rac 0)
              (hKseq_rac 1)
              (by rw [hbot]; exact hKseq_pi 0)
            dsimp only at h
            rw [hbot] at h
            exact h
          | succ n =>
            exact M.mt_step_stabilization (seq (n + 1)) (seq (n + 2))
              (stageJump I (seq (n + 1))).Kstar (stageJump I (seq (n + 2))).Kstar
              (stageJump I (seq (n + 1))).finite (stageJump I (seq (n + 2))).finite
              (hKseq_mono (n + 1)) (hKseq_rac (n + 1)) (hKseq_rac (n + 2)) (hKseq_pi (n + 1))
        rcases hstab_ex with ⟨dimK, hanti, hgen⟩
        have hdown := hodge_jump_stabilization_and_pure_transcendence_concat.2.2.2.2.1
          (fun i j : M.Idx => M.mtField i ≤ M.mtField j) dimK M.mt_directed hanti
        rcases hdown with ⟨i₀, hi₀⟩
        rcases hgen i₀ hi₀ with ⟨y, hy_mem, hy_adj, hy_ind⟩
        refine ⟨Set.range y, Set.countable_range y, hLseq_mono m, ?_, ?_, ?_⟩
        · rintro _ ⟨t, rfl⟩
          exact sup_le_sup_left (le_iSup M.mtField i₀) (Kseq (m + 1)) (hy_mem t)
        · have hy_ind_L : AlgebraicIndependent (Lseq m) y := by
            rw [algebraicIndependent_iff]
            intro P hP
            have hL_mem : ∀ z : I.F, z ∈ Lseq m → ∃ j : M.Idx, M.mtField i₀ ≤ M.mtField j ∧
                z ∈ (Kseq m ⊔ M.mtField j : IntermediateField I.k I.F) := by
              intro z hz
              let U : IntermediateField I.k I.F :=
                { carrier := {w : I.F | ∃ j : M.Idx, M.mtField i₀ ≤ M.mtField j ∧
                    w ∈ (Kseq m ⊔ M.mtField j : IntermediateField I.k I.F)}
                  mul_mem' := by
                    rintro a b ⟨j1, hj1, ha⟩ ⟨j2, hj2, hb⟩
                    rcases M.mt_directed j1 j2 with ⟨l, h1, h2⟩
                    exact ⟨l, hj1.trans h1, (Kseq m ⊔ M.mtField l).mul_mem
                      (sup_le_sup_left h1 _ ha) (sup_le_sup_left h2 _ hb)⟩
                  one_mem' := ⟨i₀, le_rfl, (Kseq m ⊔ M.mtField i₀).one_mem⟩
                  add_mem' := by
                    rintro a b ⟨j1, hj1, ha⟩ ⟨j2, hj2, hb⟩
                    rcases M.mt_directed j1 j2 with ⟨l, h1, h2⟩
                    exact ⟨l, hj1.trans h1, (Kseq m ⊔ M.mtField l).add_mem
                      (sup_le_sup_left h1 _ ha) (sup_le_sup_left h2 _ hb)⟩
                  zero_mem' := ⟨i₀, le_rfl, (Kseq m ⊔ M.mtField i₀).zero_mem⟩
                  inv_mem' := by rintro a ⟨j, hj, ha⟩; exact ⟨j, hj, (Kseq m ⊔ M.mtField j).inv_mem ha⟩
                  algebraMap_mem' := fun c => ⟨i₀, le_rfl, (Kseq m ⊔ M.mtField i₀).algebraMap_mem c⟩ }
              have hleU : Lseq m ≤ U := by
                refine sup_le ?_ (iSup_le fun j w hw => ?_)
                · intro w hw
                  exact ⟨i₀, le_rfl, (le_sup_left : Kseq m ≤ Kseq m ⊔ M.mtField i₀) hw⟩
                · rcases M.mt_directed i₀ j with ⟨l, h1, h2⟩
                  exact ⟨l, h1, (le_sup_right : M.mtField l ≤ Kseq m ⊔ M.mtField l) (h2 hw)⟩
              exact hleU hz
            have hfin_j : ∀ s : Finset (Lseq m), ∃ j : M.Idx, M.mtField i₀ ≤ M.mtField j ∧
                ∀ c ∈ s, c.1 ∈ (Kseq m ⊔ M.mtField j : IntermediateField I.k I.F) := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨i₀, le_rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
              | insert a s _ ih =>
                rcases ih with ⟨j1, hj1, hs⟩
                rcases hL_mem a.1 a.2 with ⟨j2, hj2, ha⟩
                rcases M.mt_directed j1 j2 with ⟨l, h1, h2⟩
                refine ⟨l, hj1.trans h1, fun c hc => ?_⟩
                rcases Finset.mem_insert.mp hc with rfl | hcs
                · exact sup_le_sup_left h2 _ ha
                · exact sup_le_sup_left h1 _ (hs c hcs)
            rcases hfin_j (P.support.image (fun d => P.coeff d)) with ⟨j, hj, hcoeffs⟩
            let Kj := (Kseq m ⊔ M.mtField j : IntermediateField I.k I.F)
            let Pj : MvPolynomial (Fin (dimK i₀)) Kj :=
              AddMonoidAlgebra.ofCoeff (Finsupp.mk P.support (fun d => if h : d ∈ P.support then
                ⟨(P.coeff d).1, hcoeffs _ (Finset.mem_image_of_mem _ h)⟩ else 0) (by
                  intro d
                  constructor
                  · intro hd h0
                    simp only [hd, ↓reduceDIte] at h0
                    exact MvPolynomial.mem_support_iff.mp hd
                      (Subtype.ext (congrArg (Subtype.val : Kj → I.F) h0))
                  · intro hne
                    by_contra hnot
                    simp only [hnot, ↓reduceDIte] at hne
                    exact hne rfl))
            have hPj_eval : MvPolynomial.aeval y Pj = 0 := by
              have hcomm : MvPolynomial.aeval y Pj = MvPolynomial.aeval y P := by
                rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
                    MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
                refine Finset.sum_congr rfl fun d hd => ?_
                congr 1
                change (if h : d ∈ P.support then _ else (0 : Kj)).1 = (P.coeff d).1
                simp only [hd, ↓reduceDIte]
              rw [hcomm, hP]
            have hPj0 : Pj = 0 := algebraicIndependent_iff.mp (hy_ind j hj) Pj hPj_eval
            apply MvPolynomial.ext
            intro d
            rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            by_cases hd : d ∈ P.support
            · have h0 := congrArg (fun Q : MvPolynomial (Fin (dimK i₀)) Kj => (Q.coeff d).1) hPj0
              change (if h : d ∈ P.support then _ else (0 : Kj)).1 = 0 at h0
              simp only [hd, ↓reduceDIte] at h0
              exact Subtype.ext h0
            · exact MvPolynomial.notMem_support_iff.mp hd
          let e : Fin (dimK i₀) ≃ Set.range y := Equiv.ofInjective y hy_ind_L.injective
          exact (algebraicIndependent_equiv e).mp hy_ind_L
        · apply le_antisymm
          · rw [IntermediateField.adjoin_le_iff]
            rintro x (hx | ⟨t, rfl⟩)
            · exact hLseq_mono m hx
            · exact sup_le_sup_left (le_iSup M.mtField i₀) (Kseq (m + 1)) (hy_mem t)
          · refine sup_le ?_ (fun x hx => IntermediateField.subset_adjoin I.k _
              (Or.inl ((le_sup_right : F_D ≤ Kseq m ⊔ F_D) hx)))
            intro x hx
            have hx1 : x ∈ (Kseq (m + 1) ⊔ M.mtField i₀ : IntermediateField I.k I.F) :=
              (le_sup_left : Kseq (m + 1) ≤ Kseq (m + 1) ⊔ M.mtField i₀) hx
            rw [← hy_adj] at hx1
            have hmono : IntermediateField.adjoin I.k
                (((Kseq m ⊔ M.mtField i₀ : IntermediateField I.k I.F) : Set I.F) ∪ Set.range y) ≤
                IntermediateField.adjoin I.k ((Lseq m : Set I.F) ∪ Set.range y) :=
              IntermediateField.adjoin.mono I.k _ _ (Set.union_subset_union_left _
                (sup_le_sup_left (le_iSup M.mtField i₀) (Kseq m)))
            exact hmono hx1
      let Bseq : ℕ → Set I.F := fun m => Classical.choose (hstep m)
      have hBseq_cnt : ∀ m, (Bseq m).Countable := fun m => (Classical.choose_spec (hstep m)).1
      have hBseq_step : ∀ m, IsStepPureTransBasis (Lseq m) (Lseq (m + 1)) (Bseq m) :=
        fun m => (Classical.choose_spec (hstep m)).2
      have hconcat := hodge_jump_stabilization_and_pure_transcendence_concat.2.2.1
        Lseq Bseq hLseq_mono hLseq_top hBseq_step
      have hpt : IsPureTransBasis F_D (⋃ m, Bseq m) := isPureTransBasis_congr hLseq0 hconcat.1
      have hinf : (⋃ m, Bseq m).Infinite :=
        infinite_of_pureTransBasis_and_unbounded_indep hpt M.mt_cm_elliptic_lower_bound
      exact ⟨⋃ m, Bseq m, hconcat.2 hBseq_cnt, hinf, hpt⟩
    exact ⟨hFD_rac, hpi_no_root, hFD_pt, hF_over_FD⟩

/-! ### Theorem 1.2: Polynomial/Laurent Models, Units, and CM Factorization -/

/-- Theorem 1.2 (Theorems 4.1, 4.3 and Corollary 4.2 — Polynomial and Laurent models,
ordinary units `Pˣ = kˣ`, complete CM-atom factorization of divisors of `π^r`, atomicity,
length-2 factorizations of `π`, non-UFD/non-FFD, and classification of `P[1/π]ˣ`). -/
theorem thm_1_2_poly_models_localized_units_and_cm_factorization
    (C : CMPeriodRingInputs.{u}) :
    (∀ u : C.P, IsUnit u ↔ ∃ c : C.k, c ≠ 0 ∧ algebraMap C.k C.P c = u) ∧
    (∀ (r : ℕ) (a b : C.P), a * b = C.piVal ^ r →
      C.cmWeight a + C.cmWeight b = 2 * r ∧
      ∃ (E : C.CMField) (Ψ : Fin (C.cmWeight a) → Set (C.GalGrp E))
        (hΨ : ∀ j, IsCMType (C.invGrp E) (Ψ j)) (lam : C.k),
        lam ≠ 0 ∧ a = algebraMap C.k C.P lam * ∏ j, C.cmPeriod E (Ψ j) (hΨ j)) ∧
    ((∀ (E : C.CMField) (Ψ : Set (C.GalGrp E)) (hΨ : IsCMType (C.invGrp E) Ψ),
        C.cmPeriod E Ψ hΨ ∣ C.piVal ∧ Irreducible (C.cmPeriod E Ψ hΨ)) ∧
     (∀ (r : ℕ) (a : C.P), a ∣ C.piVal ^ r →
        ∀ (u : C.P) (fs : List C.P), IsUnit u → (∀ f ∈ fs, Irreducible f) →
          a = u * fs.prod → fs.length = C.cmWeight a) ∧
     (∀ (u : C.P) (fs : List C.P), IsUnit u → (∀ f ∈ fs, Irreducible f) →
        C.piVal = u * fs.prod → fs.length = 2) ∧
     HasInfinitelyManyNonAssocDivisors C.piVal ∧
     ¬ UniqueFactorizationMonoid C.P) ∧
    ((∀ (E : C.CMField) (Ψ : Set (C.GalGrp E)) (hΨ : IsCMType (C.invGrp E) Ψ),
        IsUnit (⟨(C.cmPeriod E Ψ hΨ : C.F), C.P_le_Ploc (C.cmPeriod E Ψ hΨ).2⟩ : C.Ploc)) ∧
     (∀ u : C.Ploc, IsUnit u →
        ∃ (E : C.CMField) (s₁ s₂ : ℕ)
          (Ψ₁ : Fin s₁ → Set (C.GalGrp E)) (hΨ₁ : ∀ j, IsCMType (C.invGrp E) (Ψ₁ j))
          (Ψ₂ : Fin s₂ → Set (C.GalGrp E)) (hΨ₂ : ∀ j, IsCMType (C.invGrp E) (Ψ₂ j))
          (lam : C.k),
          lam ≠ 0 ∧
          (u : C.F) * (∏ j, (C.cmPeriod E (Ψ₂ j) (hΨ₂ j) : C.F)) =
            algebraMap C.k C.F lam * (∏ j, (C.cmPeriod E (Ψ₁ j) (hΨ₁ j) : C.F)))) := by
  classical
  have hunits : ∀ u : C.P, IsUnit u ↔ ∃ c : C.k, c ≠ 0 ∧ algebraMap C.k C.P c = u :=
    cm_weight_half_factoriality_atomicity_and_non_ufd.1 C.poly_embed
  have hpi_ne : C.piVal ≠ 0 := fun h0 => C.pi_ne_zero (congrArg Subtype.val h0)
  have hpi_not_unit : ¬ IsUnit C.piVal := fun hu => by
    rcases (hunits C.piVal).mp hu with ⟨c, _, hc⟩
    exact C.pi_transcendental c (congrArg Subtype.val hc)
  have hcm_dvd_pi : ∀ (E : C.CMField) (Ψ : Set (C.GalGrp E)) (hΨ : IsCMType (C.invGrp E) Ψ),
      C.cmPeriod E Ψ hΨ ∣ C.piVal := by
    intro E Ψ hΨ
    have hcΨ : IsCMType (C.invGrp E) {τ | (C.invGrp E).c * τ ∈ Ψ} :=
      (cm_type_horizontal_slicing_and_central_conjugation.2.2 (C.invGrp E) Ψ hΨ).2.2
    rcases C.cmPeriod_complement_pi E Ψ hΨ hcΨ with ⟨lam, hlam, hmul⟩
    refine ⟨algebraMap C.k C.P lam⁻¹ * C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ, ?_⟩
    calc C.piVal = algebraMap C.k C.P (lam⁻¹ * lam) * C.piVal := by
            rw [inv_mul_cancel₀ hlam, map_one, one_mul]
      _ = algebraMap C.k C.P lam⁻¹ * (algebraMap C.k C.P lam * C.piVal) := by
            rw [map_mul, mul_assoc]
      _ = algebraMap C.k C.P lam⁻¹ * (C.cmPeriod E Ψ hΨ *
            C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ) := by rw [hmul]
      _ = C.cmPeriod E Ψ hΨ * (algebraMap C.k C.P lam⁻¹ *
            C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ) := by ring
  have hcm_fact : ∀ (r : ℕ) (a : C.P), a ∣ C.piVal ^ r →
      ∃ (E : C.CMField) (Ψ : Fin (C.cmWeight a) → Set (C.GalGrp E))
        (hΨ : ∀ j, IsCMType (C.invGrp E) (Ψ j)) (lam : C.k),
        lam ≠ 0 ∧ a = algebraMap C.k C.P lam * ∏ j, C.cmPeriod E (Ψ j) (hΨ j) := by
    intro r a ha
    rcases C.divisor_weight_fn r a ha with ⟨E, w, hw_sum, hw_fact⟩
    rcases cm_type_horizontal_slicing_and_central_conjugation.2.1 (C.invGrp E) (C.cmWeight a) w hw_sum with
      ⟨Φs, hΦs, hw_ind⟩
    have hΨs : ∀ j, IsCMType (C.invGrp E) (cmReflex (Φs j)) := fun j =>
      (cm_type_horizontal_slicing_and_central_conjugation.2.2 (C.invGrp E) (Φs j) (hΦs j)).1
    rcases hw_fact Φs hΦs hΨs hw_ind with ⟨lam, hlam, ha_eq⟩
    exact ⟨E, fun j => cmReflex (Φs j), hΨs, lam, hlam, ha_eq⟩
  let W : CMWeightData C.k C.P :=
    { piVal := C.piVal
      pi_ne_zero := hpi_ne
      pi_not_unit := hpi_not_unit
      units_eq_scalars := hunits
      cmWeight := C.cmWeight
      cmWeight_pi := C.cmWeight_pi
      cmWeight_mul := C.cmWeight_mul
      cmWeight_zero_iff := C.cmWeight_zero_iff
      cmWeight_reducible_of_ge_two := by
        intro r a ha hge hirr
        rcases hcm_fact r a ha with ⟨E, Ψ, hΨ, lam, hlam, ha_eq⟩
        let j0 : Fin (C.cmWeight a) := ⟨0, by omega⟩
        have hsplit : (∏ j : Fin (C.cmWeight a), C.cmPeriod E (Ψ j) (hΨ j)) =
            C.cmPeriod E (Ψ j0) (hΨ j0) *
            ∏ j ∈ Finset.univ.erase j0, C.cmPeriod E (Ψ j) (hΨ j) :=
          (Finset.mul_prod_erase Finset.univ (fun j => C.cmPeriod E (Ψ j) (hΨ j))
            (Finset.mem_univ j0)).symm
        have ha_prod : a = (algebraMap C.k C.P lam * C.cmPeriod E (Ψ j0) (hΨ j0)) *
            (∏ j ∈ Finset.univ.erase j0, C.cmPeriod E (Ψ j) (hΨ j)) :=
          calc a = algebraMap C.k C.P lam * ∏ j, C.cmPeriod E (Ψ j) (hΨ j) := ha_eq
            _ = (algebraMap C.k C.P lam * C.cmPeriod E (Ψ j0) (hΨ j0)) *
                  (∏ j ∈ Finset.univ.erase j0, C.cmPeriod E (Ψ j) (hΨ j)) := by
                rw [hsplit, mul_assoc]
        have hprod_prop : ∀ s : Finset (Fin (C.cmWeight a)),
            (∏ j ∈ s, C.cmPeriod E (Ψ j) (hΨ j)) ∣ C.piVal ^ s.card ∧
            C.cmWeight (∏ j ∈ s, C.cmPeriod E (Ψ j) (hΨ j)) = s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            refine ⟨⟨1, by simp⟩, ?_⟩
            rw [Finset.prod_empty, Finset.card_empty]
            exact (C.cmWeight_zero_iff 1 ⟨0, by simp⟩).mpr isUnit_one
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
            have h1 : C.cmPeriod E (Ψ j) (hΨ j) ∣ C.piVal ^ 1 := by
              rw [pow_one]; exact hcm_dvd_pi E (Ψ j) (hΨ j)
            refine ⟨?_, ?_⟩
            · rw [pow_succ']
              exact mul_dvd_mul (hcm_dvd_pi E (Ψ j) (hΨ j)) ih.1
            · rw [C.cmWeight_mul _ _ ⟨1, h1⟩ ⟨s.card, ih.1⟩, C.cmPeriod_weight, ih.2, add_comm]
        have h1_not_unit : ¬ IsUnit (algebraMap C.k C.P lam * C.cmPeriod E (Ψ j0) (hΨ j0)) := by
          intro hu
          rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
          have hp_unit : IsUnit (C.cmPeriod E (Ψ j0) (hΨ j0)) :=
            isUnit_iff_exists_inv.mpr ⟨algebraMap C.k C.P lam * v, by linear_combination hv⟩
          have hw0 : C.cmWeight (C.cmPeriod E (Ψ j0) (hΨ j0)) = 0 :=
            (C.cmWeight_zero_iff _ ⟨1, by rw [pow_one]; exact hcm_dvd_pi _ _ _⟩).mpr hp_unit
          rw [C.cmPeriod_weight] at hw0
          omega
        have h2_not_unit : ¬ IsUnit (∏ j ∈ Finset.univ.erase j0, C.cmPeriod E (Ψ j) (hΨ j)) := by
          intro hu
          have hp := hprod_prop (Finset.univ.erase j0)
          have hw0 : C.cmWeight (∏ j ∈ Finset.univ.erase j0, C.cmPeriod E (Ψ j) (hΨ j)) = 0 :=
            (C.cmWeight_zero_iff _ ⟨_, hp.1⟩).mpr hu
          rw [hp.2, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin] at hw0
          omega
        rcases hirr.isUnit_or_isUnit ha_prod with h1 | h2
        · exact h1_not_unit h1
        · exact h2_not_unit h2 }
  have hHF := cm_weight_half_factoriality_atomicity_and_non_ufd.2.1 W
  have hnonassoc : HasInfinitelyManyNonAssocDivisors C.piVal := by
    rcases C.cm_elliptic_nonassoc with ⟨ω, ω', lam, hlam, hpi_eq, hwt, hna⟩
    refine ⟨ω, ?_, ?_, ?_⟩
    · intro D
      exact ⟨algebraMap C.k C.P (lam D) * ω' D, by rw [hpi_eq D]; ring⟩
    · intro D
      have hdvd : ω D ∣ W.piVal ^ 1 := by
        rw [pow_one]
        exact ⟨algebraMap C.k C.P (lam D) * ω' D, by change C.piVal = _; rw [hpi_eq D]; ring⟩
      exact hHF.2.1 1 (ω D) hdvd (hwt D).1
    · intro D₁ D₂ hne
      exact (hna D₁ D₂ hne).1
  refine ⟨hunits, ?_, ?_, ?_⟩
  · intro r a b hab
    exact ⟨(hHF.1 r a b hab).1, hcm_fact r a ⟨b, hab.symm⟩⟩
  · refine ⟨?_, hHF.2.2.1, hHF.2.2.2, hnonassoc,
      cm_weight_half_factoriality_atomicity_and_non_ufd.2.2 C.piVal hpi_ne hnonassoc⟩
    intro E Ψ hΨ
    have hdvd : C.cmPeriod E Ψ hΨ ∣ C.piVal := hcm_dvd_pi E Ψ hΨ
    exact ⟨hdvd, hHF.2.1 1 _ (by rw [pow_one]; exact hdvd) (C.cmPeriod_weight E Ψ hΨ)⟩
  · constructor
    · intro E Ψ hΨ
      have hcΨ : IsCMType (C.invGrp E) {τ | (C.invGrp E).c * τ ∈ Ψ} :=
        (cm_type_horizontal_slicing_and_central_conjugation.2.2 (C.invGrp E) Ψ hΨ).2.2
      rcases C.cmPeriod_complement_pi E Ψ hΨ hcΨ with ⟨lam, hlam, hmul⟩
      let inv_elt : C.Ploc :=
        ⟨algebraMap C.k C.F lam⁻¹ * (C.piVal : C.F)⁻¹ *
          (C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ : C.F),
         C.Ploc.mul_mem (C.Ploc.mul_mem (C.Ploc.algebraMap_mem lam⁻¹) C.pi_inv_mem_Ploc)
           (C.P_le_Ploc (C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ).2)⟩
      refine isUnit_iff_exists_inv.mpr ⟨inv_elt, ?_⟩
      apply Subtype.ext
      change (C.cmPeriod E Ψ hΨ : C.F) *
        (algebraMap C.k C.F lam⁻¹ * (C.piVal : C.F)⁻¹ *
          (C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ : C.F)) = 1
      have hmulF : (C.cmPeriod E Ψ hΨ : C.F) *
          (C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ : C.F) =
          algebraMap C.k C.F lam * (C.piVal : C.F) := by
        simpa using congrArg Subtype.val hmul
      calc (C.cmPeriod E Ψ hΨ : C.F) *
            (algebraMap C.k C.F lam⁻¹ * (C.piVal : C.F)⁻¹ *
              (C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ : C.F))
          = algebraMap C.k C.F lam⁻¹ * (C.piVal : C.F)⁻¹ *
            ((C.cmPeriod E Ψ hΨ : C.F) *
              (C.cmPeriod E {τ | (C.invGrp E).c * τ ∈ Ψ} hcΨ : C.F)) := by ring
        _ = (algebraMap C.k C.F lam⁻¹ * algebraMap C.k C.F lam) *
            ((C.piVal : C.F)⁻¹ * (C.piVal : C.F)) := by rw [hmulF]; ring
        _ = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hlam, map_one, inv_mul_cancel₀ C.pi_ne_zero, mul_one]
    · intro u hu
      rcases isUnit_iff_exists_inv.mp hu with ⟨v, huv⟩
      rcases C.Ploc_denom u.1 u.2 with ⟨r₁, hr₁⟩
      rcases C.Ploc_denom v.1 v.2 with ⟨r₂, hr₂⟩
      let a : C.P := ⟨(C.piVal : C.F) ^ r₁ * u.1, hr₁⟩
      let b : C.P := ⟨(C.piVal : C.F) ^ r₂ * v.1, hr₂⟩
      have hab : a * b = C.piVal ^ (r₁ + r₂) := by
        apply Subtype.ext
        have huvF : u.1 * v.1 = 1 := congrArg Subtype.val huv
        change ((C.piVal : C.F) ^ r₁ * u.1) * ((C.piVal : C.F) ^ r₂ * v.1) =
          (C.piVal : C.F) ^ (r₁ + r₂)
        calc ((C.piVal : C.F) ^ r₁ * u.1) * ((C.piVal : C.F) ^ r₂ * v.1)
            = ((C.piVal : C.F) ^ r₁ * (C.piVal : C.F) ^ r₂) * (u.1 * v.1) := by ring
          _ = (C.piVal : C.F) ^ (r₁ + r₂) := by rw [← pow_add, huvF, mul_one]
      rcases hcm_fact (r₁ + r₂) a ⟨b, hab.symm⟩ with ⟨E, Ψ₁, hΨ₁, lam₁, hlam₁, ha_eq⟩
      rcases cm_type_horizontal_slicing_and_central_conjugation.2.1 (C.invGrp E) 2 (fun _ => 1)
          (fun _ => rfl) with ⟨Φpair, hΦpair, _⟩
      let Φ₀ : Set (C.GalGrp E) := Φpair 0
      have hΦ₀ : IsCMType (C.invGrp E) Φ₀ := hΦpair 0
      let cΦ₀ : Set (C.GalGrp E) := {τ | (C.invGrp E).c * τ ∈ Φ₀}
      have hcΦ₀ : IsCMType (C.invGrp E) cΦ₀ :=
        (cm_type_horizontal_slicing_and_central_conjugation.2.2 (C.invGrp E) Φ₀ hΦ₀).2.2
      rcases C.cmPeriod_complement_pi E Φ₀ hΦ₀ hcΦ₀ with ⟨lam₀, hlam₀, hpi_pair⟩
      let Ψ₂ : Fin (r₁ + r₁) → Set (C.GalGrp E) :=
        fun j => if j.1 < r₁ then Φ₀ else cΦ₀
      have hΨ₂ : ∀ j, IsCMType (C.invGrp E) (Ψ₂ j) := fun j => by
        dsimp only [Ψ₂]; split_ifs
        · exact hΦ₀
        · exact hcΦ₀
      have hprod₂ : (∏ j : Fin (r₁ + r₁), (C.cmPeriod E (Ψ₂ j) (hΨ₂ j) : C.F)) =
          (algebraMap C.k C.F lam₀ * (C.piVal : C.F)) ^ r₁ := by
        rw [Fin.prod_univ_add]
        have hL : (∏ i : Fin r₁, (C.cmPeriod E (Ψ₂ (Fin.castAdd r₁ i)) (hΨ₂ _) : C.F)) =
            (C.cmPeriod E Φ₀ hΦ₀ : C.F) ^ r₁ := by
          have h1 : ∀ i : Fin r₁, (C.cmPeriod E (Ψ₂ (Fin.castAdd r₁ i)) (hΨ₂ _) : C.F) =
              (C.cmPeriod E Φ₀ hΦ₀ : C.F) := fun i => by
            have hlt : (Fin.castAdd r₁ i).1 < r₁ := i.2
            simp only [Ψ₂, hlt, ↓reduceIte]
          calc (∏ i : Fin r₁, (C.cmPeriod E (Ψ₂ (Fin.castAdd r₁ i)) (hΨ₂ _) : C.F))
              = ∏ _i : Fin r₁, (C.cmPeriod E Φ₀ hΦ₀ : C.F) :=
                Finset.prod_congr rfl fun i _ => h1 i
            _ = (C.cmPeriod E Φ₀ hΦ₀ : C.F) ^ r₁ := by rw [Finset.prod_const, Finset.card_fin]
        have hR : (∏ i : Fin r₁, (C.cmPeriod E (Ψ₂ (Fin.natAdd r₁ i)) (hΨ₂ _) : C.F)) =
            (C.cmPeriod E cΦ₀ hcΦ₀ : C.F) ^ r₁ := by
          have h1 : ∀ i : Fin r₁, (C.cmPeriod E (Ψ₂ (Fin.natAdd r₁ i)) (hΨ₂ _) : C.F) =
              (C.cmPeriod E cΦ₀ hcΦ₀ : C.F) := fun i => by
            have hnot : ¬ (Fin.natAdd r₁ i).1 < r₁ := by simp
            simp only [Ψ₂, hnot, ↓reduceIte]
          calc (∏ i : Fin r₁, (C.cmPeriod E (Ψ₂ (Fin.natAdd r₁ i)) (hΨ₂ _) : C.F))
              = ∏ _i : Fin r₁, (C.cmPeriod E cΦ₀ hcΦ₀ : C.F) :=
                Finset.prod_congr rfl fun i _ => h1 i
            _ = (C.cmPeriod E cΦ₀ hcΦ₀ : C.F) ^ r₁ := by rw [Finset.prod_const, Finset.card_fin]
        rw [hL, hR, ← mul_pow]
        have hmulF : (C.cmPeriod E Φ₀ hΦ₀ : C.F) * (C.cmPeriod E cΦ₀ hcΦ₀ : C.F) =
            algebraMap C.k C.F lam₀ * (C.piVal : C.F) := by
          simpa using congrArg Subtype.val hpi_pair
        rw [hmulF]
      refine ⟨E, C.cmWeight a, r₁ + r₁, Ψ₁, hΨ₁, Ψ₂, hΨ₂, lam₀ ^ r₁ * lam₁,
        mul_ne_zero (pow_ne_zero r₁ hlam₀) hlam₁, ?_⟩
      rw [hprod₂, mul_pow, ← map_pow]
      have haF : (C.piVal : C.F) ^ r₁ * u.1 =
          algebraMap C.k C.F lam₁ * ∏ j, (C.cmPeriod E (Ψ₁ j) (hΨ₁ j) : C.F) := by
        simpa [a] using congrArg Subtype.val ha_eq
      calc (u : C.F) * (algebraMap C.k C.F (lam₀ ^ r₁) * (C.piVal : C.F) ^ r₁)
          = algebraMap C.k C.F (lam₀ ^ r₁) * ((C.piVal : C.F) ^ r₁ * u.1) := by ring
        _ = algebraMap C.k C.F (lam₀ ^ r₁) *
            (algebraMap C.k C.F lam₁ * ∏ j, (C.cmPeriod E (Ψ₁ j) (hΨ₁ j) : C.F)) := by rw [haF]
        _ = algebraMap C.k C.F (lam₀ ^ r₁ * lam₁) *
            ∏ j, (C.cmPeriod E (Ψ₁ j) (hΨ₁ j) : C.F) := by rw [map_mul, mul_assoc]

/-! ### Helper Builders for Theorems 1.3--1.5 -/

/-- Forward evaluation of `combinePolys`: if every polynomial in `ps` vanishes at `v`,
then `combinePolys D ps` vanishes at `v` in any commutative ring. -/
private lemma combinePolys_eval_zero_of_forall {R : Type*} [CommRing R] {σ : Type*}
    (D : MvPolynomial σ ℤ) (v : σ → R) :
    ∀ ps : List (MvPolynomial σ ℤ),
      (∀ p ∈ ps, MvPolynomial.aeval v p = 0) → MvPolynomial.aeval v (combinePolys D ps) = 0 := by
  intro ps hps
  induction ps with
  | nil => simp [combinePolys]
  | cons p rest ih =>
    cases rest with
    | nil => exact hps p (List.mem_cons_self ..)
    | cons q tl =>
      simp only [combinePolys, map_sub, map_pow, map_mul]
      have hp0 : MvPolynomial.aeval v p = 0 := hps p (List.mem_cons_self ..)
      have hrest0 : MvPolynomial.aeval v (combinePolys D (q :: tl)) = 0 :=
        ih fun r hr => hps r (List.mem_cons_of_mem p hr)
      rw [hp0, hrest0]
      ring

/-- Universe-polymorphic `combinePolys` equivalence for `σ : Type 0` and `R : Type u`,
deduced directly from `single_fold_int_encoding_and_nonsquare_conjunction.2.1` via `ULift`. -/
private lemma combinePolys_eq_zero_iff_u {R : Type u} [CommRing R] [IsDomain R] {σ : Type}
    (D : MvPolynomial σ ℤ) (ps : List (MvPolynomial σ ℤ)) (v : σ → R)
    (hD : ¬ IsSquare (algebraMap R (FractionRing R) (MvPolynomial.aeval v D))) :
    MvPolynomial.aeval v (combinePolys D ps) = 0 ↔ ∀ p ∈ ps, MvPolynomial.aeval v p = 0 := by
  let D' : MvPolynomial (ULift.{u} σ) ℤ := MvPolynomial.rename ULift.up D
  let ps' : List (MvPolynomial (ULift.{u} σ) ℤ) := ps.map (MvPolynomial.rename ULift.up)
  let v' : ULift.{u} σ → R := fun s => v s.down
  have hren : ∀ q : MvPolynomial σ ℤ, MvPolynomial.aeval v' (MvPolynomial.rename ULift.up q) =
      MvPolynomial.aeval v q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f s hf => simp [map_mul, hf, v']
  have hcomb : MvPolynomial.rename ULift.up (combinePolys D ps) = combinePolys D' ps' := by
    induction ps with
    | nil => simp [combinePolys, ps']
    | cons p rest ih =>
      cases rest with
      | nil => simp [combinePolys, ps']
      | cons q tl =>
        simp only [combinePolys, List.map_cons, map_sub, map_pow, map_mul, ps'] at ih ⊢
        rw [ih]
  rw [← hren (combinePolys D ps), hcomb]
  have hiff := single_fold_int_encoding_and_nonsquare_conjunction.2.1 D' ps' v' (by
    rw [hren D]; exact hD)
  rw [hiff]
  simp only [ps', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hren]

/-- Specializing a `Polynomial ℤ` witness at `a : R` evaluates `evalParamPoly`. -/
private lemma evalParamPoly_spec_poly {R : Type u} [CommRing R] {r m : ℕ}
    (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ)
    (a : R) (n : Fin r → ℤ) (wPoly : Fin m → Polynomial ℤ)
    (hwPoly : evalParamPoly P Polynomial.X (fun i => (n i : Polynomial ℤ)) wPoly = 0) :
    evalParamPoly P a (fun i => (n i : R)) (fun j => Polynomial.aeval a (wPoly j)) = 0 := by
  have hcomm : ∀ Q : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ,
      evalParamPoly Q a (fun i => (n i : R)) (fun j => Polynomial.aeval a (wPoly j)) =
      Polynomial.aeval a (evalParamPoly Q Polynomial.X (fun i => (n i : Polynomial ℤ)) wPoly) := by
    intro Q
    dsimp only [evalParamPoly]
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f s hf =>
      rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases s with
      | none => simp
      | some s' => cases s' <;> simp
  rw [hcomm P, hwPoly, map_zero]

/-- The 3 polynomial equations encoding `PellSingleEq M c n X Y H0 J`. -/
private noncomputable def pellSinglePolyEqs {σ : Type*} (M : ℕ)
    (c n X Y H0 J : MvPolynomial σ ℤ) : List (MvPolynomial σ ℤ) :=
  [ X ^ 2 - ((c ^ M) ^ 2 - 1) * Y ^ 2 - 1,
    X - 1 - (c ^ M - 1) * H0,
    c ^ M * X * Y - n - ((c ^ M) ^ 2 - 1) * J ]

private lemma pellSinglePolyEqs_zero_iff {R : Type*} [CommRing R] {σ : Type*}
    (M : ℕ) (v : σ → R) (c n X Y H0 J : MvPolynomial σ ℤ) :
    (∀ p ∈ pellSinglePolyEqs M c n X Y H0 J, MvPolynomial.aeval v p = 0) ↔
    PellSingleEq M (MvPolynomial.aeval v c) (MvPolynomial.aeval v n)
      (MvPolynomial.aeval v X) (MvPolynomial.aeval v Y)
      (MvPolynomial.aeval v H0) (MvPolynomial.aeval v J) := by
  simp only [pellSinglePolyEqs, PellSingleEq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, map_sub, map_mul, map_pow, map_one, sub_eq_zero]

/-- Pack/unpack a `PellNatWitness R` as a tuple `Fin 18 → R`. -/
private def packPellNatWitness {R : Type*} (w : PellNatWitness R) : Fin 18 → R
  | ⟨0, _⟩ => w.wn.X1
  | ⟨1, _⟩ => w.wn.Y1
  | ⟨2, _⟩ => w.wn.H1
  | ⟨3, _⟩ => w.wn.J1
  | ⟨4, _⟩ => w.wn.X2
  | ⟨5, _⟩ => w.wn.Y2
  | ⟨6, _⟩ => w.wn.H2
  | ⟨7, _⟩ => w.wn.J2
  | ⟨8, _⟩ => w.m
  | ⟨9, _⟩ => w.wm.X1
  | ⟨10, _⟩ => w.wm.Y1
  | ⟨11, _⟩ => w.wm.H1
  | ⟨12, _⟩ => w.wm.J1
  | ⟨13, _⟩ => w.wm.X2
  | ⟨14, _⟩ => w.wm.Y2
  | ⟨15, _⟩ => w.wm.H2
  | ⟨16, _⟩ => w.wm.J2
  | ⟨17, _⟩ => w.Z
  | ⟨n + 18, h⟩ => absurd h (by omega)

private def unpackPellNatWitness {R : Type*} (f : Fin 18 → R) : PellNatWitness R where
  wn := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
  m := f 8
  wm := ⟨f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16⟩
  Z := f 17

private lemma unpack_packPellNatWitness {R : Type*} (w : PellNatWitness R) :
    unpackPellNatWitness (packPellNatWitness w) = w := by
  rcases w with ⟨⟨_, _, _, _, _, _, _, _⟩, _, ⟨_, _, _, _, _, _, _, _⟩, _⟩
  rfl

private lemma pack_unpackPellNatWitness {R : Type*} (f : Fin 18 → R) :
    packPellNatWitness (unpackPellNatWitness f) = f := by
  funext i
  fin_cases i <;> rfl

/-- The 13 polynomial equations encoding `PellNatSystem M a n (unpackPellNatWitness f)`. -/
private noncomputable def pellNatPolyEqs {σ : Type*} (M : ℕ)
    (a n : MvPolynomial σ ℤ) (f : Fin 18 → MvPolynomial σ ℤ) : List (MvPolynomial σ ℤ) :=
  pellSinglePolyEqs M a n (f 0) (f 1) (f 2) (f 3) ++
  pellSinglePolyEqs M (a + n) n (f 4) (f 5) (f 6) (f 7) ++
  pellSinglePolyEqs M a (f 8) (f 9) (f 10) (f 11) (f 12) ++
  pellSinglePolyEqs M (a + f 8) (f 8) (f 13) (f 14) (f 15) (f 16) ++
  [4 * f 0 + 3 * f 1 - 4 * f 8 - (4 * a ^ M - 5) * f 17]

private lemma pellNatPolyEqs_zero_iff {R : Type*} [CommRing R] {σ : Type*}
    (M : ℕ) (v : σ → R) (a n : MvPolynomial σ ℤ) (f : Fin 18 → MvPolynomial σ ℤ) :
    (∀ p ∈ pellNatPolyEqs M a n f, MvPolynomial.aeval v p = 0) ↔
    PellNatSystem M (MvPolynomial.aeval v a) (MvPolynomial.aeval v n)
      (unpackPellNatWitness (fun j => MvPolynomial.aeval v (f j))) := by
  simp only [pellNatPolyEqs, List.mem_append, or_imp, forall_and, pellSinglePolyEqs_zero_iff,
    List.mem_singleton, forall_eq, map_sub, map_add, map_mul, map_pow, map_ofNat, sub_eq_zero,
    PellNatSystem, PellIntSystem, unpackPellNatWitness]
  tauto

/-- Uniform single-fold polynomial builder for any `r : ℕ`, `M : ℕ`, and `T ⊆ ℤ^r` with
`S.IsRETuple (r + r) (signedPreimage T)`. -/
private lemma build_uniform_single_fold_poly (S : SingleFoldReInputs) (M : ℕ)
    {r : ℕ} (T : Set (Fin r → ℤ)) (hT : S.IsRETuple (r + r) (signedPreimage T)) :
    ∃ (m : ℕ) (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ),
      HasUniformIntPolyWitness P T ∧
      ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] (a : R),
        SingleFoldPellInt M a → SingleFoldPellNat M a →
        ¬ IsSquare (algebraMap R (FractionRing R) (a ^ (2 * M) - 1)) →
        SingleFoldPolyDef P a T := by
  classical
  rcases S.single_fold_nat (signedPreimage T) hT with ⟨m₀, P₀, hP₀_in, hP₀_out⟩
  let N := (r + r) + m₀
  let m := N + N * 18
  let eW : Fin N ⊕ (Fin N × Fin 18) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let σ := Option (Fin r ⊕ Fin m)
  let Avar : MvPolynomial σ ℤ := MvPolynomial.X none
  let Xvar : Fin r → MvPolynomial σ ℤ := fun i => MvPolynomial.X (some (Sum.inl i))
  let Nvar : Fin N → MvPolynomial σ ℤ := fun k => MvPolynomial.X (some (Sum.inr (eW (Sum.inl k))))
  let Wvar : Fin N → Fin 18 → MvPolynomial σ ℤ :=
    fun k j => MvPolynomial.X (some (Sum.inr (eW (Sum.inr (k, j)))))
  let P₀_lift : MvPolynomial σ ℤ :=
    MvPolynomial.aeval (Sum.elim
      (fun i : Fin (r + r) => Nvar (finSumFinEquiv (Sum.inl i)))
      (fun j : Fin m₀ => Nvar (finSumFinEquiv (Sum.inr j)))) P₀
  let signEqs : List (MvPolynomial σ ℤ) :=
    (List.finRange r).flatMap fun i =>
      [ Xvar i - (Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) -
                  Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i))))),
        Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) *
        Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))) ]
  let pellEqs : List (MvPolynomial σ ℤ) :=
    (List.finRange N).flatMap fun k => pellNatPolyEqs M Avar (Nvar k) (Wvar k)
  let eqs : List (MvPolynomial σ ℤ) := P₀_lift :: (signEqs ++ pellEqs)
  let Dpoly : MvPolynomial σ ℤ := Avar ^ (2 * M) - 1
  let P : MvPolynomial σ ℤ := combinePolys Dpoly eqs
  have hP₀_eval : ∀ {R : Type u} [CommRing R] (v : σ → R) (Q : MvPolynomial (Fin (r + r) ⊕ Fin m₀) ℤ),
      MvPolynomial.aeval v (MvPolynomial.aeval (Sum.elim
        (fun i : Fin (r + r) => Nvar (finSumFinEquiv (Sum.inl i)))
        (fun j : Fin m₀ => Nvar (finSumFinEquiv (Sum.inr j)))) Q) =
      MvPolynomial.aeval (Sum.elim
        (fun i : Fin (r + r) => v (some (Sum.inr (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))))
        (fun j : Fin m₀ => v (some (Sum.inr (eW (Sum.inl (finSumFinEquiv (Sum.inr j)))))))) Q := by
    intro R _ v Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f s hf =>
      rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases s <;> simp [Nvar]
  have heqs_iff : ∀ {R : Type u} [CommRing R] (a : R) (x : Fin r → R) (w : Fin m → R),
      (∀ eq ∈ eqs, MvPolynomial.aeval (Option.elim' a (Sum.elim x w)) eq = 0) ↔
      (MvPolynomial.aeval (Sum.elim
          (fun i : Fin (r + r) => w (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))
          (fun j : Fin m₀ => w (eW (Sum.inl (finSumFinEquiv (Sum.inr j)))))) P₀ = 0) ∧
      (∀ i : Fin r,
        x i = w (eW (Sum.inl (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))))) -
              w (eW (Sum.inl (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))))) ∧
        w (eW (Sum.inl (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))))) *
        w (eW (Sum.inl (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))))) = 0) ∧
      (∀ k : Fin N,
        PellNatSystem M a (w (eW (Sum.inl k)))
          (unpackPellNatWitness (fun j => w (eW (Sum.inr (k, j)))))) := by
    intro R _ a x w
    simp only [eqs, List.mem_cons, List.mem_append, or_imp, forall_and]
    refine and_congr ?_ (and_congr ?_ ?_)
    · simp only [forall_eq]
      dsimp only [P₀_lift]
      rw [hP₀_eval (Option.elim' a (Sum.elim x w)) P₀]; rfl
    · constructor
      · intro h
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have h1 := h (Xvar i - (Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) -
            Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i))))))
            (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self ..⟩)
          simp only [map_sub, Xvar, Nvar, MvPolynomial.aeval_X, Option.elim'_some,
            Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1
          exact h1
        · have h2 := h (Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) *
            Nvar (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))))
            (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
          simp only [map_mul, Nvar, MvPolynomial.aeval_X, Option.elim'_some, Sum.elim_inr] at h2
          exact h2
      · intro h p hp
        rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
        rcases hpi with rfl | rfl
        · simp only [map_sub, Xvar, Nvar, MvPolynomial.aeval_X, Option.elim'_some,
            Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
          exact h.1 i
        · simp only [map_mul, Nvar, MvPolynomial.aeval_X, Option.elim'_some, Sum.elim_inr]
          exact h.2 i
    · constructor
      · intro h k
        have hk := (pellNatPolyEqs_zero_iff M (Option.elim' a (Sum.elim x w)) Avar (Nvar k) (Wvar k)).mp
          (fun p hp => h p (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩))
        simpa [Avar, Nvar, Wvar] using hk
      · intro h p hp
        rcases List.mem_flatMap.mp hp with ⟨k, _, hpk⟩
        exact (pellNatPolyEqs_zero_iff M (Option.elim' a (Sum.elim x w)) Avar (Nvar k) (Wvar k)).mpr
          (by simpa [Avar, Nvar, Wvar] using h k) p hpk
  -- Same characterization in Type 0 (for Polynomial ℤ witnesses)
  have hP₀_eval0 : ∀ (v : σ → Polynomial ℤ) (Q : MvPolynomial (Fin (r + r) ⊕ Fin m₀) ℤ),
      MvPolynomial.aeval v (MvPolynomial.aeval (Sum.elim
        (fun i : Fin (r + r) => Nvar (finSumFinEquiv (Sum.inl i)))
        (fun j : Fin m₀ => Nvar (finSumFinEquiv (Sum.inr j)))) Q) =
      MvPolynomial.aeval (Sum.elim
        (fun i : Fin (r + r) => v (some (Sum.inr (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))))
        (fun j : Fin m₀ => v (some (Sum.inr (eW (Sum.inl (finSumFinEquiv (Sum.inr j)))))))) Q := by
    intro v Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f s hf =>
      rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases s <;> simp [Nvar]
  have hUnif : HasUniformIntPolyWitness P T := by
    intro n hn
    let pqPair (i : Fin r) : ℕ × ℕ :=
      Classical.choose (single_fold_int_encoding_and_nonsquare_conjunction.{0}.1 (n i))
    have hpqSpec : ∀ i : Fin r,
        ((pqPair i).1 : ℤ) - ((pqPair i).2 : ℤ) = n i ∧ (pqPair i).1 * (pqPair i).2 = 0 :=
      fun i => (Classical.choose_spec (single_fold_int_encoding_and_nonsquare_conjunction.{0}.1 (n i))).1
    let pq : Fin (r + r) → ℕ :=
      fun t => match finSumFinEquiv.symm t with
        | Sum.inl i => (pqPair i).1
        | Sum.inr i => (pqPair i).2
    have hpq_mem : pq ∈ signedPreimage T := by
      show (fun i : Fin r => (pq (finSumFinEquiv (Sum.inl i)) : ℤ) -
          (pq (finSumFinEquiv (Sum.inr i)) : ℤ)) ∈ T
      convert hn using 1
      funext i
      simp only [pq, Equiv.symm_apply_apply]
      exact (hpqSpec i).1
    rcases hP₀_in pq hpq_mem with ⟨w₀, hw₀, _⟩
    let natVal : Fin N → ℕ := fun k =>
      match finSumFinEquiv.symm k with
      | Sum.inl t => pq t
      | Sum.inr j => w₀ j
    let wPoly : Fin m → Polynomial ℤ := fun idx =>
      match eW.symm idx with
      | Sum.inl k => (natVal k : Polynomial ℤ)
      | Sum.inr (k, j) => packPellNatWitness (pellNatWitnessOf M (Polynomial.X : Polynomial ℤ) (natVal k)) j
    refine ⟨wPoly, ?_⟩
    apply combinePolys_eval_zero_of_forall
    intro eq heq
    simp only [eqs, List.mem_cons, List.mem_append] at heq
    rcases heq with rfl | hsign | hpell
    · trans MvPolynomial.aeval (Sum.elim
          (fun i : Fin (r + r) => wPoly (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))
          (fun j : Fin m₀ => wPoly (eW (Sum.inl (finSumFinEquiv (Sum.inr j)))))) P₀
      · exact hP₀_eval0 _ P₀
      · have hcast : (Sum.elim
            (fun i : Fin (r + r) => wPoly (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))
            (fun j : Fin m₀ => wPoly (eW (Sum.inl (finSumFinEquiv (Sum.inr j)))))) =
            fun s => ((Sum.elim (fun i => (pq i : ℤ)) (fun j => (w₀ j : ℤ)) s : ℤ) : Polynomial ℤ) := by
          funext s; cases s <;> simp [wPoly, natVal]
        rw [hcast]
        have hmap : ∀ Q : MvPolynomial (Fin (r + r) ⊕ Fin m₀) ℤ,
            MvPolynomial.aeval (fun s => ((Sum.elim (fun i => (pq i : ℤ)) (fun j => (w₀ j : ℤ)) s : ℤ) : Polynomial ℤ)) Q =
            (MvPolynomial.aeval (Sum.elim (fun i => (pq i : ℤ)) (fun j => (w₀ j : ℤ))) Q : Polynomial ℤ) := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C c => simp
          | add f g hf hg => rw [map_add, map_add, Int.cast_add, hf, hg]
          | mul_X f s hf => rw [map_mul, map_mul, Int.cast_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rw [hmap P₀, hw₀, Int.cast_zero]
    · rcases List.mem_flatMap.mp hsign with ⟨i, _, hpi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
      rcases hpi with rfl | rfl
      · simp only [map_sub, Xvar, Nvar, MvPolynomial.aeval_X, Option.elim'_some,
          Sum.elim_inl, Sum.elim_inr, wPoly, Equiv.symm_apply_apply, natVal, pq, sub_eq_zero]
        exact_mod_cast (hpqSpec i).1.symm
      · simp only [map_mul, Nvar, MvPolynomial.aeval_X, Option.elim'_some,
          Sum.elim_inr, wPoly, Equiv.symm_apply_apply, natVal, pq]
        exact_mod_cast (hpqSpec i).2
    · rcases List.mem_flatMap.mp hpell with ⟨k, _, hpk⟩
      refine (pellNatPolyEqs_zero_iff M _ Avar (Nvar k) (Wvar k)).mpr ?_ eq hpk
      simp only [Avar, Nvar, Wvar, MvPolynomial.aeval_X, Option.elim'_none, Option.elim'_some,
        Sum.elim_inr, wPoly, Equiv.symm_apply_apply]
      rw [unpack_packPellNatWitness]
      exact pellNatSystem_forward M Polynomial.X (natVal k)
  refine ⟨m, P, hUnif, ?_⟩
  intro R _ _ _ a _hInt hNat hNsq
  have hP_iff : ∀ (x : Fin r → R) (w : Fin m → R),
      evalParamPoly P a x w = 0 ↔ ∀ eq ∈ eqs, MvPolynomial.aeval (Option.elim' a (Sum.elim x w)) eq = 0 := by
    intro x w
    exact combinePolys_eq_zero_iff_u Dpoly eqs _ (by simpa [Dpoly, Avar] using hNsq)
  constructor
  · intro n hn
    rcases hUnif n hn with ⟨wPoly, hwPoly⟩
    let wR : Fin m → R := fun j => Polynomial.aeval a (wPoly j)
    have hwR : evalParamPoly P a (fun i => (n i : R)) wR = 0 :=
      evalParamPoly_spec_poly P a n wPoly hwPoly
    refine ⟨wR, hwR, fun w' hw' => ?_⟩
    have h1 := (heqs_iff a (fun i => (n i : R)) wR).mp ((hP_iff _ _).mp hwR)
    have h2 := (heqs_iff a (fun i => (n i : R)) w').mp ((hP_iff _ _).mp hw')
    have hnat1 : ∀ k : Fin N, ∃ v : ℕ, wR (eW (Sum.inl k)) = (v : R) := fun k =>
      hNat.2 _ ⟨_, h1.2.2 k⟩
    have hnat2 : ∀ k : Fin N, ∃ v : ℕ, w' (eW (Sum.inl k)) = (v : R) := fun k =>
      hNat.2 _ ⟨_, h2.2.2 k⟩
    let v1 : Fin N → ℕ := fun k => Classical.choose (hnat1 k)
    let v2 : Fin N → ℕ := fun k => Classical.choose (hnat2 k)
    have hv1 : ∀ k, wR (eW (Sum.inl k)) = (v1 k : R) := fun k => Classical.choose_spec (hnat1 k)
    have hv2 : ∀ k, w' (eW (Sum.inl k)) = (v2 k : R) := fun k => Classical.choose_spec (hnat2 k)
    have hpq_eq : ∀ t : Fin (r + r), v2 (finSumFinEquiv (Sum.inl t)) = v1 (finSumFinEquiv (Sum.inl t)) := by
      have hpair : ∀ i : Fin r,
          (v2 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))),
           v2 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i))))) =
          (v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))),
           v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i))))) := by
        intro i
        rcases single_fold_int_encoding_and_nonsquare_conjunction.{0}.1 (n i) with ⟨pq0, _, hpq0_uniq⟩
        have h1i : ((v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) : ℤ) -
            (v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))) : ℤ) = n i) ∧
            v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) *
            v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))) = 0 := by
          have ⟨hs, hm⟩ := h1.2.1 i
          rw [hv1, hv1] at hs hm
          exact ⟨Int.cast_injective (α := R) (by simpa using hs.symm),
                 Nat.cast_injective (R := R) (by simpa [Nat.cast_mul] using hm)⟩
        have h2i : ((v2 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) : ℤ) -
            (v2 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))) : ℤ) = n i) ∧
            v2 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) *
            v2 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))) = 0 := by
          have ⟨hs, hm⟩ := h2.2.1 i
          rw [hv2, hv2] at hs hm
          exact ⟨Int.cast_injective (α := R) (by simpa using hs.symm),
                 Nat.cast_injective (R := R) (by simpa [Nat.cast_mul] using hm)⟩
        exact (hpq0_uniq _ h2i).trans (hpq0_uniq _ h1i).symm
      intro t
      rcases finSumFinEquiv.surjective t with ⟨i | i, rfl⟩
      · exact congrArg Prod.fst (hpair i)
      · exact congrArg Prod.snd (hpair i)
    have hw0_eq : ∀ j : Fin m₀, v2 (finSumFinEquiv (Sum.inr j)) = v1 (finSumFinEquiv (Sum.inr j)) := by
      let pq1 : Fin (r + r) → ℕ := fun t => v1 (finSumFinEquiv (Sum.inl t))
      have hpq1_mem : pq1 ∈ signedPreimage T := by
        show (fun i : Fin r => (v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))) : ℤ) -
            (v1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i)))) : ℤ)) ∈ T
        convert hn using 1
        funext i
        have ⟨hs, _⟩ := h1.2.1 i
        rw [hv1, hv1] at hs
        exact Int.cast_injective (α := R) (by simpa using hs.symm)
      rcases hP₀_in pq1 hpq1_mem with ⟨w₀, _, hw₀_uniq⟩
      have heval_int : ∀ (f : Fin (r + r) ⊕ Fin m₀ → ℤ) (Q : MvPolynomial (Fin (r + r) ⊕ Fin m₀) ℤ),
          MvPolynomial.aeval (fun s => (f s : R)) Q = 0 → MvPolynomial.aeval f Q = 0 := by
        intro f Q hf
        have hcast : ∀ Q' : MvPolynomial (Fin (r + r) ⊕ Fin m₀) ℤ,
            (MvPolynomial.aeval f Q' : R) = MvPolynomial.aeval (fun s => (f s : R)) Q' := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => rw [map_add, map_add, Int.cast_add, hp, hq]
          | mul_X p s hp => rw [map_mul, map_mul, Int.cast_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact Int.cast_injective (α := R) (by rw [hcast Q, hf, Int.cast_zero])
      have h1_P0 : MvPolynomial.aeval (Sum.elim (fun t => (pq1 t : ℤ))
          (fun j => (v1 (finSumFinEquiv (Sum.inr j)) : ℤ))) P₀ = 0 := by
        apply heval_int _ P₀
        have heq_f : (fun s => ((Sum.elim (fun t => (pq1 t : ℤ))
            (fun j => (v1 (finSumFinEquiv (Sum.inr j)) : ℤ)) s : ℤ) : R)) =
            Sum.elim (fun i => wR (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))
              (fun j => wR (eW (Sum.inl (finSumFinEquiv (Sum.inr j))))) := by
          funext s; cases s <;> simp [pq1, hv1]
        rw [heq_f]; exact h1.1
      have h2_P0 : MvPolynomial.aeval (Sum.elim (fun t => (pq1 t : ℤ))
          (fun j => (v2 (finSumFinEquiv (Sum.inr j)) : ℤ))) P₀ = 0 := by
        apply heval_int _ P₀
        have heq_f : (fun s => ((Sum.elim (fun t => (pq1 t : ℤ))
            (fun j => (v2 (finSumFinEquiv (Sum.inr j)) : ℤ)) s : ℤ) : R)) =
            Sum.elim (fun i => w' (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))
              (fun j => w' (eW (Sum.inl (finSumFinEquiv (Sum.inr j))))) := by
          funext s; cases s with
          | inl t =>
            simp only [Sum.elim_inl, Int.cast_natCast, pq1, hv2]
            rw [hpq_eq t]
          | inr j => simp [hv2]
        rw [heq_f]; exact h2.1
      have hfun_eq : (fun j => v2 (finSumFinEquiv (Sum.inr j))) =
          (fun j => v1 (finSumFinEquiv (Sum.inr j))) :=
        (hw₀_uniq _ h2_P0).trans (hw₀_uniq _ h1_P0).symm
      exact fun j => congrFun hfun_eq j
    have hv_eq : ∀ k : Fin N, v2 k = v1 k := by
      intro k
      rcases finSumFinEquiv.surjective k with ⟨t | j, rfl⟩
      · exact hpq_eq t
      · exact hw0_eq j
    funext idx
    rcases eW.surjective idx with ⟨k | ⟨k, j⟩, rfl⟩
    · rw [hv2 k, hv1 k, hv_eq k]
    · have h1k := h1.2.2 k
      have h2k := h2.2.2 k
      rw [hv1 k] at h1k
      rw [hv2 k, hv_eq k] at h2k
      rcases hNat.1 (v1 k) with ⟨w_u, _, hw_uniq⟩
      have hw_eq : unpackPellNatWitness (fun j' => w' (eW (Sum.inr (k, j')))) =
          unpackPellNatWitness (fun j' => wR (eW (Sum.inr (k, j')))) :=
        (hw_uniq _ h2k).trans (hw_uniq _ h1k).symm
      have hpack := congrArg packPellNatWitness hw_eq
      rw [pack_unpackPellNatWitness, pack_unpackPellNatWitness] at hpack
      exact congrFun hpack j
  · rintro x ⟨w, hw⟩
    have h := (heqs_iff a x w).mp ((hP_iff x w).mp hw)
    have hnat : ∀ k : Fin N, ∃ v : ℕ, w (eW (Sum.inl k)) = (v : R) := fun k =>
      hNat.2 _ ⟨_, h.2.2 k⟩
    let v : Fin N → ℕ := fun k => Classical.choose (hnat k)
    have hv : ∀ k, w (eW (Sum.inl k)) = (v k : R) := fun k => Classical.choose_spec (hnat k)
    let pq : Fin (r + r) → ℕ := fun t => v (finSumFinEquiv (Sum.inl t))
    let w₀ : Fin m₀ → ℕ := fun j => v (finSumFinEquiv (Sum.inr j))
    have hP₀_zero : MvPolynomial.aeval (Sum.elim (fun t => (pq t : ℤ)) (fun j => (w₀ j : ℤ))) P₀ = 0 := by
      apply Int.cast_injective (α := R)
      rw [Int.cast_zero, ← h.1]
      have hcast : ∀ Q : MvPolynomial (Fin (r + r) ⊕ Fin m₀) ℤ,
          (MvPolynomial.aeval (Sum.elim (fun t => (pq t : ℤ)) (fun j => (w₀ j : ℤ))) Q : R) =
          MvPolynomial.aeval (Sum.elim
            (fun i : Fin (r + r) => w (eW (Sum.inl (finSumFinEquiv (Sum.inl i)))))
            (fun j : Fin m₀ => w (eW (Sum.inl (finSumFinEquiv (Sum.inr j)))))) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => rw [map_add, map_add, Int.cast_add, hf, hg]
        | mul_X f s hf =>
          rw [map_mul, map_mul, Int.cast_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          cases s <;> simp [pq, w₀, hv]
      exact hcast P₀
    have hpq_mem : pq ∈ signedPreimage T := by
      by_contra hnot
      exact hP₀_out pq hnot w₀ hP₀_zero
    refine ⟨fun i : Fin r => (pq (finSumFinEquiv (Sum.inl i)) : ℤ) -
        (pq (finSumFinEquiv (Sum.inr i)) : ℤ), hpq_mem, ?_⟩
    funext i
    have ⟨hs, _⟩ := h.2.1 i
    rw [hs, hv, hv]
    simp [pq]

/-- Uniform single-fold undecidable 1-variable polynomial `H` for `U : Set ℕ` (`IsRE U ∧ ¬ IsDecidable U`),
with uniform `ℤ[A]` witnesses and at-most-one-solution promise. -/
private lemma build_nat_undecidable_poly (S : SingleFoldReInputs) (M : ℕ) :
    ∃ (U : Set ℕ) (_ : ¬ S.comp.IsDecidable U) (m : ℕ)
      (H : MvPolynomial (Option (Fin 1 ⊕ Fin m)) ℤ),
      (∀ j : ℕ, j ∈ U → ∃ w : Fin m → Polynomial ℤ,
        evalParamPoly H Polynomial.X (fun _ => (j : Polynomial ℤ)) w = 0) ∧
      ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] (a : R),
        SingleFoldPellInt M a → SingleFoldPellNat M a →
        ¬ IsSquare (algebraMap R (FractionRing R) (a ^ (2 * M) - 1)) →
        (∀ j : ℕ, ∀ w₁ w₂ : Fin m → R,
          evalParamPoly H a (fun _ => (j : R)) w₁ = 0 →
          evalParamPoly H a (fun _ => (j : R)) w₂ = 0 → w₁ = w₂) ∧
        {j : ℕ | ∃ w : Fin m → R, evalParamPoly H a (fun _ => (j : R)) w = 0} = U := by
  classical
  rcases S.comp.exists_undecidable_re with ⟨U, hU_re, hU_undec⟩
  rcases S.single_fold_nat (fun x : Fin 1 → ℕ => x 0 ∈ U) (S.isRETuple_one U hU_re) with
    ⟨m₀, P₀, hP₀_in, hP₀_out⟩
  let m := m₀ + m₀ * 18
  let eW : Fin m₀ ⊕ (Fin m₀ × Fin 18) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let σ := Option (Fin 1 ⊕ Fin m)
  let Avar : MvPolynomial σ ℤ := MvPolynomial.X none
  let Xvar : MvPolynomial σ ℤ := MvPolynomial.X (some (Sum.inl 0))
  let Nvar : Fin m₀ → MvPolynomial σ ℤ := fun k => MvPolynomial.X (some (Sum.inr (eW (Sum.inl k))))
  let Wvar : Fin m₀ → Fin 18 → MvPolynomial σ ℤ :=
    fun k j => MvPolynomial.X (some (Sum.inr (eW (Sum.inr (k, j)))))
  let P₀_lift : MvPolynomial σ ℤ :=
    MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => Xvar) Nvar) P₀
  let pellEqs : List (MvPolynomial σ ℤ) :=
    (List.finRange m₀).flatMap fun k => pellNatPolyEqs M Avar (Nvar k) (Wvar k)
  let eqs : List (MvPolynomial σ ℤ) := P₀_lift :: pellEqs
  let Dpoly : MvPolynomial σ ℤ := Avar ^ (2 * M) - 1
  let H : MvPolynomial σ ℤ := combinePolys Dpoly eqs
  have hP₀_eval : ∀ {R : Type u} [CommRing R] (v : σ → R) (Q : MvPolynomial (Fin 1 ⊕ Fin m₀) ℤ),
      MvPolynomial.aeval v (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => Xvar) Nvar) Q) =
      MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => v (some (Sum.inl 0)))
        (fun k : Fin m₀ => v (some (Sum.inr (eW (Sum.inl k)))))) Q := by
    intro R _ v Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f s hf =>
      rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases s <;> simp [Xvar, Nvar]
  have hP₀_eval0 : ∀ (v : σ → Polynomial ℤ) (Q : MvPolynomial (Fin 1 ⊕ Fin m₀) ℤ),
      MvPolynomial.aeval v (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => Xvar) Nvar) Q) =
      MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => v (some (Sum.inl 0)))
        (fun k : Fin m₀ => v (some (Sum.inr (eW (Sum.inl k)))))) Q := by
    intro v Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f s hf =>
      rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases s <;> simp [Xvar, Nvar]
  have heqs_iff : ∀ {R : Type u} [CommRing R] (a : R) (x : Fin 1 → R) (w : Fin m → R),
      (∀ eq ∈ eqs, MvPolynomial.aeval (Option.elim' a (Sum.elim x w)) eq = 0) ↔
      (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => x 0)
        (fun k : Fin m₀ => w (eW (Sum.inl k)))) P₀ = 0) ∧
      (∀ k : Fin m₀,
        PellNatSystem M a (w (eW (Sum.inl k)))
          (unpackPellNatWitness (fun j => w (eW (Sum.inr (k, j)))))) := by
    intro R _ a x w
    simp only [eqs, List.mem_cons, forall_eq_or_imp]
    refine and_congr ?_ ?_
    · dsimp only [P₀_lift]
      rw [hP₀_eval (Option.elim' a (Sum.elim x w)) P₀]; rfl
    · constructor
      · intro h k
        have hk := (pellNatPolyEqs_zero_iff M (Option.elim' a (Sum.elim x w)) Avar (Nvar k) (Wvar k)).mp
          (fun p hp => h p (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩))
        simpa [Avar, Nvar, Wvar] using hk
      · intro h p hp
        rcases List.mem_flatMap.mp hp with ⟨k, _, hpk⟩
        exact (pellNatPolyEqs_zero_iff M (Option.elim' a (Sum.elim x w)) Avar (Nvar k) (Wvar k)).mpr
          (by simpa [Avar, Nvar, Wvar] using h k) p hpk
  have hUnif : ∀ j : ℕ, j ∈ U → ∃ w : Fin m → Polynomial ℤ,
      evalParamPoly H Polynomial.X (fun _ => (j : Polynomial ℤ)) w = 0 := by
    intro j hj
    rcases hP₀_in (fun _ => j) hj with ⟨w₀, hw₀, _⟩
    let wPoly : Fin m → Polynomial ℤ := fun idx =>
      match eW.symm idx with
      | Sum.inl k => (w₀ k : Polynomial ℤ)
      | Sum.inr (k, i) => packPellNatWitness (pellNatWitnessOf M Polynomial.X (w₀ k)) i
    refine ⟨wPoly, ?_⟩
    apply combinePolys_eval_zero_of_forall
    intro eq heq
    simp only [eqs, List.mem_cons] at heq
    rcases heq with rfl | hpell
    · trans MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (j : Polynomial ℤ))
          (fun k : Fin m₀ => wPoly (eW (Sum.inl k)))) P₀
      · exact hP₀_eval0 _ P₀
      · have hcast : (Sum.elim (fun _ : Fin 1 => (j : Polynomial ℤ))
            (fun k : Fin m₀ => wPoly (eW (Sum.inl k)))) =
            fun s => ((Sum.elim (fun _ : Fin 1 => (j : ℤ)) (fun k => (w₀ k : ℤ)) s : ℤ) : Polynomial ℤ) := by
          funext s; cases s <;> simp [wPoly]
        rw [hcast]
        have hmap : ∀ Q : MvPolynomial (Fin 1 ⊕ Fin m₀) ℤ,
            MvPolynomial.aeval (fun s =>
              ((Sum.elim (fun _ : Fin 1 => (j : ℤ)) (fun k => (w₀ k : ℤ)) s : ℤ) : Polynomial ℤ)) Q =
            (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (j : ℤ)) (fun k => (w₀ k : ℤ))) Q : Polynomial ℤ) := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C c => simp
          | add f g hf hg => rw [map_add, map_add, Int.cast_add, hf, hg]
          | mul_X f s hf => rw [map_mul, map_mul, Int.cast_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rw [hmap P₀, hw₀, Int.cast_zero]
    · rcases List.mem_flatMap.mp hpell with ⟨k, _, hpk⟩
      refine (pellNatPolyEqs_zero_iff M _ Avar (Nvar k) (Wvar k)).mpr ?_ eq hpk
      simp only [Avar, Nvar, Wvar, MvPolynomial.aeval_X, Option.elim'_none, Option.elim'_some,
        Sum.elim_inr, wPoly, Equiv.symm_apply_apply]
      rw [unpack_packPellNatWitness]
      exact pellNatSystem_forward M Polynomial.X (w₀ k)
  refine ⟨U, hU_undec, m, H, hUnif, ?_⟩
  intro R _ _ _ a _hInt hNat hNsq
  have hP_iff : ∀ (j : ℕ) (w : Fin m → R),
      evalParamPoly H a (fun _ => (j : R)) w = 0 ↔
      ∀ eq ∈ eqs, MvPolynomial.aeval (Option.elim' a (Sum.elim (fun _ => (j : R)) w)) eq = 0 := by
    intro j w
    exact combinePolys_eq_zero_iff_u Dpoly eqs _ (by simpa [Dpoly, Avar] using hNsq)
  have hsol_in : ∀ (j : ℕ) (w : Fin m → R),
      evalParamPoly H a (fun _ => (j : R)) w = 0 →
      j ∈ U ∧ ∃ w₀ : Fin m₀ → ℕ,
        MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (j : ℤ)) (fun k => (w₀ k : ℤ))) P₀ = 0 ∧
        (∀ k, w (eW (Sum.inl k)) = (w₀ k : R)) ∧
        (∀ k, PellNatSystem M a (w₀ k : R) (unpackPellNatWitness (fun i => w (eW (Sum.inr (k, i)))))) := by
    intro j w hw
    have h := (heqs_iff a (fun _ => (j : R)) w).mp ((hP_iff j w).mp hw)
    have hnat : ∀ k : Fin m₀, ∃ v : ℕ, w (eW (Sum.inl k)) = (v : R) := fun k =>
      hNat.2 _ ⟨_, h.2 k⟩
    let w₀ : Fin m₀ → ℕ := fun k => Classical.choose (hnat k)
    have hw₀_eq : ∀ k, w (eW (Sum.inl k)) = (w₀ k : R) := fun k => Classical.choose_spec (hnat k)
    have hP₀_0 : MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (j : ℤ)) (fun k => (w₀ k : ℤ))) P₀ = 0 := by
      apply Int.cast_injective (α := R)
      rw [Int.cast_zero, ← h.1]
      have hcast : ∀ Q : MvPolynomial (Fin 1 ⊕ Fin m₀) ℤ,
          (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (j : ℤ)) (fun k => (w₀ k : ℤ))) Q : R) =
          MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (j : R))
            (fun k : Fin m₀ => w (eW (Sum.inl k)))) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => rw [map_add, map_add, Int.cast_add, hf, hg]
        | mul_X f s hf =>
          rw [map_mul, map_mul, Int.cast_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          cases s <;> simp [hw₀_eq]
      exact hcast P₀
    have hjU : j ∈ U := by
      by_contra hnot
      exact hP₀_out (fun _ => j) hnot w₀ hP₀_0
    exact ⟨hjU, w₀, hP₀_0, hw₀_eq, fun k => by rw [← hw₀_eq k]; exact h.2 k⟩
  constructor
  · intro j w₁ w₂ hw₁ hw₂
    rcases hsol_in j w₁ hw₁ with ⟨hjU, v₁, hv₁_0, hv₁_eq, hv₁_nat⟩
    rcases hsol_in j w₂ hw₂ with ⟨_, v₂, hv₂_0, hv₂_eq, hv₂_nat⟩
    rcases hP₀_in (fun _ => j) hjU with ⟨w₀, _, hw₀_uniq⟩
    have hv_eq : v₁ = v₂ := (hw₀_uniq v₁ hv₁_0).trans (hw₀_uniq v₂ hv₂_0).symm
    subst hv_eq
    funext idx
    rcases eW.surjective idx with ⟨k | ⟨k, i⟩, rfl⟩
    · rw [hv₁_eq k, hv₂_eq k]
    · rcases hNat.1 (v₁ k) with ⟨wu, _, hwu_uniq⟩
      have heq : unpackPellNatWitness (fun i' => w₁ (eW (Sum.inr (k, i')))) =
          unpackPellNatWitness (fun i' => w₂ (eW (Sum.inr (k, i')))) :=
        (hwu_uniq _ (hv₁_nat k)).trans (hwu_uniq _ (hv₂_nat k)).symm
      have hpack := congrArg packPellNatWitness heq
      rw [pack_unpackPellNatWitness, pack_unpackPellNatWitness] at hpack
      exact congrFun hpack i
  · ext j
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw⟩; exact (hsol_in j w hw).1
    · intro hjU
      rcases hUnif j hjU with ⟨wPoly, hwPoly⟩
      exact ⟨fun idx => Polynomial.aeval a (wPoly idx), by
        simpa only [Int.cast_natCast] using
          evalParamPoly_spec_poly H a (fun _ => (j : ℤ)) wPoly
            (by simpa only [Int.cast_natCast] using hwPoly)⟩

/-- Pulling back `LaurentEmbeddable` to any unital subring `R ≤ A`. -/
private lemma laurentEmbeddable_subring {A : Type u} [CommRing A]
    (R : Subring A) (a : R) (hA : LaurentEmbeddable A a.1) :
    LaurentEmbeddable R a := by
  classical
  intro S haS
  have ha_img : a.1 ∈ S.image Subtype.val := Finset.mem_image_of_mem Subtype.val haS
  rcases hA (S.image Subtype.val) ha_img with ⟨K, _, _, _, B, φ, haB, hSB, hφ_inj, hnc⟩
  let B' : Subring R := B.comap R.subtype
  have haB' : a ∈ B' := haB
  let incl : B' →+* B :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hincl_inj : Function.Injective incl := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : B => z.1) h))
  refine ⟨K, inferInstance, inferInstance, inferInstance, B', φ.comp incl, haB',
    fun x hx => hSB x.1 (Finset.mem_image_of_mem Subtype.val hx),
    hφ_inj.comp hincl_inj, hnc⟩

/-! ### Theorem 1.3: Uniform Single-Fold Arithmetic on Laurent Rings, Curves, and F.G. Domains -/

/-- Theorem 1.3 (Theorems 5.1, 5.2 and Corollary 5.3 — Uniform single-fold Diophantine
arithmetic on Laurent-embeddable domains, affine curves, and finitely generated domains). -/
theorem thm_1_3_uniform_single_fold_laurent_curves_and_fg_domains
    (S : SingleFoldReInputs) (G : CurveAndFieldH10Inputs.{u} S) :
    ((∀ {r : ℕ} (T : Set (Fin r → ℤ)), 1 ≤ r → S.IsRETuple (r + r) (signedPreimage T) →
        ∃ (m : ℕ) (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ),
          HasUniformIntPolyWitness P T ∧
          ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] (a : R),
            LaurentEmbeddable R a → SingleFoldPolyDef P a T) ∧
      ∃ (m : ℕ) (H : MvPolynomial (Option (Fin 1 ⊕ Fin m)) ℤ),
        ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] (a : R),
          LaurentEmbeddable R a →
          (∀ j : ℕ, ∀ w₁ w₂ : Fin m → R,
            evalParamPoly H a (fun _ => (j : R)) w₁ = 0 →
            evalParamPoly H a (fun _ => (j : R)) w₂ = 0 → w₁ = w₂) ∧
          ¬ S.comp.IsDecidable
            {j : ℕ | ∃ w : Fin m → R, evalParamPoly H a (fun _ => (j : R)) w = 0}) ∧
    (∀ (C : G.CurveModel) (M : ℕ), 2 * G.curvePunctures C + 2 * G.curveGenus C < M →
      ∀ {r : ℕ} (T : Set (Fin r → ℤ)), 1 ≤ r → S.IsRETuple (r + r) (signedPreimage T) →
        ∃ (m : ℕ) (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ),
          HasUniformIntPolyWitness P T ∧
          ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] (a : R),
            G.CurveEmbeddable C R a → SingleFoldPolyDef P a T) ∧
    (∀ D : G.FGDomain,
      ∃ M : ℕ, 4 ≤ M ∧
        ∀ (R : Subring (G.fgRing D)) (a : R),
          (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval a.1 P ≠ 0) →
          SingleFoldPellInt M a ∧ SingleFoldPellNat M a ∧
          ¬ IsSquare (algebraMap R (FractionRing R) (a ^ (2 * M) - 1))) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro r T _ hT
    rcases build_uniform_single_fold_poly S 4 T hT with ⟨m, P, hUnif, hDef⟩
    refine ⟨m, P, hUnif, fun {R} _ _ _ a hL => ?_⟩
    rcases thm_laurent_two_pell_single_fold_Z_and_N a hL with ⟨hInt, hNat, hNsq⟩
    exact hDef a hInt hNat hNsq
  · rcases build_nat_undecidable_poly S 4 with ⟨U, hU_undec, m, H, _, hH⟩
    refine ⟨m, H, fun {R} _ _ _ a hL => ?_⟩
    rcases thm_laurent_two_pell_single_fold_Z_and_N a hL with ⟨hInt, hNat, hNsq⟩
    rcases hH a hInt hNat hNsq with ⟨huniq, hset⟩
    exact ⟨huniq, hset.symm ▸ hU_undec⟩
  · intro C M hM r T _ hT
    rcases build_uniform_single_fold_poly S M T hT with ⟨m, P, hUnif, hDef⟩
    refine ⟨m, P, hUnif, fun {R} _ _ _ a hC => ?_⟩
    rcases G.curve_two_pell_converse C R a M hC hM with ⟨hInt, hNat, hNsq⟩
    exact hDef a hInt hNat hNsq
  · intro D
    rcases G.fg_domain_curves D with ⟨ι, hFin, Cs, hCs⟩
    let M : ℕ := max 4 (Finset.univ.sup (fun i : ι => 2 * G.curvePunctures (Cs i) + 2 * G.curveGenus (Cs i)) + 1)
    refine ⟨M, le_max_left _ _, fun R a ha => ?_⟩
    rcases hCs a.1 ha with ⟨i, hi⟩
    have hsub : G.CurveEmbeddable (Cs i) R a := G.curve_embed_subring (Cs i) (G.fgRing D) R a hi
    have hM_gt : 2 * G.curvePunctures (Cs i) + 2 * G.curveGenus (Cs i) < M := by
      have hle : 2 * G.curvePunctures (Cs i) + 2 * G.curveGenus (Cs i) ≤
          Finset.univ.sup (fun j : ι => 2 * G.curvePunctures (Cs j) + 2 * G.curveGenus (Cs j)) :=
        Finset.le_sup (f := fun j : ι => 2 * G.curvePunctures (Cs j) + 2 * G.curveGenus (Cs j))
          (Finset.mem_univ i)
      exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
    exact G.curve_two_pell_converse (Cs i) R a M hsub hM_gt

/-! ### Theorem 1.4: Sharp Period-Ring Dichotomy and Finite Adjunctions -/

/-- Theorem 1.4 (Theorem 6.1 and Appendix A Theorem A.1 — Sharp parameter dichotomy across
period rings, uniform `M = 4` single-fold undecidability across every unital subring of
`P[1/π]`, and stability under arbitrary finite complex adjunctions `P_z~` with
`M(z) = 3 n B + 3`). -/
theorem thm_1_4_sharp_period_ring_dichotomy_and_adjunctions
    (C : CMPeriodRingInputs.{u}) (S : SingleFoldReInputs) (G : CurveAndFieldH10Inputs.{u} S) :
    ((S.comp.IsDecidable {n : ℕ | ∃ c : G.AlgSystemCode, G.algSysEncode c = n ∧ G.algSysSolComplex c} ∧
      S.comp.IsDecidable {n : ℕ | ∃ c : G.AlgSystemCode, G.algSysEncode c = n ∧ G.algSysSolReal c}) ∧
     (∀ {K E : Type u} [Field K] [CommRing E] [Algebra K E] (R : Subalgebra K E) {n : ℕ}
        (fs : Finset (MvPolynomial (Fin n) K)),
        (PolySystemHasSol (E := E) fs → PolySystemHasSol (E := K) fs) →
        (PolySystemHasSol (E := R) fs ↔ PolySystemHasSol (E := K) fs))) ∧
    ((∀ (R : Subring C.Ploc) (a : R),
        (∀ c : C.k, algebraMap C.k C.F c ≠ (a.1 : C.F)) →
        SingleFoldPellInt 4 a ∧ SingleFoldPellNat 4 a) ∧
      ∃ (m : ℕ) (H : MvPolynomial (Option (Fin 1 ⊕ Fin m)) ℤ),
        ∀ (R : Subring C.Ploc) (a : R),
          (∀ c : C.k, algebraMap C.k C.F c ≠ (a.1 : C.F)) →
          (∀ j : ℕ, ∀ w₁ w₂ : Fin m → R,
            evalParamPoly H a (fun _ => (j : R)) w₁ = 0 →
            evalParamPoly H a (fun _ => (j : R)) w₂ = 0 → w₁ = w₂) ∧
          ¬ S.comp.IsDecidable
            {j : ℕ | ∃ w : Fin m → R, evalParamPoly H a (fun _ => (j : R)) w = 0}) ∧
    (∀ Z : Type u,
      let Mz : ℕ := 3 * G.adjDegree Z * G.adjWidthBound Z + 3
      4 ≤ Mz ∧
      ∀ (R : Subring (G.AdjunctionRing Z)) (a : R),
        (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval a.1 P ≠ 0) →
        SingleFoldPellInt Mz a ∧ SingleFoldPellNat Mz a ∧
        ¬ IsSquare (algebraMap R (FractionRing R) (a ^ (2 * Mz) - 1))) := by
  have h13 := thm_1_3_uniform_single_fold_laurent_curves_and_fg_domains S G
  have hchar_Ploc : CharZero C.Ploc := by
    have hinj : Function.Injective (algebraMap C.k C.Ploc) := fun x y h =>
      (algebraMap C.k C.F).injective (congrArg Subtype.val h)
    exact charZero_of_injective_algebraMap hinj
  refine ⟨⟨⟨G.algSysComplex_decidable, G.algSysReal_decidable⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro K E _ _ _ R n fs hdesc
    constructor
    · rintro ⟨x, hx⟩
      apply hdesc
      refine ⟨fun i => (x i : E), fun f hf => ?_⟩
      have hmap : ∀ q : MvPolynomial (Fin n) K, MvPolynomial.aeval (fun i => (x i : E)) q =
          (MvPolynomial.aeval x q : E) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
        | mul_X p i hp => rw [map_mul, map_mul, Subalgebra.coe_mul, hp]; simp
      rw [hmap f, hx f hf]; rfl
    · rintro ⟨x, hx⟩
      refine ⟨fun i => algebraMap K R (x i), fun f hf => ?_⟩
      change MvPolynomial.aeval (algebraMap K R ∘ x) f = 0
      rw [MvPolynomial.aeval_algebraMap_apply, hx f hf, map_zero]
  · intro R a ha
    have hL : LaurentEmbeddable R a :=
      laurentEmbeddable_subring R a (C.laurent_embed a.1 ha)
    have hRes := thm_laurent_two_pell_single_fold_Z_and_N a hL
    exact ⟨hRes.1, hRes.2.1⟩
  · rcases h13.1.2 with ⟨m, H, hH⟩
    refine ⟨m, H, fun R a ha => ?_⟩
    exact hH a (laurentEmbeddable_subring R a (C.laurent_embed a.1 ha))
  · intro Z
    dsimp only
    have hdeg := G.adjDegree_pos Z
    have hwid := G.adjWidthBound_ge_two Z
    refine ⟨by nlinarith, fun R a ha => ?_⟩
    rcases G.adj_curve_embed Z a.1 ha with ⟨Cv, m, hm1, hmn, hs, hg, hC⟩
    have hbd := single_fold_int_encoding_and_nonsquare_conjunction.{0}.2.2.2.2.2
      m (G.adjDegree Z) (G.adjWidthBound Z) (G.curvePunctures Cv) (G.curveGenus Cv)
      hm1 hmn hwid hs hg
    have hsub : G.CurveEmbeddable Cv R a := G.curve_embed_subring Cv (G.AdjunctionRing Z) R a hC
    exact G.curve_two_pell_converse Cv R a (3 * G.adjDegree Z * G.adjWidthBound Z + 3) hsub hbd.1

/-! ### Theorem 1.5: Parameter-Free `∀∃⁺` Undecidability and Field `H10` -/

/-- Theorem 1.5 (Theorems 6.2, 6.3 and Appendix B Theorem B.1 — Parameter-free `∀∃⁺`
undecidability on all four whole rings, arbitrary-pair single-equation undecidability over
general function fields and `F`, and exact one-parameter solvability equivalence
`H10(F; π) ↔ H10(k(t); t)`). -/
theorem thm_1_5_ae_undecidability_and_field_h10
    (I : PureTransInputs.{u}) (C : CMPeriodRingInputs.{u})
    (S : SingleFoldReInputs) (G : CurveAndFieldH10Inputs.{u} S) :
    ((∀ {r : ℕ} (T : Set (Fin r → ℤ)), 1 ≤ r → S.IsRETuple (r + r) (signedPreimage T) →
        ∃ (m : ℕ) (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ),
          ∀ (R : Subring C.Ploc), (⟨(C.piVal : C.F), C.P_le_Ploc C.piVal.2⟩ : C.Ploc) ∈ R →
            ParamFreeAEDef (R := R) P T) ∧
      ∃ (m : ℕ) (H : MvPolynomial (Option (Fin 1 ⊕ Fin m)) ℤ),
        ∀ (R : Subring C.Ploc), (⟨(C.piVal : C.F), C.P_le_Ploc C.piVal.2⟩ : C.Ploc) ∈ R →
          ¬ S.comp.IsDecidable
            {j : ℕ | ∀ a : R, ∃ w : Fin m → R, evalParamPoly H a (fun _ => (j : R)) w = 0}) ∧
    (∀ (X : G.FGFunctionField) (L : Type u) [Field L] [Algebra (G.ffField X) L]
      (a b : G.ffField X),
      IsPurelyTranscendental (G.ffField X) L →
      AlgebraicIndependent (G.ffBase X) (fun t : Bool => if t then a else b) →
      ∃ (n : ℕ) (p : MvPolynomial (Fin 3 ⊕ Fin n) ℤ),
        ¬ S.comp.IsDecidable
          {j : ℕ | SingleParamEqHasSol (E := L) p
            ![algebraMap (G.ffField X) L a, algebraMap (G.ffField X) L b, (j : L)]}) ∧
    (let Kpi : IntermediateField I.k I.F := IntermediateField.adjoin I.k ({I.piVal} : Set I.F)
     IsPurelyTranscendental Kpi I.F ∧
     ∀ {n : ℕ} (fs : Finset (MvPolynomial (Fin n) Kpi)),
       PolySystemHasSol (E := I.F) fs ↔ PolySystemHasSol (E := Kpi) fs) := by
  have : CharZero C.Ploc := charZero_of_injective_algebraMap (R := C.k) fun x y h =>
    (algebraMap C.k C.F).injective (congrArg Subtype.val h)
  let piPloc : C.Ploc := ⟨(C.piVal : C.F), C.P_le_Ploc C.piVal.2⟩
  have hpi_laurent : LaurentEmbeddable C.Ploc piPloc :=
    C.laurent_embed piPloc C.pi_transcendental
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro r T hr hT
    rcases (thm_1_3_uniform_single_fold_laurent_curves_and_fg_domains S G).1.1 T hr hT with
      ⟨m, P, hUnif, hDef⟩
    refine ⟨m, P, fun R hpi => ?_⟩
    let piR : R := ⟨piPloc, hpi⟩
    have hL : LaurentEmbeddable R piR := laurentEmbeddable_subring R piR hpi_laurent
    have hSpec := (hDef piR hL).2
    exact parameter_free_ae_transfer_and_poly_pell_descent.1 P T piR hUnif hSpec
  · rcases build_nat_undecidable_poly S 4 with ⟨U, hU_undec, m, H, hUnif, hH⟩
    refine ⟨m, H, fun R hpi => ?_⟩
    let piR : R := ⟨piPloc, hpi⟩
    have hL : LaurentEmbeddable R piR := laurentEmbeddable_subring R piR hpi_laurent
    rcases thm_laurent_two_pell_single_fold_Z_and_N piR hL with ⟨hInt, hNat, hNsq⟩
    have hset_pi := (hH piR hInt hNat hNsq).2
    have hset_ae : {j : ℕ | ∀ a : R, ∃ w : Fin m → R,
        evalParamPoly H a (fun _ => (j : R)) w = 0} = U := by
      ext j
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hall
        have : j ∈ {k : ℕ | ∃ w : Fin m → R, evalParamPoly H piR (fun _ => (k : R)) w = 0} :=
          hall piR
        exact hset_pi ▸ this
      · intro hjU a
        rcases hUnif j hjU with ⟨wPoly, hwPoly⟩
        exact ⟨fun idx => Polynomial.aeval a (wPoly idx), by
          simpa only [Int.cast_natCast] using
            evalParamPoly_spec_poly H a (fun _ => (j : ℤ)) wPoly
              (by simpa only [Int.cast_natCast] using hwPoly)⟩
    exact hset_ae.symm ▸ hU_undec
  · intro X L _ _ a b hPT hind
    rcases S.comp.exists_undecidable_re with ⟨U, hU_re, hU_undec⟩
    rcases G.arbitrary_pair_single_eq_reduction X a b hind U hU_re with ⟨n, p, hp⟩
    have hcz : CharZero (G.ffField X) :=
      charZero_of_injective_algebraMap (algebraMap (G.ffBase X) (G.ffField X)).injective
    have hset : {j : ℕ | SingleParamEqHasSol (E := L) p
        ![algebraMap (G.ffField X) L a, algebraMap (G.ffField X) L b, (j : L)]} = U := by
      ext j
      simp only [Set.mem_ofPred_eq]
      let pj : MvPolynomial (Fin n) (G.ffField X) :=
        MvPolynomial.aeval (Sum.elim (fun t : Fin 3 => MvPolynomial.C (![a, b, (j : G.ffField X)] t))
          (fun i : Fin n => MvPolynomial.X i)) p
      have hL_iff : SingleParamEqHasSol (E := L) p
          ![algebraMap (G.ffField X) L a, algebraMap (G.ffField X) L b, (j : L)] ↔
          PolySystemHasSol (E := L) {pj} := by
        simp only [SingleParamEqHasSol, PolySystemHasSol, Finset.mem_singleton, forall_eq]
        refine exists_congr fun x => ?_
        have hcomm : ∀ q : MvPolynomial (Fin 3 ⊕ Fin n) ℤ,
            MvPolynomial.aeval x (MvPolynomial.aeval
              (Sum.elim (fun t : Fin 3 => MvPolynomial.C (![a, b, (j : G.ffField X)] t))
                (fun i : Fin n => MvPolynomial.X i)) q) =
            MvPolynomial.aeval (Sum.elim
              ![algebraMap (G.ffField X) L a, algebraMap (G.ffField X) L b, (j : L)] x) q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c => simp
          | add f g hf hg => simp [map_add, hf, hg]
          | mul_X f s hf =>
            simp only [map_mul, hf, MvPolynomial.aeval_X]
            cases s with
            | inl t => fin_cases t <;> simp
            | inr i => simp
        rw [hcomm p]
      have hFF_iff : SingleParamEqHasSol (E := G.ffField X) p ![a, b, (j : G.ffField X)] ↔
          PolySystemHasSol (E := G.ffField X) {pj} := by
        simp only [SingleParamEqHasSol, PolySystemHasSol, Finset.mem_singleton, forall_eq]
        refine exists_congr fun x => ?_
        have hcomm : ∀ q : MvPolynomial (Fin 3 ⊕ Fin n) ℤ,
            MvPolynomial.aeval x (MvPolynomial.aeval
              (Sum.elim (fun t : Fin 3 => MvPolynomial.C (![a, b, (j : G.ffField X)] t))
                (fun i : Fin n => MvPolynomial.X i)) q) =
            MvPolynomial.aeval (Sum.elim ![a, b, (j : G.ffField X)] x) q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c => simp
          | add f g hf hg => simp [map_add, hf, hg]
          | mul_X f s hf =>
            simp only [map_mul, hf, MvPolynomial.aeval_X]
            cases s with
            | inl t => fin_cases t <;> simp
            | inr i => simp
        rw [hcomm p]
      have hinf_ff : Infinite (G.ffField X) :=
        Infinite.of_injective (Nat.cast : ℕ → G.ffField X) (@Nat.cast_injective _ _ hcz)
      have hspec := @purely_transcendental_specialization_and_equiv (G.ffField X) L _
        hinf_ff _ _ n {pj} hPT
      rw [hL_iff, hspec, ← hFF_iff, ← hp j]
    exact ⟨n, p, hset.symm ▸ hU_undec⟩
  · dsimp only
    rcases I.pi_stage with ⟨Vpi, hVpi_eq, hVpi_h1⟩
    rcases (thm_1_1_pure_transcendence_hodge_jumps_and_mixed_tate I).2.1 Vpi with
      ⟨_, Kstar, _, _, _, hdvd, hPT⟩
    rw [hVpi_h1] at hdvd
    have hfr : Module.finrank (I.stageField Vpi) Kstar = 1 := Nat.dvd_one.mp hdvd
    have hKeq : Kstar.restrictScalars I.k = IntermediateField.adjoin I.k ({I.piVal} : Set I.F) := by
      rw [← hVpi_eq]
      apply le_antisymm
      · intro x hx
        have htop : Kstar = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfr
        have hxbot : x ∈ (⊥ : IntermediateField (I.stageField Vpi) I.F) := htop ▸ hx
        rcases IntermediateField.mem_bot.mp hxbot with ⟨c, hc⟩
        exact hc ▸ c.2
      · intro x hx
        exact Kstar.algebraMap_mem ⟨x, hx⟩
    have hPT' : IsPurelyTranscendental (IntermediateField.adjoin I.k ({I.piVal} : Set I.F)) I.F :=
      hKeq ▸ hPT
    have hcz : CharZero (IntermediateField.adjoin I.k ({I.piVal} : Set I.F)) :=
      charZero_of_injective_algebraMap
        (algebraMap I.k (IntermediateField.adjoin I.k ({I.piVal} : Set I.F))).injective
    have hinf_kpi : Infinite (IntermediateField.adjoin I.k ({I.piVal} : Set I.F)) :=
      Infinite.of_injective (Nat.cast : ℕ → IntermediateField.adjoin I.k ({I.piVal} : Set I.F))
        (@Nat.cast_injective _ _ hcz)
    exact ⟨hPT', fun {n} fs =>
      @purely_transcendental_specialization_and_equiv _ I.F _
        hinf_kpi _ _ n fs hPT'⟩

end PeriodFieldH10

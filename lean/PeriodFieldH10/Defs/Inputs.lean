/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core

/-!
# Explicit External-Input Interfaces for Period Field Structure and Hilbert's Tenth Problem

Minimal, non-circular typed interfaces packaging the cited algebraic-geometry, mixed-Hodge,
Mumford--Tate, Shimura--Taniyama, single-fold Diophantine, and function-field inputs
(`OAI-M`, `OAI-ZP`, `OAI-SF`, `Goe26NP`, `Bor91`, `Mil17`, `Ros61`, `Shi98`, `KR92`, `Eis04`):

1. `PureTransInputs` and `MTFamilyInputs` (Sections 2--3: finite-stage Mumford--Tate
   torsors, Hodge-cocharacter jump bounds `D(V)`, and connected-kernel rational sections).
2. `CMPeriodRingInputs` (Section 4: polynomial and Laurent big-cell embeddings, Rosenlicht
   character weights, and Shimura--Taniyama weight-1 CM periods).
3. `SingleFoldReInputs` (Section 5--6: single-fold Diophantine representations over `ℕ`).
4. `CurveAndFieldH10Inputs` (Section 5.2, Section 6.1, & Appendices A--B: affine-curve
   two-Pell converse for `M > 2s + 2g`, finite-type and finite-adjunction curve
   presentations, Nullstellensatz/Tarski decidability over `k` and `ℝ_alg`, and
   Bertini/Albanese/Tsen conic-test setup over finitely generated function fields).

Concrete non-vacuity witnesses inhabiting all structures are proved unconditionally
in `PeriodFieldH10.Paper.NonVacuity`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open scoped BigOperators

/-! ### 1. Finite-Stage Mumford--Tate & Mixed Tate Inputs (`PureTransInputs`, `MTFamilyInputs`) -/

/-- External algebraic-geometry and mixed-Hodge inputs for global pure transcendence of
the period field `F / k` (Sections 2--3): finite comparison stages `k(B_V)`, uniform
Hodge-cocharacter index bounds `D(V)`, connected-kernel rational sections (Lemma 3.2),
and the `D = 1` Kummer base stages. -/
structure PureTransInputs where
  k : Type u
  [instFieldK : Field k]
  [instCharZeroK : CharZero k]
  [instAlgClosedK : IsAlgClosed k]
  F : Type u
  [instFieldF : Field F]
  [instAlgKF : Algebra k F]
  piVal : F
  log2Val : F
  logPrime : ℕ → F
  Stage : Type u
  stageField : Stage → IntermediateField k F
  hodgeIndex : Stage → ℕ
  hodgeIndex_pos : ∀ V : Stage, 0 < hodgeIndex V
  stage_exhaust : ∀ x : F, ∃ V : Stage, x ∈ stageField V
  stage_directed :
    ∀ V₁ V₂ : Stage, ∃ W : Stage, stageField V₁ ≤ stageField W ∧ stageField V₂ ≤ stageField W
  stage_hodge_jump :
    ∀ V W : Stage, stageField V ≤ stageField W →
      ∃ K' : IntermediateField (stageField V) F,
        IsRelAlgClosedIn (K'.restrictScalars k) (stageField W) ∧
        Module.Finite (stageField V) K' ∧
        Module.finrank (stageField V) K' ∣ hodgeIndex V
  stage_countable_cofinal :
    ∀ V₀ : Stage, ∃ seq : ℕ → Stage,
      seq 0 = V₀ ∧
      (∀ m : ℕ, stageField (seq m) ≤ stageField (seq (m + 1))) ∧
      (⨆ m : ℕ, stageField (seq m)) = ⊤
  conn_kernel_pure_trans :
    ∀ (V₁ V₂ : Stage) (K₁ : IntermediateField (stageField V₁) F)
      (K₂ : IntermediateField (stageField V₂) F),
      Module.Finite (stageField V₁) K₁ →
      Module.Finite (stageField V₂) K₂ →
      K₁.restrictScalars k ≤ K₂.restrictScalars k →
      IsRelAlgClosed (K₁.restrictScalars k) →
      IsRelAlgClosed (K₂.restrictScalars k) →
      ∃ B : Set F, B.Countable ∧
        IsStepPureTransBasis (K₁.restrictScalars k) (K₂.restrictScalars k) B
  bot_stage :
    ∃ Vbot : Stage, stageField Vbot = ⊥ ∧ hodgeIndex Vbot = 1
  base_kummer_stage :
    ∃ V₀ : Stage,
      stageField V₀ = IntermediateField.adjoin k ({piVal, log2Val} : Set F) ∧
      hodgeIndex V₀ = 1 ∧
      AlgebraicIndependent k (fun b : Bool => if b then piVal else log2Val)
  pi_stage :
    ∃ Vpi : Stage,
      stageField Vpi = IntermediateField.adjoin k ({piVal} : Set F) ∧
      hodgeIndex Vpi = 1
  kummer_primes_indep :
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      AlgebraicIndependent k (fun x : Option S => Option.elim' piVal (fun p => logPrime p.1) x)

attribute [instance] PureTransInputs.instFieldK PureTransInputs.instCharZeroK
  PureTransInputs.instAlgClosedK PureTransInputs.instFieldF PureTransInputs.instAlgKF

/-- Directed family of Tate-augmented mixed Tate stages inside a `PureTransInputs` model
(Section 3.4: e.g. `F_MT(ℚ)` or `F_MT`). -/
structure MTFamilyInputs (I : PureTransInputs.{u}) where
  Idx : Type u
  [instNonemptyIdx : Nonempty Idx]
  mtField : Idx → IntermediateField I.k I.F
  mt_directed : ∀ i j : Idx, ∃ l : Idx, mtField i ≤ mtField l ∧ mtField j ≤ mtField l
  mt_countable_cofinal :
    ∃ seq : ℕ → Idx,
      (∀ m : ℕ, mtField (seq m) ≤ mtField (seq (m + 1))) ∧
      (⨆ m : ℕ, mtField (seq m)) = (⨆ i : Idx, mtField i)
  mt_stage_hodge_one : ∀ i : Idx, ∃ V : I.Stage, I.stageField V = mtField i ∧ I.hodgeIndex V = 1
  mt_contains_pi : ∀ i : Idx, I.piVal ∈ mtField i
  mt_step_stabilization :
    ∀ (V V' : I.Stage) (K : IntermediateField (I.stageField V) I.F)
      (K' : IntermediateField (I.stageField V') I.F),
      Module.Finite (I.stageField V) K →
      Module.Finite (I.stageField V') K' →
      K.restrictScalars I.k ≤ K'.restrictScalars I.k →
      IsRelAlgClosed (K.restrictScalars I.k) →
      IsRelAlgClosed (K'.restrictScalars I.k) →
      I.piVal ∈ K.restrictScalars I.k →
      let L := K.restrictScalars I.k
      let L' := K'.restrictScalars I.k
      ∃ (dimK : Idx → ℕ),
        (∀ i j : Idx, mtField i ≤ mtField j → dimK j ≤ dimK i) ∧
        (∀ i₀ : Idx, (∀ j : Idx, mtField i₀ ≤ mtField j → dimK j = dimK i₀) →
          ∃ y : Fin (dimK i₀) → I.F,
            (∀ t, y t ∈ (L' ⊔ mtField i₀ : IntermediateField I.k I.F)) ∧
            IntermediateField.adjoin I.k
              (((L ⊔ mtField i₀ : IntermediateField I.k I.F) : Set I.F) ∪ Set.range y) =
              (L' ⊔ mtField i₀ : IntermediateField I.k I.F) ∧
            (∀ j : Idx, mtField i₀ ≤ mtField j →
              AlgebraicIndependent (L ⊔ mtField j : IntermediateField I.k I.F) y))
  mt_cm_elliptic_lower_bound :
    ∀ s : ℕ, ∃ B : Fin s → I.F,
      AlgebraicIndependent (⨆ i : Idx, mtField i : IntermediateField I.k I.F) B

attribute [instance] MTFamilyInputs.instNonemptyIdx

/-! ### 2. Polynomial/Laurent Models and CM-Period Inputs (`CMPeriodRingInputs`) -/

/-- External Tannakian, Rosenlicht, and Shimura--Taniyama inputs for effective period ring
models, localized units `P[1/π]ˣ`, and CM-atom factorization of divisors of `π^r`
(Section 4). Ordinary unit equality `Pˣ = kˣ`, horizontal CM-type slicing, atomicity,
exact length-`s(a)` half-factoriality, non-UFD/non-FFD, and classification of `P[1/π]ˣ`
are all deduced unconditionally in Lean from these inputs. -/
structure CMPeriodRingInputs where
  k : Type u
  [instFieldK : Field k]
  [instCharZeroK : CharZero k]
  [instAlgClosedK : IsAlgClosed k]
  F : Type u
  [instFieldF : Field F]
  [instAlgKF : Algebra k F]
  P : Subalgebra k F
  Ploc : Subalgebra k F
  piVal : P
  pi_ne_zero : (piVal : F) ≠ 0
  pi_transcendental : ∀ c : k, algebraMap k F c ≠ (piVal : F)
  P_le_Ploc : P ≤ Ploc
  pi_inv_mem_Ploc : (piVal : F)⁻¹ ∈ Ploc
  Ploc_denom : ∀ x : F, x ∈ Ploc → ∃ r : ℕ, (piVal : F) ^ r * x ∈ P
  poly_embed :
    ∀ S : Finset P, ∃ (N : ℕ) (A : Subalgebra k P)
      (φ : A →ₐ[k] MvPolynomial (Fin N) k),
      (∀ x ∈ S, x ∈ A) ∧ Function.Injective φ
  laurent_embed :
    ∀ a : Ploc, (∀ c : k, algebraMap k F c ≠ (a : F)) → LaurentEmbeddable Ploc a
  CMField : Type u
  GalGrp : CMField → Type u
  [instGrpGal : ∀ E : CMField, Group (GalGrp E)]
  invGrp : ∀ E : CMField, InvolutionGroup (GalGrp E)
  cmPeriod : ∀ (E : CMField) (Ψ : Set (GalGrp E)), IsCMType (invGrp E) Ψ → P
  cmWeight : P → ℕ
  cmWeight_pi : cmWeight piVal = 2
  cmWeight_mul :
    ∀ a b : P, (∃ r : ℕ, a ∣ piVal ^ r) → (∃ r : ℕ, b ∣ piVal ^ r) →
      cmWeight (a * b) = cmWeight a + cmWeight b
  cmWeight_zero_iff :
    ∀ a : P, (∃ r : ℕ, a ∣ piVal ^ r) → (cmWeight a = 0 ↔ IsUnit a)
  cmPeriod_weight :
    ∀ (E : CMField) (Ψ : Set (GalGrp E)) (hΨ : IsCMType (invGrp E) Ψ),
      cmWeight (cmPeriod E Ψ hΨ) = 1
  cmPeriod_complement_pi :
    ∀ (E : CMField) (Ψ : Set (GalGrp E)) (hΨ : IsCMType (invGrp E) Ψ)
      (hcΨ : IsCMType (invGrp E) {τ : GalGrp E | (invGrp E).c * τ ∈ Ψ}),
      ∃ lam : k, lam ≠ 0 ∧
        cmPeriod E Ψ hΨ * cmPeriod E {τ : GalGrp E | (invGrp E).c * τ ∈ Ψ} hcΨ =
          algebraMap k P lam * piVal
  divisor_weight_fn :
    ∀ (r : ℕ) (a : P), a ∣ piVal ^ r →
      ∃ (E : CMField) (w : GalGrp E → ℕ),
        (∀ σ : GalGrp E, w σ + w ((invGrp E).c * σ) = cmWeight a) ∧
        ∀ (Φs : Fin (cmWeight a) → Set (GalGrp E))
          (_hΦ : ∀ j, IsCMType (invGrp E) (Φs j))
          (hΨ : ∀ j, IsCMType (invGrp E) (cmReflex (Φs j))),
          (∀ σ : GalGrp E, w σ = ∑ j : Fin (cmWeight a), cmIndicator (Φs j) σ) →
          ∃ lam : k, lam ≠ 0 ∧
            a = algebraMap k P lam *
              ∏ j : Fin (cmWeight a), cmPeriod E (cmReflex (Φs j)) (hΨ j)
  cm_elliptic_nonassoc :
    ∃ (ω ω' : ℕ → P) (lam : ℕ → k),
      (∀ D : ℕ, lam D ≠ 0) ∧
      (∀ D : ℕ, piVal = algebraMap k P (lam D) * ω D * ω' D) ∧
      (∀ D : ℕ, cmWeight (ω D) = 1 ∧ cmWeight (ω' D) = 1) ∧
      (∀ D₁ D₂ : ℕ, D₁ ≠ D₂ → ¬ Associated (ω D₁) (ω D₂) ∧ ¬ Associated (ω D₁) (ω' D₂))

attribute [instance] CMPeriodRingInputs.instFieldK CMPeriodRingInputs.instCharZeroK
  CMPeriodRingInputs.instAlgClosedK CMPeriodRingInputs.instFieldF
  CMPeriodRingInputs.instAlgKF CMPeriodRingInputs.instGrpGal

/-! ### 3. Single-Fold RE Inputs (`SingleFoldReInputs`) -/

/-- External single-fold Diophantine representation theorem over `ℕ` (`OAI-SF`,
Theorem 1.1) paired with a computability model. -/
structure SingleFoldReInputs where
  comp : ComputabilityModel
  IsRETuple : ∀ r : ℕ, Set (Fin r → ℕ) → Prop
  isRETuple_one : ∀ U : Set ℕ, comp.IsRE U → IsRETuple 1 (fun x => x 0 ∈ U)
  single_fold_nat :
    ∀ {r : ℕ} (S₀ : Set (Fin r → ℕ)), IsRETuple r S₀ →
      ∃ (m : ℕ) (P : MvPolynomial (Fin r ⊕ Fin m) ℤ),
        (∀ a : Fin r → ℕ, a ∈ S₀ →
          ∃! w : Fin m → ℕ,
            MvPolynomial.aeval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P = 0) ∧
        (∀ a : Fin r → ℕ, a ∉ S₀ →
          ∀ w : Fin m → ℕ,
            MvPolynomial.aeval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P ≠ 0)

/-- Signed preimage of `S ⊆ ℤ^r` inside `ℕ^{r + r}` via `finSumFinEquiv`. -/
def signedPreimage {r : ℕ} (S : Set (Fin r → ℤ)) : Set (Fin (r + r) → ℕ) :=
  {pq | (fun i : Fin r =>
    (pq (finSumFinEquiv (Sum.inl i)) : ℤ) - (pq (finSumFinEquiv (Sum.inr i)) : ℤ)) ∈ S}

/-! ### 4. Affine Curves, Finite Adjunctions, and General Function-Field Inputs (`CurveAndFieldH10Inputs`) -/

/-- External geometric inputs for affine-curve two-Pell arithmetic (`M > 2s + 2g`,
Theorem 5.2), simultaneous finitely generated domains (Corollary 5.3), finite complex
adjunctions (Appendix A), Nullstellensatz/Tarski decidability over `k` and `ℝ_alg`
(Theorem 6.1), and arbitrary-pair function-field undecidability (Appendix B). -/
structure CurveAndFieldH10Inputs (S : SingleFoldReInputs) where
  CurveModel : Type u
  curveGenus : CurveModel → ℕ
  curvePunctures : CurveModel → ℕ
  curvePunctures_pos : ∀ C : CurveModel, 0 < curvePunctures C
  CurveEmbeddable : CurveModel → ∀ (R : Type u) [CommRing R], R → Prop
  curve_embed_subring :
    ∀ (C : CurveModel) (A : Type u) [CommRing A] (R : Subring A) (a : R),
      CurveEmbeddable C A a.1 → CurveEmbeddable C R a
  curve_two_pell_converse :
    ∀ (C : CurveModel) (R : Type u) [CommRing R] [IsDomain R] [CharZero R]
      (a : R) (M : ℕ),
      CurveEmbeddable C R a →
      2 * curvePunctures C + 2 * curveGenus C < M →
      SingleFoldPellInt M a ∧ SingleFoldPellNat M a ∧
      ¬ IsSquare (algebraMap R (FractionRing R) (a ^ (2 * M) - 1))
  FGDomain : Type u
  fgRing : FGDomain → Type u
  [instCRFG : ∀ D, CommRing (fgRing D)]
  [instDomFG : ∀ D, IsDomain (fgRing D)]
  [instCZFG : ∀ D, CharZero (fgRing D)]
  fg_generated : ∀ D : FGDomain, ∃ G : Finset (fgRing D), Algebra.adjoin ℤ (G : Set (fgRing D)) = ⊤
  fg_domain_curves :
    ∀ D : FGDomain,
      ∃ (ι : Type u) (_ : Fintype ι) (Cs : ι → CurveModel),
        ∀ a : fgRing D, (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval a P ≠ 0) →
          ∃ i : ι, CurveEmbeddable (Cs i) (fgRing D) a
  AdjunctionRing : Type u → Type u
  [instCRAdj : ∀ Z, CommRing (AdjunctionRing Z)]
  [instDomAdj : ∀ Z, IsDomain (AdjunctionRing Z)]
  [instCZAdj : ∀ Z, CharZero (AdjunctionRing Z)]
  adjDegree : Type u → ℕ
  adjWidthBound : Type u → ℕ
  adjDegree_pos : ∀ Z, 0 < adjDegree Z
  adjWidthBound_ge_two : ∀ Z, 2 ≤ adjWidthBound Z
  adj_curve_embed :
    ∀ (Z : Type u) (a : AdjunctionRing Z),
      (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval a P ≠ 0) →
      ∃ (C : CurveModel) (m : ℕ),
        1 ≤ m ∧ m ≤ adjDegree Z ∧
        curvePunctures C ≤ m * adjWidthBound Z ∧
        2 * (curveGenus C : ℤ) - 2 ≤ -2 * (m : ℤ) + (m : ℤ) * (adjWidthBound Z : ℤ) ∧
        CurveEmbeddable C (AdjunctionRing Z) a
  AlgSystemCode : Type u
  algSysEncode : AlgSystemCode → ℕ
  algSysSolComplex : AlgSystemCode → Prop
  algSysSolReal : AlgSystemCode → Prop
  algSysComplex_decidable :
    S.comp.IsDecidable {n : ℕ | ∃ c : AlgSystemCode, algSysEncode c = n ∧ algSysSolComplex c}
  algSysReal_decidable :
    S.comp.IsDecidable {n : ℕ | ∃ c : AlgSystemCode, algSysEncode c = n ∧ algSysSolReal c}
  FGFunctionField : Type u
  ffBase : FGFunctionField → Type u
  ffField : FGFunctionField → Type u
  [instFieldFFBase : ∀ X, Field (ffBase X)]
  [instCZFFBase : ∀ X, CharZero (ffBase X)]
  [instACFFBase : ∀ X, IsAlgClosed (ffBase X)]
  [instFieldFF : ∀ X, Field (ffField X)]
  [instAlgFF : ∀ X, Algebra (ffBase X) (ffField X)]
  arbitrary_pair_single_eq_reduction :
    ∀ (X : FGFunctionField) (a b : ffField X),
      AlgebraicIndependent (ffBase X) (fun t : Bool => if t then a else b) →
      ∀ U : Set ℕ, S.comp.IsRE U →
        ∃ (n : ℕ) (p : MvPolynomial (Fin 3 ⊕ Fin n) ℤ),
          ∀ j : ℕ, j ∈ U ↔ SingleParamEqHasSol p ![a, b, (j : ffField X)]

attribute [instance] CurveAndFieldH10Inputs.instCRFG CurveAndFieldH10Inputs.instDomFG
  CurveAndFieldH10Inputs.instCZFG CurveAndFieldH10Inputs.instCRAdj CurveAndFieldH10Inputs.instDomAdj
  CurveAndFieldH10Inputs.instCZAdj CurveAndFieldH10Inputs.instFieldFFBase
  CurveAndFieldH10Inputs.instCZFFBase CurveAndFieldH10Inputs.instACFFBase
  CurveAndFieldH10Inputs.instFieldFF CurveAndFieldH10Inputs.instAlgFF

end PeriodFieldH10

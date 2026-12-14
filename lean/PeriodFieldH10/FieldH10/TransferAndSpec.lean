/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Laurent.PellForward
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Parameter-Free `∀∃⁺` Transfer, Polynomial Pell Descent, and Purely Transcendental Specialization

Unconditional pure-Mathlib proofs of:
1. Section 6.2 (`parameter_free_ae_transfer_and_poly_pell_descent`):
   - Parameter-free `∀A ∃W P(A, x, W) = 0` definability transfer from uniform `ℤ[A]`
     forward witnesses + specialization at a single element `π`.
   - Direct degree-descent classification of all solutions to `X^2 - (A^2 - 1) Y^2 = 1`
     in `Polynomial K` for nonconstant `A` over a characteristic-zero field `K`.
2. Section 6.3 (`purely_transcendental_specialization_and_equiv`):
   - Exact solvability invariance of finite polynomial systems over an infinite field `L`
     under arbitrary purely transcendental extensions `E / L`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open Polynomial

/-! ### 1. Parameter-Free `∀∃⁺` Transfer (Section 6.2) -/

theorem paramFreeAEDef_of_uniform_and_spec {R : Type u} [CommRing R] {r m : ℕ}
    (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ)
    (S : Set (Fin r → ℤ)) (pi : R)
    (hUnif : HasUniformIntPolyWitness P S)
    (hSpec : ∀ x : Fin r → R, (∃ w : Fin m → R, evalParamPoly P pi x w = 0) →
      ∃ n : Fin r → ℤ, n ∈ S ∧ x = fun i => (n i : R)) :
    ParamFreeAEDef (R := R) P S := by
  intro x
  constructor
  · intro hall
    exact hSpec x (hall pi)
  · rintro ⟨n, hnS, rfl⟩ a
    obtain ⟨wPoly, hwPoly⟩ := hUnif n hnS
    refine ⟨fun j => Polynomial.aeval a (wPoly j), ?_⟩
    have hcomp :
        Polynomial.aeval a
          (evalParamPoly P Polynomial.X (fun i => (n i : Polynomial ℤ)) wPoly) =
        evalParamPoly P a (fun i => (n i : R)) (fun j => Polynomial.aeval a (wPoly j)) := by
      unfold evalParamPoly
      change ((Polynomial.aeval a).comp
            (MvPolynomial.aeval (Option.elim' Polynomial.X
              (Sum.elim (fun i => (n i : Polynomial ℤ)) wPoly)))) P =
          MvPolynomial.aeval
            (Option.elim' a (Sum.elim (fun i => (n i : R)) (fun j => Polynomial.aeval a (wPoly j)))) P
      congr 1
      apply MvPolynomial.algHom_ext
      intro v
      cases v with
      | none => simp
      | some s =>
        cases s with
        | inl i => simp
        | inr j => simp
    rw [← hcomp, hwPoly, map_zero]

/-! ### 2. Direct Polynomial Pell Degree Descent in `K[ξ]` (Section 6.2) -/

/-- Step identity for `pellX` and `pellY` at `n + 1` for all `n : ℤ`. -/
theorem pellX_add_one_and_pellY_add_one (n : ℤ) :
    pellX (n + 1) = Polynomial.X * pellX n + (Polynomial.X ^ 2 - 1) * pellY n ∧
    pellY (n + 1) = pellX n + Polynomial.X * pellY n := by
  cases n with
  | ofNat k =>
    change (pellPairNat (k + 1)).1 =
      Polynomial.X * (pellPairNat k).1 + (Polynomial.X ^ 2 - 1) * (pellPairNat k).2 ∧
      (pellPairNat (k + 1)).2 = (pellPairNat k).1 + Polynomial.X * (pellPairNat k).2
    simp [pellPairNat]
  | negSucc k =>
    cases k with
    | zero =>
      change pellX 0 = _ ∧ pellY 0 = _
      simp only [pellX, pellY, pellPairNat]
      constructor <;> ring
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      simp only [pellX, pellY, pellPairNat]
      constructor <;> ring

/-- Direct degree-descent solution of `X^2 - (A^2 - 1) Y^2 = 1` in `Polynomial K`
(`CharZero K`, `1 ≤ A.natDegree`). -/
theorem poly_pell_descent {K : Type u} [Field K] [CharZero K] (A : Polynomial K)
    (hA : 1 ≤ A.natDegree) :
    ∀ (X Y : Polynomial K),
      X ^ 2 - (A ^ 2 - 1) * Y ^ 2 = 1 →
      ∃ (n : ℤ) (s : Bool),
        X = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellX n) ∧
        Y = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellY n) := by
  have hA0 : A ≠ 0 := by intro h; simp [h] at hA
  have hA2_deg : (A ^ 2 - 1).natDegree = 2 * A.natDegree := by
    have hlt : (1 : Polynomial K).natDegree < (A ^ 2).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow]
  have hA2_ne : A ^ 2 - 1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hA2_deg; omega
  have hA2_lc : (A ^ 2 - 1).leadingCoeff = A.leadingCoeff ^ 2 := by
    have hlt : (1 : Polynomial K).degree < (A ^ 2).degree := by
      apply Polynomial.degree_lt_degree
      rw [Polynomial.natDegree_one, Polynomial.natDegree_pow]; omega
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt, Polynomial.leadingCoeff_pow]
  intro X Y
  induction hdegY : Y.natDegree using Nat.strong_induction_on generalizing X Y with
  | h d ih =>
    intro hpell
    by_cases hY0 : Y = 0
    · subst hY0
      have hX2 : X ^ 2 = 1 := by simpa using hpell
      have hXpm : X = 1 ∨ X = -1 := sq_eq_one_iff.mp hX2
      rcases hXpm with rfl | rfl
      · exact ⟨0, true, by simp [pellX, pellPairNat], by simp [pellY, pellPairNat]⟩
      · exact ⟨0, false, by simp [pellX, pellPairNat], by simp [pellY, pellPairNat]⟩
    · -- Compute `X.natDegree = A.natDegree + Y.natDegree` and `X.lc^2 = (A.lc * Y.lc)^2`.
      have hAY2_ne : (A ^ 2 - 1) * Y ^ 2 ≠ 0 := mul_ne_zero hA2_ne (pow_ne_zero 2 hY0)
      have hAY2_deg : ((A ^ 2 - 1) * Y ^ 2).natDegree = 2 * A.natDegree + 2 * Y.natDegree := by
        rw [Polynomial.natDegree_mul hA2_ne (pow_ne_zero 2 hY0), hA2_deg, Polynomial.natDegree_pow]
      have hX2_eq : X ^ 2 = (A ^ 2 - 1) * Y ^ 2 + 1 := by linear_combination hpell
      have h1_lt : (1 : Polynomial K).natDegree < ((A ^ 2 - 1) * Y ^ 2).natDegree := by
        rw [Polynomial.natDegree_one, hAY2_deg]; omega
      have hX2_deg : (X ^ 2).natDegree = 2 * A.natDegree + 2 * Y.natDegree := by
        rw [hX2_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1_lt, hAY2_deg]
      have hX0 : X ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero, Polynomial.natDegree_zero] at hX2_deg; omega
      have hX_deg : X.natDegree = A.natDegree + Y.natDegree := by
        rw [Polynomial.natDegree_pow] at hX2_deg; omega
      have hX_lc_sq : X.leadingCoeff ^ 2 = (A.leadingCoeff * Y.leadingCoeff) ^ 2 := by
        have hlc1 : (X ^ 2).leadingCoeff = X.leadingCoeff ^ 2 := Polynomial.leadingCoeff_pow X 2
        have hlc2 : ((A ^ 2 - 1) * Y ^ 2 + 1).leadingCoeff =
            (A.leadingCoeff * Y.leadingCoeff) ^ 2 := by
          rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h1_lt),
            Polynomial.leadingCoeff_mul, hA2_lc, Polynomial.leadingCoeff_pow]
          ring
        rw [← hlc1, hX2_eq, hlc2]
      -- Helper step when `X.lc = A.lc * Y.lc` (positive leading alignment).
      have hstep : ∀ (X' Y' : Polynomial K),
          Y'.natDegree = d → Y' ≠ 0 → X'.natDegree = A.natDegree + Y'.natDegree →
          X' ^ 2 - (A ^ 2 - 1) * Y' ^ 2 = 1 →
          X'.leadingCoeff = A.leadingCoeff * Y'.leadingCoeff →
          ∃ (n : ℤ) (s : Bool),
            X' = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellX n) ∧
            Y' = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellY n) := by
        intro X' Y' hd' hY'0 hX'deg hpell' hlc'
        set X1 := A * X' - (A ^ 2 - 1) * Y'
        set Y1 := A * Y' - X'
        have hpell1 : X1 ^ 2 - (A ^ 2 - 1) * Y1 ^ 2 = 1 := by
          dsimp only [X1, Y1]; linear_combination hpell'
        have hprod : Y1 * (A * Y' + X') = Y' ^ 2 - 1 := by
          dsimp only [Y1]; linear_combination -hpell'
        have hAY'_deg : (A * Y').natDegree = A.natDegree + Y'.natDegree :=
          Polynomial.natDegree_mul hA0 hY'0
        have hsum_deg : (A * Y' + X').natDegree = A.natDegree + Y'.natDegree := by
          apply le_antisymm
          · exact le_trans (Polynomial.natDegree_add_le _ _) (by rw [hAY'_deg, hX'deg, max_self])
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_add]
            have h1 : (A * Y').coeff (A.natDegree + Y'.natDegree) = A.leadingCoeff * Y'.leadingCoeff := by
              rw [← hAY'_deg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
            have h2 : X'.coeff (A.natDegree + Y'.natDegree) = A.leadingCoeff * Y'.leadingCoeff := by
              rw [← hX'deg, Polynomial.coeff_natDegree, hlc']
            rw [h1, h2]
            have hne : A.leadingCoeff * Y'.leadingCoeff ≠ 0 :=
              mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA0)
                (Polynomial.leadingCoeff_ne_zero.mpr hY'0)
            have h2ne : (2 : K) * (A.leadingCoeff * Y'.leadingCoeff) ≠ 0 :=
              mul_ne_zero two_ne_zero hne
            simpa [two_mul] using h2ne
        have hsum_ne : A * Y' + X' ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hsum_deg; omega
        have hY1_lt : Y1 = 0 ∨ Y1.natDegree < d := by
          by_cases hY10 : Y1 = 0
          · exact Or.inl hY10
          · right
            have hmul_deg := Polynomial.natDegree_mul hY10 hsum_ne
            rw [hprod, hsum_deg] at hmul_deg
            have hle : (Y' ^ 2 - 1).natDegree ≤ 2 * Y'.natDegree := by
              refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
              · rw [Polynomial.natDegree_pow]
              · rw [Polynomial.natDegree_one]; omega
            omega
        have hrec : ∃ (n : ℤ) (s : Bool),
            X1 = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellX n) ∧
            Y1 = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellY n) := by
          rcases hY1_lt with hY10 | hlt
          · rw [hY10] at hpell1
            have hX1sq : X1 ^ 2 = 1 := by simpa using hpell1
            rcases sq_eq_one_iff.mp hX1sq with h1 | h1
            · exact ⟨0, true, by simp [h1, pellX, pellPairNat], by simp [hY10, pellY, pellPairNat]⟩
            · exact ⟨0, false, by simp [h1, pellX, pellPairNat], by simp [hY10, pellY, pellPairNat]⟩
          · exact ih Y1.natDegree hlt X1 Y1 rfl hpell1
        obtain ⟨n, s, hX1_eq, hY1_eq⟩ := hrec
        refine ⟨n + 1, s, ?_, ?_⟩
        · have hstep_n := (pellX_add_one_and_pellY_add_one n).1
          have haev := congrArg (Polynomial.aeval A) hstep_n
          simp only [map_add, map_mul, map_sub, map_pow, map_one, aeval_X] at haev
          rw [haev]
          have hX'_back : X' = A * X1 + (A ^ 2 - 1) * Y1 := by dsimp only [X1, Y1]; ring
          rw [hX'_back, hX1_eq, hY1_eq]; ring
        · have hstep_n := (pellX_add_one_and_pellY_add_one n).2
          have haev := congrArg (Polynomial.aeval A) hstep_n
          simp only [map_add, map_mul, aeval_X] at haev
          rw [haev]
          have hY'_back : Y' = X1 + A * Y1 := by dsimp only [X1, Y1]; ring
          rw [hY'_back, hX1_eq, hY1_eq]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hX_lc_sq with hpos | hneg
      · exact hstep X Y hdegY hY0 hX_deg hpell hpos
      · -- Flip `Y ↦ -Y`, apply `hstep`, and negate `n`!
        have hYneg_deg : (-Y).natDegree = d := by rw [Polynomial.natDegree_neg, hdegY]
        have hYneg_ne : -Y ≠ 0 := neg_ne_zero.mpr hY0
        have hpell_neg : X ^ 2 - (A ^ 2 - 1) * (-Y) ^ 2 = 1 := by simpa using hpell
        have hlc_neg : X.leadingCoeff = A.leadingCoeff * (-Y).leadingCoeff := by
          rw [Polynomial.leadingCoeff_neg, mul_neg, hneg]
        obtain ⟨n, s, hXn, hYn⟩ := hstep X (-Y) hYneg_deg hYneg_ne (by rw [Polynomial.natDegree_neg]; exact hX_deg) hpell_neg hlc_neg
        refine ⟨-n, s, ?_, ?_⟩
        · have hXneg : pellX (-n) = pellX n := by
            cases n with
            | ofNat k => cases k with | zero => rfl | succ m => rfl
            | negSucc k => rfl
          rw [hXneg]; exact hXn
        · have hYneg_eq : pellY (-n) = -pellY n := by
            cases n with
            | ofNat k => cases k with | zero => simp [pellY, pellPairNat] | succ m => rfl
            | negSucc k =>
              have h1 : -(Int.negSucc k) = Int.ofNat (k + 1) := Int.neg_negSucc k
              rw [h1]
              simp [pellY]
          rw [hYneg_eq, map_neg]
          linear_combination -hYn

/-- Section 6.2 theorem (`CLAIM_MAP.tsv` declaration 9). -/
theorem parameter_free_ae_transfer_and_poly_pell_descent :
    (∀ {R : Type u} [CommRing R] {r m : ℕ}
      (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ)
      (S : Set (Fin r → ℤ)) (pi : R),
      HasUniformIntPolyWitness P S →
      (∀ x : Fin r → R, (∃ w : Fin m → R, evalParamPoly P pi x w = 0) →
        ∃ n : Fin r → ℤ, n ∈ S ∧ x = fun i => (n i : R)) →
      ParamFreeAEDef (R := R) P S) ∧
    (∀ {K : Type u} [Field K] [CharZero K] (A X Y : Polynomial K),
      1 ≤ A.natDegree →
      X ^ 2 - (A ^ 2 - 1) * Y ^ 2 = 1 →
      ∃ (n : ℤ) (s : Bool),
        X = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellX n) ∧
        Y = (if s then (1 : Polynomial K) else -1) * Polynomial.aeval A (pellY n)) :=
  ⟨fun P S pi hU hS => paramFreeAEDef_of_uniform_and_spec P S pi hU hS,
   fun A X Y hA hp => poly_pell_descent A hA X Y hp⟩

/-! ### 3. Purely Transcendental Specialization Over Infinite Fields (Section 6.3) -/

/-- Section 6.3 and Appendix B theorem (`CLAIM_MAP.tsv` declaration 10):
over any infinite field `L`, a finite polynomial system over `L` has a solution in a
purely transcendental extension `E / L` iff it has a solution in `L`. -/
theorem purely_transcendental_specialization_and_equiv :
    ∀ {L E : Type u} [Field L] [Infinite L] [Field E] [Algebra L E]
      {n : ℕ} (fs : Finset (MvPolynomial (Fin n) L)),
      IsPurelyTranscendental L E →
      (PolySystemHasSol (E := E) fs ↔ PolySystemHasSol (E := L) fs) := by
  intro L E _ _ _ _ n fs ⟨S, hInd, hAdjoin⟩
  constructor
  · rintro ⟨x, hx⟩
    -- Every element of `E = IntermediateField.adjoin L S` is a quotient of two elements
    -- of `Algebra.adjoin L S = Set.range (MvPolynomial.aeval ((↑) : S → E))`.
    have hmem_frac : ∀ z : E, ∃ p q : MvPolynomial S L, q ≠ 0 ∧
        z * MvPolynomial.aeval ((↑) : S → E) q = MvPolynomial.aeval ((↑) : S → E) p := by
      intro z
      have hz : z ∈ IntermediateField.adjoin L S := by rw [hAdjoin]; trivial
      -- The subfield of elements of `E` expressible as `aeval p / aeval q` (`q ≠ 0`) contains `L` and `S`!
      let F0 : IntermediateField L E :=
        { carrier := {y : E | ∃ p q : MvPolynomial S L, q ≠ 0 ∧
            y * MvPolynomial.aeval ((↑) : S → E) q = MvPolynomial.aeval ((↑) : S → E) p}
          mul_mem' := by
            rintro y₁ y₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
            refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
            rw [map_mul, map_mul]
            calc
              y₁ * y₂ * (MvPolynomial.aeval _ q₁ * MvPolynomial.aeval _ q₂)
                  = (y₁ * MvPolynomial.aeval _ q₁) * (y₂ * MvPolynomial.aeval _ q₂) := by ring
              _ = _ := by rw [h₁, h₂]
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro y₁ y₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
            refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
            rw [map_add, map_mul, map_mul, map_mul]
            calc
              (y₁ + y₂) * (MvPolynomial.aeval _ q₁ * MvPolynomial.aeval _ q₂)
                  = (y₁ * MvPolynomial.aeval _ q₁) * MvPolynomial.aeval _ q₂ +
                    (y₂ * MvPolynomial.aeval _ q₂) * MvPolynomial.aeval _ q₁ := by ring
              _ = _ := by rw [h₁, h₂]
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          inv_mem' := by
            rintro y ⟨p, q, hq, h⟩
            by_cases hy : y = 0
            · subst hy; exact ⟨0, 1, one_ne_zero, by simp⟩
            · have hp : p ≠ 0 := by
                intro h0
                rw [h0, map_zero] at h
                have hqa : MvPolynomial.aeval ((↑) : S → E) q ≠ 0 := by
                  intro hq0
                  exact hq (hInd (hq0.trans (map_zero _).symm))
                exact mul_ne_zero hy hqa h
              refine ⟨q, p, hp, ?_⟩
              rw [← h, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
          algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, one_ne_zero, by simp⟩ }
      have hle : IntermediateField.adjoin L S ≤ F0 := by
        rw [IntermediateField.adjoin_le_iff]
        intro s hs
        exact ⟨MvPolynomial.X ⟨s, hs⟩, 1, one_ne_zero, by simp⟩
      exact hle hz
    choose p q hq_ne hpq using fun i : Fin n => hmem_frac (x i)
    -- Product of denominators `Q = ∏ i, q i ≠ 0` in `MvPolynomial S L`.
    let Q : MvPolynomial S L := ∏ i : Fin n, q i
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hq_ne i)
    -- Over an infinite field `L`, `Q ≠ 0` implies there exists `v : S → L` with `eval v Q ≠ 0`!
    have hex_v : ∃ v : S → L, MvPolynomial.eval v Q ≠ 0 := by
      by_contra hall
      push Not at hall
      have hQ0 : Q = 0 := MvPolynomial.funext (fun v => by simpa using hall v)
      exact hQ_ne hQ0
    obtain ⟨v, hvQ⟩ := hex_v
    have hvq : ∀ i : Fin n, MvPolynomial.eval v (q i) ≠ 0 := by
      intro i hi
      apply hvQ
      rw [show MvPolynomial.eval v Q = ∏ j : Fin n, MvPolynomial.eval v (q j) by simp [Q, map_prod]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    -- Define the specialized solution `y i = eval v (p i) / eval v (q i)` in `L`.
    refine ⟨fun i => MvPolynomial.eval v (p i) / MvPolynomial.eval v (q i), ?_⟩
    intro f hf
    -- Clear denominators using `Q ^ f.totalDegree` in `MvPolynomial S L`:
    -- For every monomial `d` in `f.support`, `d.sum (fun _ k => k) ≤ f.totalDegree`.
    let D : ℕ := f.totalDegree
    -- Define cleared polynomial `fClear ∈ MvPolynomial S L` representing `Q^D * f(p_i / q_i)`.
    let fClear : MvPolynomial S L :=
      ∑ d ∈ f.support,
        MvPolynomial.C (f.coeff d) *
          (∏ i : Fin n, (p i) ^ (d i) * (∏ j ∈ Finset.univ.erase i, q j) ^ (d i)) *
          Q ^ (D - ∑ i : Fin n, d i)
    have hterm_val : ∀ (F' : Type u) [Field F'] [Algebra L F']
        (φ : MvPolynomial S L →ₐ[L] F') (y' : Fin n → F')
        (hy' : ∀ i, y' i * φ (q i) = φ (p i)),
        φ fClear = (φ Q) ^ D * MvPolynomial.aeval y' f := by
      intro F' _ _ φ y' hy'
      have hφQ : φ Q = ∏ i : Fin n, φ (q i) := by simp [Q, map_prod]
      have hsum : MvPolynomial.aeval y' f =
          ∑ d ∈ f.support, algebraMap L F' (f.coeff d) * ∏ i : Fin n, (y' i) ^ (d i) := by
        conv_lhs => rw [f.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro d _
        rw [MvPolynomial.aeval_monomial]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [hsum, Finset.mul_sum]
      simp only [fClear, map_sum, map_mul, map_prod, map_pow]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hd_le : ∑ i : Fin n, d i ≤ D := by
        have h1 : d.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
        simpa [Finsupp.sum_fintype] using h1
      have hQD : (φ Q) ^ D = (∏ i : Fin n, (φ Q) ^ (d i)) * (φ Q) ^ (D - ∑ i : Fin n, d i) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.add_sub_of_le hd_le]
      have hprod_eq :
          (∏ i : Fin n, (φ Q) ^ (d i)) * (∏ i : Fin n, (y' i) ^ (d i)) =
          ∏ i : Fin n, (φ (p i)) ^ (d i) * (∏ j ∈ Finset.univ.erase i, φ (q j)) ^ (d i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl ?_
        intro i _
        have hQi : φ Q = φ (q i) * ∏ j ∈ Finset.univ.erase i, φ (q j) := by
          rw [hφQ, Finset.mul_prod_erase Finset.univ (fun j => φ (q j)) (Finset.mem_univ i)]
        rw [hQi, mul_pow, ← hy' i, mul_pow]
        ring
      have hC : φ (MvPolynomial.C (f.coeff d)) = algebraMap L F' (f.coeff d) := by
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      rw [hC]
      calc
        algebraMap L F' (f.coeff d) *
            (∏ i : Fin n, φ (p i) ^ d i * (∏ j ∈ Finset.univ.erase i, φ (q j)) ^ d i) *
            φ Q ^ (D - ∑ i : Fin n, d i)
            = algebraMap L F' (f.coeff d) *
              ((∏ i : Fin n, (φ Q) ^ (d i)) * (∏ i : Fin n, (y' i) ^ (d i))) *
              φ Q ^ (D - ∑ i : Fin n, d i) := by rw [hprod_eq]
        _ = (φ Q) ^ D * (algebraMap L F' (f.coeff d) * ∏ i : Fin n, (y' i) ^ (d i)) := by
              rw [hQD]; ring
    have hfClear_E : MvPolynomial.aeval ((↑) : S → E) fClear = 0 := by
      rw [hterm_val E (MvPolynomial.aeval ((↑) : S → E)) x hpq, hx f hf, mul_zero]
    have hfClear_zero : fClear = 0 := hInd (hfClear_E.trans (map_zero _).symm)
    have hfClear_L :
        (MvPolynomial.eval v Q) ^ D *
          MvPolynomial.aeval (fun i => MvPolynomial.eval v (p i) / MvPolynomial.eval v (q i)) f = 0 := by
      have h1 := hterm_val L (MvPolynomial.aeval v)
        (fun i => MvPolynomial.eval v (p i) / MvPolynomial.eval v (q i))
        (fun i => by simp [div_mul_cancel₀ _ (hvq i)])
      rw [hfClear_zero, map_zero] at h1
      simpa using h1.symm
    exact (mul_eq_zero.mp hfClear_L).resolve_left (pow_ne_zero D hvQ)
  · rintro ⟨y, hy⟩
    refine ⟨fun i => algebraMap L E (y i), ?_⟩
    intro f hf
    have hcomp :
        MvPolynomial.aeval (fun i => algebraMap L E (y i)) f =
        algebraMap L E (MvPolynomial.aeval y f) := by
      change MvPolynomial.aeval (fun i => algebraMap L E (y i)) f =
        ((Algebra.ofId L E).comp (MvPolynomial.aeval y)) f
      congr 1
      apply MvPolynomial.algHom_ext
      intro i; simp
    rw [hcomp, hy f hf, map_zero]

end PeriodFieldH10

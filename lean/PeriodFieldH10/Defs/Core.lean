/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Squarefree

/-!
# Core Definitions for Kontsevich--Zagier Period Field Structure and Hilbert's Tenth Problem

Shared pure-Mathlib definitions used across all unconditional engines, external-input
records, and headline theorem statements:
1. Pell polynomials `pellX`, `pellY` and Chebyshev polynomials `chebT`, `chebU` in `ℤ[X]`.
2. Laurent polynomial extreme exponents, width, pole orders, and degree.
3. Uniform two-Pell systems `PellIntSystem`, `PellNatSystem`, `LaurentEmbeddable`,
   nonsquare equation combination `combinePolys`, and single-fold / parameter-free `∀∃⁺`
   Diophantine definability predicates.
4. Pure transcendence bases (`IsPureTransBasis`, `IsPurelyTranscendental`) and relative
   algebraic closure (`IsRelAlgClosed`, `IsRelAlgClosedIn`).
5. Galois involution groups, CM types, reflex inversion, and additive CM weight structures.
6. Discrete additive valuations with residue maps and explicit Weierstrass curve data for
   `E : y^2 = x^3 + x + 1`.
-/

@[expose] public section

namespace PeriodFieldH10

universe u v

open scoped BigOperators

/-! ### 1. Pell and Chebyshev Polynomials in `ℤ[X]` -/

/-- Recursive pair `(X_n, Y_n)` in `ℤ[X]` representing `(X + w)^n = X_n + w Y_n` where
`w^2 = X^2 - 1` for `n : ℕ`. -/
noncomputable def pellPairNat : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (1, 0)
  | n + 1 =>
      let p := pellPairNat n
      (Polynomial.X * p.1 + (Polynomial.X ^ 2 - 1) * p.2, p.1 + Polynomial.X * p.2)

/-- The `n`-th Pell polynomial `X_n(b) ∈ ℤ[b]` for `n : ℤ`. -/
noncomputable def pellX : ℤ → Polynomial ℤ
  | Int.ofNat n => (pellPairNat n).1
  | Int.negSucc n => (pellPairNat (n + 1)).1

/-- The `n`-th Pell polynomial `Y_n(b) ∈ ℤ[b]` for `n : ℤ`. -/
noncomputable def pellY : ℤ → Polynomial ℤ
  | Int.ofNat n => (pellPairNat n).2
  | Int.negSucc n => -(pellPairNat (n + 1)).2

/-- Chebyshev polynomials of the first kind `T_q ∈ ℤ[X]`. -/
noncomputable def chebT : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebT (n + 1) - chebT n

/-- Chebyshev polynomials of the second kind `U_q ∈ ℤ[X]`. -/
noncomputable def chebU : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebU (n + 1) - chebU n

/-! ### 2. Laurent Polynomial Extreme Exponents, Width, and Degree -/

/-- Minimum exponent occurring in the support of a Laurent polynomial (`0` for `0`). -/
noncomputable def laurentMinExp {K : Type*} [Semiring K] (f : LaurentPolynomial K) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.min' h else 0

/-- Maximum exponent occurring in the support of a Laurent polynomial (`0` for `0`). -/
noncomputable def laurentMaxExp {K : Type*} [Semiring K] (f : LaurentPolynomial K) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.max' h else 0

/-- Width of a Laurent polynomial: difference between maximum and minimum exponents. -/
noncomputable def laurentWidth {K : Type*} [Semiring K] (f : LaurentPolynomial K) : ℕ :=
  (laurentMaxExp f - laurentMinExp f).toNat

/-- Pole order of a Laurent polynomial at `ξ = 0`. -/
noncomputable def laurentPoleZero {K : Type*} [Semiring K] (f : LaurentPolynomial K) : ℕ :=
  (-laurentMinExp f).toNat

/-- Pole order of a Laurent polynomial at `ξ = ∞`. -/
noncomputable def laurentPoleInf {K : Type*} [Semiring K] (f : LaurentPolynomial K) : ℕ :=
  (laurentMaxExp f).toNat

/-- Degree of a Laurent polynomial as a morphism `ℙ¹ → ℙ¹`: sum of pole orders at `0` and `∞`. -/
noncomputable def laurentDeg {K : Type*} [Semiring K] (f : LaurentPolynomial K) : ℕ :=
  laurentPoleZero f + laurentPoleInf f

/-- A Laurent polynomial is nonconstant if it is not in the range of `LaurentPolynomial.C`. -/
def IsNonconstantLaurent {K : Type*} [Semiring K] (f : LaurentPolynomial K) : Prop :=
  ∀ c : K, f ≠ LaurentPolynomial.C c

/-! ### 3. Uniform Two-Pell Systems and Single-Fold Diophantine Predicates -/

/-- Single Pell test equation triple with exponent `M`, base `c`, proposed index `n`,
and witnesses `(X, Y, H0, J)`. -/
def PellSingleEq {R : Type*} [CommRing R] (M : ℕ) (c n X Y H0 J : R) : Prop :=
  X ^ 2 - ((c ^ M) ^ 2 - 1) * Y ^ 2 = 1 ∧
  X - 1 = (c ^ M - 1) * H0 ∧
  c ^ M * X * Y - n = ((c ^ M) ^ 2 - 1) * J

/-- Witness tuple for the two-Pell integer system `I_{a,M}(n)`. -/
structure PellIntWitness (R : Type*) where
  X1 : R
  Y1 : R
  H1 : R
  J1 : R
  X2 : R
  Y2 : R
  H2 : R
  J2 : R
deriving DecidableEq

/-- The two-Pell integer test `I_{a,M}(n)` combining `c = a` and `c = a + n`. -/
def PellIntSystem {R : Type*} [CommRing R] (M : ℕ) (a n : R) (w : PellIntWitness R) : Prop :=
  PellSingleEq M a n w.X1 w.Y1 w.H1 w.J1 ∧
  PellSingleEq M (a + n) n w.X2 w.Y2 w.H2 w.J2

/-- Witness tuple for the natural-number system `N_{a,M}(n)`. -/
structure PellNatWitness (R : Type*) where
  wn : PellIntWitness R
  m : R
  wm : PellIntWitness R
  Z : R
deriving DecidableEq

/-- The two-Pell natural-number test `N_{a,M}(n)`. -/
def PellNatSystem {R : Type*} [CommRing R] (M : ℕ) (a n : R) (w : PellNatWitness R) : Prop :=
  PellIntSystem M a n w.wn ∧
  PellIntSystem M a w.m w.wm ∧
  4 * w.wn.X1 + 3 * w.wn.Y1 - 4 * w.m = (4 * a ^ M - 5) * w.Z

/-- Single-fold definability of `ℤ` inside `R` by `I_{a,M}`. -/
def SingleFoldPellInt {R : Type*} [CommRing R] (M : ℕ) (a : R) : Prop :=
  (∀ k : ℤ, ∃! w : PellIntWitness R, PellIntSystem M a (k : R) w) ∧
  (∀ n : R, (∃ w : PellIntWitness R, PellIntSystem M a n w) → ∃ k : ℤ, n = (k : R))

/-- Single-fold definability of `ℕ` inside `R` by `N_{a,M}`. -/
def SingleFoldPellNat {R : Type*} [CommRing R] (M : ℕ) (a : R) : Prop :=
  (∀ k : ℕ, ∃! w : PellNatWitness R, PellNatSystem M a (k : R) w) ∧
  (∀ n : R, (∃ w : PellNatWitness R, PellNatSystem M a n w) → ∃ k : ℕ, n = (k : R))

/-- Finite-subset Laurent-embedding hypothesis of the Uniform Laurent Two-Pell Theorem:
every finite subset `S ⊆ R` containing `a` lies in a unital subring `A ≤ R` admitting an
injective ring homomorphism into `K[ξ, ξ⁻¹]` over an algebraically closed characteristic-zero
field `K` sending `a` to a nonconstant Laurent polynomial. -/
def LaurentEmbeddable (R : Type u) [CommRing R] (a : R) : Prop :=
  ∀ S : Finset R, a ∈ S →
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (A : Subring R) (φ : A →+* LaurentPolynomial K) (ha : a ∈ A),
      (∀ x ∈ S, x ∈ A) ∧
      Function.Injective φ ∧
      IsNonconstantLaurent (φ ⟨a, ha⟩)

/-- Iteratively combine a list of integer polynomials into a single polynomial via
`U^2 - D * V^2 = 0`. -/
noncomputable def combinePolys {σ : Type*} (D : MvPolynomial σ ℤ) :
    List (MvPolynomial σ ℤ) → MvPolynomial σ ℤ
  | [] => 0
  | [p] => p
  | p :: rest => p ^ 2 - D * (combinePolys D rest) ^ 2

/-- Evaluation of a single parametric integer polynomial `P(A, X_1, ..., X_r, W_1, ..., W_m)`
inside any commutative ring `R`. -/
noncomputable def evalParamPoly {R : Type*} [CommRing R] {r m : ℕ}
    (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ)
    (a : R) (x : Fin r → R) (w : Fin m → R) : R :=
  MvPolynomial.aeval (Option.elim' a (Sum.elim x w)) P

/-- Single-fold Diophantine definability of `S ⊆ ℤ^r` inside `R` with named parameter `a`
by a single polynomial `P(A, X, W) ∈ ℤ[A, X, W]`. -/
def SingleFoldPolyDef {R : Type*} [CommRing R] {r m : ℕ}
    (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ)
    (a : R) (S : Set (Fin r → ℤ)) : Prop :=
  (∀ n : Fin r → ℤ, n ∈ S →
    ∃! w : Fin m → R, evalParamPoly P a (fun i => (n i : R)) w = 0) ∧
  (∀ x : Fin r → R, (∃ w : Fin m → R, evalParamPoly P a x w = 0) →
    ∃ n : Fin r → ℤ, n ∈ S ∧ x = fun i => (n i : R))

/-- Uniform polynomial witness property over `ℤ[A]`: for every `n ∈ S`, there exist
univariate integer polynomials `w_j(A) ∈ ℤ[A]` solving `P(A, n, w(A)) = 0` identically
in `ℤ[A]`. -/
def HasUniformIntPolyWitness {r m : ℕ}
    (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ) (S : Set (Fin r → ℤ)) : Prop :=
  ∀ n : Fin r → ℤ, n ∈ S →
    ∃ w : Fin m → Polynomial ℤ,
      evalParamPoly P Polynomial.X (fun i => (n i : Polynomial ℤ)) w = 0

/-- Parameter-free positive universal-existential (`∀A ∃W P(A, x, W) = 0`) definability of
`S ⊆ ℤ^r` in `R`. -/
def ParamFreeAEDef {R : Type*} [CommRing R] {r m : ℕ}
    (P : MvPolynomial (Option (Fin r ⊕ Fin m)) ℤ) (S : Set (Fin r → ℤ)) : Prop :=
  ∀ x : Fin r → R,
    (∀ a : R, ∃ w : Fin m → R, evalParamPoly P a x w = 0) ↔
    ∃ n : Fin r → ℤ, n ∈ S ∧ x = fun i => (n i : R)

/-- Solvability of a finite family of multivariate polynomials over a base ring `B`
in a `B`-algebra `E`. -/
def PolySystemHasSol {B E : Type*} [CommSemiring B] [CommSemiring E] [Algebra B E]
    {n : ℕ} (fs : Finset (MvPolynomial (Fin n) B)) : Prop :=
  ∃ x : Fin n → E, ∀ f ∈ fs, MvPolynomial.aeval x f = 0

/-- Single-equation solvability over a ring `E` with coefficients in `ℤ[a_1, ..., a_k]`
represented via an evaluation of `MvPolynomial (Fin k ⊕ Fin n) ℤ`. -/
def SingleParamEqHasSol {E : Type*} [CommRing E] {k n : ℕ}
    (p : MvPolynomial (Fin k ⊕ Fin n) ℤ) (params : Fin k → E) : Prop :=
  ∃ x : Fin n → E, MvPolynomial.aeval (Sum.elim params x) p = 0

/-- Abstract computability predicate for decision problems on `ℕ` (allowing undecidability
reductions without tying to a single machine model). -/
structure ComputabilityModel where
  IsDecidable : Set ℕ → Prop
  IsRE : Set ℕ → Prop
  many_one_decidable :
    ∀ {A B : Set ℕ} (f : ℕ → ℕ),
      (∀ n, n ∈ A ↔ f n ∈ B) → IsDecidable B → IsDecidable A
  exists_undecidable_re : ∃ U : Set ℕ, IsRE U ∧ ¬ IsDecidable U

/-! ### 4. Pure Transcendence and Relative Algebraic Closure -/

/-- `S ⊆ L` is a pure transcendence basis of `L / K`. -/
def IsPureTransBasis (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) : Prop :=
  AlgebraicIndependent K ((↑) : S → L) ∧
  IntermediateField.adjoin K S = ⊤

/-- `L / K` is purely transcendental. -/
def IsPurelyTranscendental (K L : Type*) [Field K] [Field L] [Algebra K L] : Prop :=
  ∃ S : Set L, IsPureTransBasis K S

/-- An intermediate field `K ≤ F` is relatively algebraically closed in `F`. -/
def IsRelAlgClosed {k F : Type*} [Field k] [Field F] [Algebra k F]
    (K : IntermediateField k F) : Prop :=
  ∀ x : F, IsIntegral K x → x ∈ K

/-- An intermediate field `K ≤ L` (both inside `F`) is relatively algebraically closed in `L`. -/
def IsRelAlgClosedIn {k F : Type*} [Field k] [Field F] [Algebra k F]
    (K L : IntermediateField k F) : Prop :=
  K ≤ L ∧ ∀ x : F, x ∈ L → IsIntegral K x → x ∈ K

/-- Explicit evaluation of a tuple of elements of `F` over `k` as a pure transcendence basis
of an intermediate field `L` over `K`. -/
def IsStepPureTransBasis {k F : Type*} [Field k] [Field F] [Algebra k F]
    (K L : IntermediateField k F) (B : Set F) : Prop :=
  K ≤ L ∧
  B ⊆ (L : Set F) ∧
  AlgebraicIndependent K ((↑) : B → F) ∧
  (IntermediateField.adjoin k ((K : Set F) ∪ B) = L)

/-! ### 5. Galois Involution Groups, CM Types, and Additive CM Weights -/

/-- A group `Γ` equipped with a distinguished central involution `c` (modeling complex
conjugation in the Galois group of a finite Galois CM field). -/
structure InvolutionGroup (Γ : Type*) [Group Γ] where
  c : Γ
  c_sq : c * c = 1
  c_ne_one : c ≠ 1
  c_central : ∀ g : Γ, c * g = g * c

/-- A CM type `Φ ⊆ Γ` satisfies `Φ ⊔ c Φ = Γ`. -/
def IsCMType {Γ : Type*} [Group Γ] (G : InvolutionGroup Γ) (Φ : Set Γ) : Prop :=
  ∀ σ : Γ, σ ∈ Φ ↔ G.c * σ ∉ Φ

/-- Reflex inversion `Ψ = Φ⁻¹` of a subset `Φ ⊆ Γ`. -/
def cmReflex {Γ : Type*} [Group Γ] (Φ : Set Γ) : Set Γ :=
  {τ : Γ | τ⁻¹ ∈ Φ}

/-- Zero-one indicator of a subset `Φ ⊆ Γ` in `ℕ`. -/
noncomputable def cmIndicator {Γ : Type*} (Φ : Set Γ) (σ : Γ) : ℕ :=
  @ite ℕ (σ ∈ Φ) (Classical.propDecidable _) 1 0

/-- Abstract additive CM-weight structure on divisors of powers of `π` in an integral domain
`R` with `Rˣ = kˣ`. -/
structure CMWeightData (k R : Type*) [Field k] [CommRing R] [IsDomain R] [Algebra k R] where
  piVal : R
  pi_ne_zero : piVal ≠ 0
  pi_not_unit : ¬ IsUnit piVal
  units_eq_scalars : ∀ u : R, IsUnit u ↔ ∃ c : k, c ≠ 0 ∧ algebraMap k R c = u
  cmWeight : R → ℕ
  cmWeight_pi : cmWeight piVal = 2
  cmWeight_mul :
    ∀ a b : R, (∃ r : ℕ, a ∣ piVal ^ r) → (∃ r : ℕ, b ∣ piVal ^ r) →
      cmWeight (a * b) = cmWeight a + cmWeight b
  cmWeight_zero_iff :
    ∀ a : R, (∃ r : ℕ, a ∣ piVal ^ r) → (cmWeight a = 0 ↔ IsUnit a)
  cmWeight_reducible_of_ge_two :
    ∀ r : ℕ, ∀ a : R, a ∣ piVal ^ r → 2 ≤ cmWeight a → ¬ Irreducible a

/-- A domain `R` has infinitely many pairwise non-associate divisors of `x`. -/
def HasInfinitelyManyNonAssocDivisors {R : Type*} [CommRing R] (x : R) : Prop :=
  ∃ f : ℕ → R, (∀ n, f n ∣ x) ∧ (∀ n, Irreducible (f n)) ∧
    ∀ m n, m ≠ n → ¬ Associated (f m) (f n)

/-! ### 6. Discrete Additive Valuations and Explicit Elliptic Curve `E : y^2 = x^3 + x + 1` -/

/-- Additive discrete valuation on a field `F` with residue field `κ`. -/
structure AdditiveDiscreteVal (F κ : Type*) [Field F] [Field κ] where
  val : F → WithTop ℤ
  val_zero : val 0 = ⊤
  val_eq_top_iff : ∀ x : F, val x = ⊤ ↔ x = 0
  val_one : val 1 = 0
  val_mul : ∀ x y : F, val (x * y) = val x + val y
  val_add_ge : ∀ x y : F, min (val x) (val y) ≤ val (x + y)
  res : F → κ
  res_one : res 1 = 1
  res_zero : res 0 = 0
  res_add : ∀ x y : F, (0 : WithTop ℤ) ≤ val x → (0 : WithTop ℤ) ≤ val y →
    res (x + y) = res x + res y
  res_mul : ∀ x y : F, (0 : WithTop ℤ) ≤ val x → (0 : WithTop ℤ) ≤ val y →
    res (x * y) = res x * res y
  res_eq_zero_of_pos : ∀ x : F, (0 : WithTop ℤ) < val x → res x = 0

/-- Cubic polynomial `P(x) = x^3 + x + 1` defining `E : y^2 = x^3 + x + 1`. -/
def ellipticPolyE (x : ℚ) : ℚ := x ^ 3 + x + 1

/-- Discriminant `Δ = -16(4 A^3 + 27 B^2)` of `E : y^2 = x^3 + x + 1`. -/
def ellipticDiscE : ℚ := -16 * (4 * (1 : ℚ) ^ 3 + 27 * (1 : ℚ) ^ 2)

/-- `j`-invariant `j(E) = -1728 (4 A)^3 / Δ` of `E : y^2 = x^3 + x + 1`. -/
def ellipticJInvE : ℚ := -1728 * (4 * (1 : ℚ)) ^ 3 / ellipticDiscE

/-- Affine curve equation `y^2 = x^3 + x + 1`. -/
def ellipticOnE (P : ℚ × ℚ) : Prop := P.2 ^ 2 = ellipticPolyE P.1

/-- Affine doubling formula on `E : y^2 = x^3 + x + 1` (valid when `y ≠ 0`). -/
def ellipticDoubleE (P : ℚ × ℚ) : ℚ × ℚ :=
  let lam := (3 * P.1 ^ 2 + 1) / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  let y2 := lam * (P.1 - x2) - P.2
  (x2, y2)

/-- Square-class independence of `f : Fin m → Fˣ` in `Fˣ / (Fˣ)^2`: no nonempty subset
product is a square in `F`. -/
def SquareClassIndep {F : Type*} [Field F] {m : ℕ} (f : Fin m → F) : Prop :=
  (∀ i, f i ≠ 0) ∧
  ∀ S : Finset (Fin m), S.Nonempty → ¬ IsSquare (∏ i ∈ S, f i)

end PeriodFieldH10

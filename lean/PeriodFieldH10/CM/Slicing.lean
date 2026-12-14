/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import PeriodFieldH10.Defs.Core

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Central Complex Conjugation, Horizontal Zero-One CM-Type Slicing, and Reflex Inversion

Unconditional pure-Mathlib proofs of the combinatorial and Galois-group core of Section 4.2:
1. Polarization equivariance `χ + c·χ = d(χ) · χ_π` forces `c` into the center `Z(Γ)`.
2. Horizontal zero-one CM-type slicing: any `w : Γ → ℕ` with constant conjugate sum
   `w(σ) + w(c σ) = s` decomposes as `w(σ) = ∑_{j : Fin s} 1_{Φ_j}(σ)` for `s` exact CM types.
3. Reflex inversion `Ψ = Φ⁻¹` and complement `{τ | c τ ∈ Φ}` preserve the CM-type property.
-/

@[expose] public section

namespace PeriodFieldH10

universe u

open scoped BigOperators

private def orbitSetoid {Γ : Type u} [Group Γ] (G : InvolutionGroup Γ) : Setoid Γ where
  r σ τ := σ = τ ∨ σ = G.c * τ
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro σ τ (rfl | rfl)
        · exact Or.inl rfl
        · right
          rw [← mul_assoc, G.c_sq, one_mul]
      trans := by
        rintro σ τ ρ (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left
          rw [← mul_assoc, G.c_sq, one_mul] }

private lemma card_fin_lt (s k : ℕ) (hk : k ≤ s) :
    (Finset.univ.filter (fun j : Fin s => j.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun j : Fin s => j.val < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun (j : Fin s) _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j1 _ j2 _ h
      exact Fin.ext h
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hmk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma card_fin_ge (s k : ℕ) (hk : k ≤ s) :
    (Finset.univ.filter (fun j : Fin s => k ≤ j.val)).card = s - k := by
  have hcompl : (Finset.univ.filter (fun j : Fin s => k ≤ j.val)).card +
      (Finset.univ.filter (fun j : Fin s => j.val < k)).card = s := by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin s => k ≤ j.val))
        (Finset.univ.filter (fun j : Fin s => j.val < k)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      omega
    have hunion : Finset.univ.filter (fun j : Fin s => k ≤ j.val) ∪
        Finset.univ.filter (fun j : Fin s => j.val < k) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  rw [card_fin_lt s k hk] at hcompl
  omega

/-- Section 4.2 (Polarization forces central complex conjugation, horizontal zero-one
CM-type slicing, and reflex inversion). -/
theorem cm_type_horizontal_slicing_and_central_conjugation :
    (∀ {Γ X : Type u} [Group Γ] [AddCommGroup X]
      (act : Γ → X →+ X) (χπ : X) (d : X → ℤ) (c : Γ),
      (∀ g h x, act (g * h) x = act g (act h x)) →
      (∀ g h, (∀ x, act g x = act h x) → g = h) →
      (∀ g, act g χπ = χπ) →
      (∀ g x, d (act g x) = d x) →
      (∀ x, x + act c x = d x • χπ) →
      ∀ g : Γ, c * g = g * c) ∧
    (∀ {Γ : Type u} [Group Γ] (G : InvolutionGroup Γ) (s : ℕ) (w : Γ → ℕ),
      (∀ σ : Γ, w σ + w (G.c * σ) = s) →
      ∃ Φ : Fin s → Set Γ,
        (∀ j, IsCMType G (Φ j)) ∧
        ∀ σ : Γ, w σ = ∑ j : Fin s, cmIndicator (Φ j) σ) ∧
    (∀ {Γ : Type u} [Group Γ] (G : InvolutionGroup Γ) (Φ : Set Γ),
      IsCMType G Φ →
      IsCMType G (cmReflex Φ) ∧
      (∀ σ : Γ, cmIndicator (cmReflex Φ) σ⁻¹ = cmIndicator Φ σ) ∧
      IsCMType G {τ : Γ | G.c * τ ∈ Φ}) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Polarization forces `c ∈ Z(Γ)`
    intro Γ X _ _ act χπ d c hmul hfaith hfix hd hpol g
    apply hfaith
    intro x
    have h1 : act g x + act (g * c) x = d x • χπ := by
      rw [hmul, ← map_add, hpol x, map_zsmul, hfix g]
    have h2 : act g x + act (c * g) x = d x • χπ := by
      rw [hmul, hpol (act g x), hd g x]
    have h3 : act g x + act (c * g) x = act g x + act (g * c) x := by rw [h2, h1]
    exact add_left_cancel h3
  · -- Part 2: Horizontal zero-one CM-type slicing
    intro Γ _ G s w hw
    classical
    let _ : Setoid Γ := orbitSetoid G
    let rep : Γ → Γ := fun σ => Quotient.out (Quotient.mk' σ)
    have hrep_rel : ∀ σ : Γ, σ = rep σ ∨ σ = G.c * rep σ := fun σ =>
      Quotient.exact (Quotient.out_eq (Quotient.mk' σ)).symm
    have hrep_c : ∀ σ : Γ, rep (G.c * σ) = rep σ := by
      intro σ
      have heq : Quotient.mk' (G.c * σ) = Quotient.mk' σ :=
        Quotient.sound (Or.inr rfl)
      simp only [rep, heq]
    have hc_ne : ∀ σ : Γ, G.c * σ ≠ σ := by
      intro σ h
      have h1 : G.c * σ = 1 * σ := by rw [one_mul]; exact h
      exact G.c_ne_one (mul_right_cancel h1)
    let Φ : Fin s → Set Γ := fun j =>
      {σ : Γ | (σ = rep σ ∧ j.val < w σ) ∨ (σ ≠ rep σ ∧ w (G.c * σ) ≤ j.val)}
    refine ⟨Φ, ?_, ?_⟩
    · intro j σ
      change ((σ = rep σ ∧ j.val < w σ) ∨ (σ ≠ rep σ ∧ w (G.c * σ) ≤ j.val)) ↔
        ¬ ((G.c * σ = rep (G.c * σ) ∧ j.val < w (G.c * σ)) ∨
          (G.c * σ ≠ rep (G.c * σ) ∧ w (G.c * (G.c * σ)) ≤ j.val))
      rw [hrep_c σ, ← mul_assoc, G.c_sq, one_mul]
      rcases hrep_rel σ with h | h
      · have hne : G.c * σ ≠ rep σ := fun h0 => hc_ne σ (h0.trans h.symm)
        constructor
        · rintro (⟨_, hlt⟩ | ⟨hc, _⟩)
          · rintro (⟨hbad, _⟩ | ⟨_, hge⟩)
            · exact hne hbad
            · omega
          · exact absurd h hc
        · intro hnot
          left
          refine ⟨h, ?_⟩
          by_contra hge
          exact hnot (Or.inr ⟨hne, by omega⟩)
      · have hne : σ ≠ rep σ := fun h0 => hc_ne (rep σ) (h.symm.trans h0)
        have heq : G.c * σ = rep σ := by
          conv_lhs => rw [h]
          rw [← mul_assoc, G.c_sq, one_mul]
        constructor
        · rintro (⟨hbad, _⟩ | ⟨_, hge⟩)
          · exact absurd hbad hne
          · rintro (⟨_, hlt⟩ | ⟨hc, _⟩)
            · omega
            · exact hc heq
        · intro hnot
          right
          refine ⟨hne, ?_⟩
          by_contra hlt
          exact hnot (Or.inl ⟨heq, by omega⟩)
    · intro σ
      have hsum_card : ∑ j : Fin s, cmIndicator (Φ j) σ =
          (Finset.univ.filter (fun j : Fin s => σ ∈ Φ j)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro j _
        dsimp only [cmIndicator]
        by_cases hmem : σ ∈ Φ j
        · simp [hmem]
        · simp [hmem]
      rw [hsum_card]
      rcases hrep_rel σ with h | h
      · have hfilt : Finset.univ.filter (fun j : Fin s => σ ∈ Φ j) =
            Finset.univ.filter (fun j : Fin s => j.val < w σ) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨_, hlt⟩ | ⟨hc, _⟩)
            · exact hlt
            · exact absurd h hc
          · intro hlt; exact Or.inl ⟨h, hlt⟩
        rw [hfilt, card_fin_lt s (w σ) (by have := hw σ; omega)]
      · have hne : σ ≠ rep σ := fun h0 => hc_ne (rep σ) (h.symm.trans h0)
        have hfilt : Finset.univ.filter (fun j : Fin s => σ ∈ Φ j) =
            Finset.univ.filter (fun j : Fin s => w (G.c * σ) ≤ j.val) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨hbad, _⟩ | ⟨_, hge⟩)
            · exact absurd hbad hne
            · exact hge
          · intro hge; exact Or.inr ⟨hne, hge⟩
        have hle : w (G.c * σ) ≤ s := by have := hw σ; omega
        rw [hfilt, card_fin_ge s (w (G.c * σ)) hle]
        have := hw σ
        omega
  · -- Part 3: Reflex inversion & complement
    intro Γ _ G Φ hΦ
    have hc_inv : G.c⁻¹ = G.c := inv_eq_of_mul_eq_one_right G.c_sq
    refine ⟨?_, ?_, ?_⟩
    · intro τ
      change τ⁻¹ ∈ Φ ↔ (G.c * τ)⁻¹ ∉ Φ
      rw [mul_inv_rev, hc_inv, ← G.c_central]
      exact hΦ τ⁻¹
    · intro σ
      dsimp only [cmIndicator, cmReflex]
      have hiff : σ⁻¹⁻¹ ∈ Φ ↔ σ ∈ Φ := by rw [inv_inv]
      by_cases h : σ ∈ Φ
      · simp [h]
      · simp [h]
    · intro τ
      change G.c * τ ∈ Φ ↔ G.c * (G.c * τ) ∉ Φ
      rw [← mul_assoc, G.c_sq, one_mul]
      have h := hΦ τ
      constructor
      · intro hc hτ; exact (h.mp hτ) hc
      · intro hnot; by_contra hnc; exact hnot (h.mpr hnc)

end PeriodFieldH10

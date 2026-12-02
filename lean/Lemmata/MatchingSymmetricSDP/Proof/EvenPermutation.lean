module

public import Lemmata.MatchingSymmetricSDP.Defs
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Perfect matchings with the same edges inside a set

Two perfect matchings with the same edges inside a set `W` are mapped to each other by a
permutation that fixes `W` pointwise. The permutation is a product of transpositions of vertices
outside `W`: as long as the matchings differ, they differ at a vertex `v` whose two partners lie
outside `W`, and conjugating the first matching by the transposition of these partners makes the
matchings agree at `v` without destroying an agreement. If `W` has fewer than half of the
vertices, the second matching has an edge outside `W`, and the transposition of its ends corrects
the sign.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- A vertex of `W` at which two matchings with the same edges inside `W` differ has both
partners outside `W`. -/
theorem AgreeOn.notMem {W : Finset V} {μ₁ μ₂ : V → V} (h : AgreeOn W μ₁ μ₂) {x : V}
    (hx : x ∈ W) (hne : μ₁ x ≠ μ₂ x) : μ₁ x ∉ W ∧ μ₂ x ∉ W :=
  ⟨fun h1 => hne (h x hx (Or.inl h1)), fun h2 => hne (h x hx (Or.inr h2))⟩

omit [DecidableEq V] in
/-- If two perfect matchings with the same edges inside `W` differ, they differ at a vertex whose
two partners lie outside `W`. -/
theorem exists_differ_outside {W : Finset V} {μ₁ μ₂ : V → V} (h₁ : IsPerfectMatching μ₁)
    (h₂ : IsPerfectMatching μ₂) (h : AgreeOn W μ₁ μ₂) {u : V} (hu : μ₁ u ≠ μ₂ u) :
    ∃ v, μ₁ v ≠ μ₂ v ∧ μ₁ v ∉ W ∧ μ₂ v ∉ W := by
  by_cases huW : u ∈ W
  · exact ⟨u, hu, h.notMem huW hu⟩
  · by_cases h1 : μ₁ u ∈ W
    · have hne : μ₁ (μ₁ u) ≠ μ₂ (μ₁ u) := by
        rw [h₁.1]
        intro e
        have e2 := congrArg μ₂ e
        rw [h₂.1] at e2
        exact hu e2.symm
      exact ⟨μ₁ u, hne, h.notMem h1 hne⟩
    · by_cases h2 : μ₂ u ∈ W
      · have hne : μ₁ (μ₂ u) ≠ μ₂ (μ₂ u) := by
          rw [h₂.1]
          intro e
          have e2 := congrArg μ₁ e
          rw [h₁.1] at e2
          exact hu e2.symm
        exact ⟨μ₂ u, hne, h.notMem h2 hne⟩
      · exact ⟨u, hu, h1, h2⟩

/-- Conjugating the first matching by the transposition of the two partners of `v` makes the
matchings agree at `v`. -/
theorem conjMap_swap_self {μ₁ μ₂ : V → V} (h₁ : IsPerfectMatching μ₁)
    (h₂ : IsPerfectMatching μ₂) (v : V) :
    conjMap (swap (μ₁ v) (μ₂ v)) μ₁ v = μ₂ v := by
  rw [conjMap_apply, symm_swap, swap_apply_of_ne_of_ne (h₁.2 v).symm (h₂.2 v).symm,
    swap_apply_left]

/-- Conjugating the first matching by the transposition of the two partners of a vertex at which
the matchings differ keeps every agreement. -/
theorem conjMap_swap_of_eq {μ₁ μ₂ : V → V} (h₁ : IsPerfectMatching μ₁)
    (h₂ : IsPerfectMatching μ₂) {v : V} (hv : μ₁ v ≠ μ₂ v) {x : V} (hx : μ₁ x = μ₂ x) :
    conjMap (swap (μ₁ v) (μ₂ v)) μ₁ x = μ₂ x := by
  have hxv : x ≠ v := fun e => hv (e ▸ hx)
  have hxa : x ≠ μ₁ v := by
    intro e
    rw [e, h₁.1] at hx
    have e2 := congrArg μ₂ hx
    rw [h₂.1] at e2
    exact hv e2.symm
  have hxb : x ≠ μ₂ v := by
    intro e
    rw [e, h₂.1] at hx
    have e2 := congrArg μ₁ hx
    rw [h₁.1] at e2
    exact hv e2.symm
  have hya : μ₁ x ≠ μ₁ v := by
    intro e
    have e2 := congrArg μ₁ e
    rw [h₁.1, h₁.1] at e2
    exact hxv e2
  have hyb : μ₁ x ≠ μ₂ v := by
    intro e
    rw [hx] at e
    have e2 := congrArg μ₂ e
    rw [h₂.1, h₂.1] at e2
    exact hxv e2
  rw [conjMap_apply, symm_swap, swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne hya hyb,
    hx]

/-- Two perfect matchings with the same edges inside `W` are conjugate by a permutation that
fixes `W` pointwise. -/
theorem exists_perm_of_agreeOn [Fintype V] (W : Finset V) {μ₂ : V → V}
    (h₂ : IsPerfectMatching μ₂) :
    ∀ (m : ℕ) (μ₁ : V → V), IsPerfectMatching μ₁ → AgreeOn W μ₁ μ₂ →
      (Finset.univ.filter fun x => μ₁ x ≠ μ₂ x).card = m →
      ∃ σ : Perm V, (∀ w ∈ W, σ w = w) ∧ ∀ x, σ (μ₁ (σ.symm x)) = μ₂ x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro μ₁ h₁ h hm
    by_cases hex : ∃ u, μ₁ u ≠ μ₂ u
    · obtain ⟨u, hu⟩ := hex
      obtain ⟨v, hv, hva, hvb⟩ := exists_differ_outside h₁ h₂ h hu
      set τ : Perm V := swap (μ₁ v) (μ₂ v) with hτ
      have hτW : ∀ w ∈ W, τ w = w := fun w hw =>
        swap_apply_of_ne_of_ne (fun e => hva (e ▸ hw)) (fun e => hvb (e ▸ hw))
      have hagree : AgreeOn W (conjMap τ μ₁) μ₂ := by
        intro w hw hor
        refine conjMap_swap_of_eq h₁ h₂ hv (h w hw ?_)
        rcases hor with h1 | h2
        · left
          rw [conjMap_apply, hτ, symm_swap, ← hτ, hτW w hw] at h1
          by_cases e1 : μ₁ w = μ₁ v
          · rw [e1, hτ, swap_apply_left] at h1
            exact absurd h1 hvb
          · by_cases e2 : μ₁ w = μ₂ v
            · rw [e2, hτ, swap_apply_right] at h1
              exact absurd h1 hva
            · rwa [hτ, swap_apply_of_ne_of_ne e1 e2] at h1
        · exact Or.inr h2
      have hlt : (Finset.univ.filter fun x => conjMap τ μ₁ x ≠ μ₂ x).card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨v, ?_, ?_⟩)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, fun e => hx.2 (conjMap_swap_of_eq h₁ h₂ hv e)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        · rw [Finset.mem_filter, not_and, not_not]
          exact fun _ => conjMap_swap_self h₁ h₂ v
      obtain ⟨σ, hσW, hσ⟩ := ih _ hlt (conjMap τ μ₁) (h₁.conjMap τ) hagree rfl
      refine ⟨σ * τ, fun w hw => ?_, fun x => ?_⟩
      · rw [Perm.mul_apply, hτW w hw, hσW w hw]
      · exact hσ x
    · push Not at hex
      exact ⟨1, fun _ _ => rfl, fun x => hex x⟩

/-- **Lemma 3.1.** Two perfect matchings with the same edges inside a set `W` of fewer than half
of the vertices are conjugate by an even permutation that fixes `W` pointwise. -/
theorem exists_even_perm_of_agreeOn [Fintype V] (W : Finset V) {μ₁ μ₂ : V → V}
    (h₁ : IsPerfectMatching μ₁) (h₂ : IsPerfectMatching μ₂)
    (hW : 2 * W.card < Fintype.card V) (h : AgreeOn W μ₁ μ₂) :
    ∃ σ ∈ alternatingGroup V, (∀ w ∈ W, σ w = w) ∧ ∀ x, σ (μ₁ (σ.symm x)) = μ₂ x := by
  obtain ⟨σ, hσW, hσ⟩ := exists_perm_of_agreeOn W h₂ _ μ₁ h₁ h rfl
  by_cases hs : σ ∈ alternatingGroup V
  · exact ⟨σ, hs, hσW, hσ⟩
  · obtain ⟨u, hu⟩ : ∃ u, u ∉ W ∪ W.image μ₂ := by
      by_contra hall
      push Not at hall
      have h1 : Fintype.card V ≤ (W ∪ W.image μ₂).card := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card fun x _ => hall x
      have h2 := Finset.card_union_le W (W.image μ₂)
      have h3 := Finset.card_image_le (s := W) (f := μ₂)
      omega
    rw [Finset.mem_union, not_or] at hu
    have huW : μ₂ u ∉ W := fun hm => hu.2 (Finset.mem_image.mpr ⟨μ₂ u, hm, h₂.1 u⟩)
    set τ : Perm V := swap u (μ₂ u) with hτ
    have hτW : ∀ w ∈ W, τ w = w := fun w hw =>
      swap_apply_of_ne_of_ne (fun e => hu.1 (e ▸ hw)) (fun e => huW (e ▸ hw))
    have hτμ : ∀ x, τ (μ₂ (τ x)) = μ₂ x := by
      intro x
      by_cases e1 : x = u
      · rw [e1, hτ, swap_apply_left, h₂.1, swap_apply_left]
      · by_cases e2 : x = μ₂ u
        · rw [e2, hτ, swap_apply_right, swap_apply_right, h₂.1]
        · have e3 : μ₂ x ≠ u := fun e => e2 (by rw [← e, h₂.1])
          have e4 : μ₂ x ≠ μ₂ u := fun e => e1 (by
            have e5 := congrArg μ₂ e
            rwa [h₂.1, h₂.1] at e5)
          rw [hτ, swap_apply_of_ne_of_ne e1 e2, swap_apply_of_ne_of_ne e3 e4]
    refine ⟨τ * σ, ?_, fun w hw => ?_, fun x => ?_⟩
    · rw [Perm.mem_alternatingGroup] at hs ⊢
      have h1 : Perm.sign σ = -1 := (Int.units_eq_one_or _).resolve_left hs
      rw [Perm.sign_mul, h1, hτ, Perm.sign_swap (h₂.2 u).symm]
      rfl
    · rw [Perm.mul_apply, hσW w hw, hτW w hw]
    · have e : (τ * σ).symm x = σ.symm (τ x) := by
        change σ.symm (τ.symm x) = _
        rw [hτ, symm_swap]
      rw [Perm.mul_apply, e, hσ (τ x), hτμ x]

end Lemmata.MatchingSymmetricSDP

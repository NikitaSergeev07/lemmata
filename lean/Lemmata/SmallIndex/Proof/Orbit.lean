module

public import Lemmata.SmallIndex.Proof.Base
public import Lemmata.SmallIndex.Proof.Numeric

@[expose] public section

/-!
# A subgroup of small index has a large orbit

The even permutations in `G` lie in the stabilizer of every invariant set `U`, and the
alternating group is transitive on the sets of a given size. So the index of `G ∩ Alt` in the
alternating group is at least `C(n, |U|)`. If this index is less than `C(n, k)` with
`3k ≤ n + 2`, every invariant set has fewer than `k` or more than `n - k` elements, and some
orbit has more than `n - k` elements.
-/

namespace Lemmata.SmallIndex.Proof

open Equiv Equiv.Perm MulAction

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

/-- The index of the even permutations of `G` in the alternating group is at least the number
of sets with as many elements as an invariant set of `G`. -/
theorem choose_card_le_relIndex (hn : 3 ≤ Fintype.card α) {U : Finset α}
    (hU : IsInvariant G U) :
    (Fintype.card α).choose U.card ≤ G.relIndex (alternatingGroup α) := by
  have hcard : 3 ≤ Nat.card α := by rwa [Nat.card_eq_fintype_card]
  have htr : IsPretransitive (alternatingGroup α) (Set.powersetCard α U.card) :=
    Set.powersetCard.isPretransitive_alternatingGroup hcard
  let s : Set.powersetCard α U.card := ⟨U, rfl⟩
  have h1 : (stabilizer (alternatingGroup α) s).index = (Fintype.card α).choose U.card := by
    rw [index_stabilizer_of_transitive, Set.powersetCard.card, Nat.card_eq_fintype_card]
  have h2 : G.subgroupOf (alternatingGroup α) ≤ stabilizer (alternatingGroup α) s := by
    intro g hg
    rw [Subgroup.mem_subgroupOf] at hg
    rw [mem_stabilizer_iff]
    apply Subtype.ext
    refine (Set.powersetCard.coe_smul (g := g) (s := s)).trans ?_
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_smul_finset])
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hx
    exact hU g.1 hg y hy
  rw [← h1]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le h2)

/-- A group whose even permutations have index less than `C(n, k)` in the alternating group,
where `3k ≤ n + 2`, is transitive on the complement of an invariant set with fewer than `k`
elements. -/
theorem exists_large_orbit (hn : 3 ≤ Fintype.card α) {k : ℕ}
    (hk : 3 * k ≤ Fintype.card α + 2)
    (hidx : G.relIndex (alternatingGroup α) < (Fintype.card α).choose k) :
    ∃ W : Finset α, W.card < k ∧ IsInvariant G W ∧ ∀ a ∉ W, ∀ b ∉ W, ∃ g ∈ G, g a = b := by
  classical
  have hdich : ∀ U : Finset α, IsInvariant G U → U.card < k ∨ Fintype.card α < U.card + k := by
    intro U hU
    by_contra hcon
    push Not at hcon
    have h1 := choose_card_le_relIndex hn hU
    have h2 := choose_le_choose_of_mid hcon.1 hcon.2
    omega
  have hk0 : 0 < k := by
    by_contra hcon
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.choose_zero_right] at hidx
    have h1 : G.relIndex (alternatingGroup α) ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  -- an invariant set with fewer than `k` elements, as large as possible
  have hne : (Finset.univ.filter fun U : Finset α => IsInvariant G U ∧ U.card < k).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ hx => absurd hx (by simp),
      by simpa using hk0⟩⟩
  obtain ⟨U₀, hU₀mem, hU₀max⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨-, hU₀inv, hU₀card⟩ := Finset.mem_filter.mp hU₀mem
  obtain ⟨x, hx⟩ : ∃ x, x ∉ U₀ := by
    by_contra hcon
    push Not at hcon
    have h1 : U₀ = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [h1, Finset.card_univ] at hU₀card
    omega
  -- the orbit of a point outside
  set O : Finset α := Finset.univ.filter fun y => ∃ g ∈ G, g x = y with hO
  have hOinv : IsInvariant G O := by
    intro h hh y hy
    obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h * g, G.mul_mem hh hg, rfl⟩
  have hxO : x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, G.one_mem, rfl⟩
  have hunion : IsInvariant G (U₀ ∪ O) := by
    intro g hg y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union_left _ (hU₀inv g hg y hy)
    · exact Finset.mem_union_right _ (hOinv g hg y hy)
  have hlt : U₀.card < (U₀ ∪ O).card := Finset.card_lt_card (by
    refine ⟨Finset.subset_union_left, fun hcon => hx (hcon (Finset.mem_union_right _ hxO))⟩)
  have hbig : Fintype.card α < (U₀ ∪ O).card + k := by
    rcases hdich _ hunion with h | h
    · have := hU₀max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion, h⟩)
      omega
    · exact h
  have hle : (U₀ ∪ O).card ≤ U₀.card + O.card := Finset.card_union_le _ _
  have hObig : Fintype.card α < O.card + k := by
    rcases hdich _ hOinv with h | h
    · omega
    · exact h
  refine ⟨Oᶜ, ?_, isInvariant_compl hOinv, ?_⟩
  · rw [Finset.card_compl]
    have := Finset.card_le_univ O
    omega
  · intro a ha b hb
    rw [Finset.mem_compl, not_not] at ha hb
    obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨h, hh, rfl⟩ := (Finset.mem_filter.mp hb).2
    exact ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg), by simp⟩

end Lemmata.SmallIndex.Proof

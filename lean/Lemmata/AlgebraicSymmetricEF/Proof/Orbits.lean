module

public import Lemmata.AlgebraicSymmetricEF.Defs

@[expose] public section

/-!
# Small sets with an action of the alternating group

If the alternating group of degree `n ≥ 10` acts on a set with fewer than `n (n - 1) / 2`
elements, the stabilizer of an element has index less than `C(n, 2)`. By the theorem on subgroups
of small index it contains all even permutations that fix pointwise an invariant set with at
most one point, so it is the whole group or the stabilizer of a point.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Equiv Equiv.Perm MulAction

variable {n : ℕ} {κ : Type*}

/-- The action of an even permutation on a point is its value. -/
theorem smul_point (g : alternatingGroup (Fin n)) (i : Fin n) :
    g • i = (g : Perm (Fin n)) i := rfl

/-- **Orbits of a small set.** If the alternating group of degree `n ≥ 10` acts on a set with
fewer than `n (n - 1) / 2` elements, the stabilizer of every element is the whole group or the
stabilizer of a point. -/
theorem stabilizer_eq_top_or_point [Fintype κ] [MulAction (alternatingGroup (Fin n)) κ]
    (hn : 10 ≤ n) (hκ : 2 * Fintype.card κ < n * (n - 1)) (k : κ) :
    stabilizer (alternatingGroup (Fin n)) k = ⊤ ∨
      ∃ i : Fin n, stabilizer (alternatingGroup (Fin n)) k =
        stabilizer (alternatingGroup (Fin n)) i := by
  set H := stabilizer (alternatingGroup (Fin n)) k with hH
  have hidx : H.index < (Fintype.card (Fin n)).choose 2 := by
    have h1 : H.index ≤ Fintype.card κ := by
      rw [hH, index_stabilizer, ← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card _
    rw [Fintype.card_fin, Nat.choose_two_right]
    have h2 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    omega
  obtain ⟨W, hW, hinv, hmem⟩ := SmallIndex.small_index_alternating H 2
    (by rw [Fintype.card_fin]; exact hn) (by rw [Fintype.card_fin]; omega) hidx
  by_cases hW0 : W = ∅
  · left
    rw [eq_top_iff]
    intro g _
    exact hmem g fun x hx => by rw [hW0] at hx; exact absurd hx (Finset.notMem_empty x)
  · right
    obtain ⟨i, hi⟩ : ∃ i, W = {i} := Finset.card_eq_one.mp (by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW0)
      omega)
    refine ⟨i, ?_⟩
    ext g
    rw [mem_stabilizer_iff (a := i), smul_point]
    constructor
    · intro hg
      have h1 := hinv g hg i (by rw [hi]; exact Finset.mem_singleton_self i)
      rwa [hi, Finset.mem_singleton] at h1
    · intro hg
      refine hmem g fun x hx => ?_
      rw [hi, Finset.mem_singleton] at hx
      rw [hx]
      exact hg

/-- The stabilizers of two different points in the alternating group of degree at least four
are different. -/
theorem point_eq_of_stabilizer_eq (hn : 4 ≤ n) {i i' : Fin n}
    (h : stabilizer (alternatingGroup (Fin n)) i = stabilizer (alternatingGroup (Fin n)) i') :
    i = i' := by
  by_contra hne
  have hcard : 1 < (Finset.univ \ {i, i'} : Finset (Fin n)).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {i, i'}
    have h2 : (Finset.univ ∩ {i, i'} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at ha hb
  have h3 : (swap a i' * swap a b).IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same ha.2 hab (Ne.symm hb.2)
  let g : alternatingGroup (Fin n) := ⟨swap a i' * swap a b, h3.mem_alternatingGroup⟩
  have hgi : g • i = i := by
    change (swap a i' * swap a b) i = i
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
      swap_apply_of_ne_of_ne (Ne.symm ha.1) hne]
  have hgi' : g • i' ≠ i' := by
    change (swap a i' * swap a b) i' ≠ i'
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm ha.2) (Ne.symm hb.2), swap_apply_right]
    exact ha.2
  have h4 : g ∈ stabilizer (alternatingGroup (Fin n)) i := hgi
  rw [h] at h4
  exact hgi' h4

end Lemmata.AlgebraicSymmetricEF.Proof

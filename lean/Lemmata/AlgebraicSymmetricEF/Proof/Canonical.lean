module

public import Lemmata.AlgebraicSymmetricEF.Defs

@[expose] public section

/-!
# Subgroups with the segment orbits, and exchanges

For `n ≥ 5` and `1 ≤ j < n`, the even permutations that map the first `j` points to the first
`j` points form a subgroup with the segment orbits for `j`, and there is an exchange for `j`. In
both cases an odd permutation with the wanted property is corrected by a transposition of two
further points that lie on the same side.
-/

namespace Lemmata.AlgebraicSymmetricEF

open Equiv Equiv.Perm

variable {n : ℕ}

namespace Proof

/-- A transposition of two points on the same side keeps every point on its side. -/
theorem side_swap {j : ℕ} {a b : Fin n} (hab : (a : ℕ) < j ↔ (b : ℕ) < j) (x : Fin n) :
    ((swap a b x : Fin n) : ℕ) < j ↔ (x : ℕ) < j := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact hab.symm
  · rw [h2]
    exact hab
  · rfl

/-- Outside a set of at most two points there are two different points on the same side. -/
theorem exists_pair (hn : 5 ≤ n) (j : ℕ) (X : Finset (Fin n)) (hX : X.card ≤ 2) :
    ∃ a b : Fin n, a ∉ X ∧ b ∉ X ∧ a ≠ b ∧ ((a : ℕ) < j ↔ (b : ℕ) < j) := by
  classical
  have hcard : (Finset.univ : Finset Bool).card < (Finset.univ \ X : Finset (Fin n)).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) X
    have h2 : (Finset.univ ∩ X : Finset (Fin n)).card ≤ X.card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [Finset.card_univ, Fintype.card_bool]
    omega
  obtain ⟨a, ha, b, hb, hab, hside⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun x : Fin n => decide ((x : ℕ) < j)) (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_sdiff] at ha hb
  exact ⟨a, b, ha.2, hb.2, hab, by simpa using hside⟩

/-- The product of two transpositions as an even permutation. -/
def swapSwap (p q a b : Fin n) (hpq : p ≠ q) (hab : a ≠ b) : alternatingGroup (Fin n) :=
  ⟨swap p q * swap a b, by
    rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hpq, Perm.sign_swap hab]
    decide⟩

theorem swapSwap_apply (p q a b : Fin n) (hpq : p ≠ q) (hab : a ≠ b) (x : Fin n) :
    ((swapSwap p q a b hpq hab : alternatingGroup (Fin n)) : Perm (Fin n)) x =
      swap p q (swap a b x) := rfl

/-- The group of the even permutations that keep the first `j` points has the segment orbits
for `j`. -/
theorem hasSegmentOrbits_segmentGroup (hn : 5 ≤ n) (j : ℕ) :
    HasSegmentOrbits (segmentGroup n j) j := by
  have key : ∀ i i' : Fin n, ((i : ℕ) < j ↔ (i' : ℕ) < j) →
      ∃ h ∈ segmentGroup n j, (h : Perm (Fin n)) i = i' := by
    intro i i' hside
    by_cases hii' : i = i'
    · exact ⟨1, Subgroup.one_mem _, by rw [hii']; rfl⟩
    · obtain ⟨a, b, ha, hb, hab, habside⟩ := exists_pair hn j {i, i'} Finset.card_le_two
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      refine ⟨swapSwap i i' a b hii' hab, fun x => ?_, ?_⟩
      · rw [swapSwap_apply, side_swap hside, side_swap habside]
      · rw [swapSwap_apply, swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
          swap_apply_left]
  refine ⟨fun h hh i => hh i, fun i i' hi hi' => key i i' ⟨fun _ => hi', fun _ => hi⟩,
    fun i i' hi hi' => key i i' ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩

/-- For `1 ≤ j < n` there is an exchange for `j`. -/
theorem exists_isExchange (hn : 5 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    ∃ ζ : alternatingGroup (Fin n), IsExchange ζ j := by
  let p : Fin n := ⟨j - 1, by omega⟩
  let q : Fin n := ⟨j, hjn⟩
  have hpq : p ≠ q := fun h => by
    have := congrArg Fin.val h
    simp only [p, q] at this
    omega
  obtain ⟨a, b, ha, hb, hab, habside⟩ := exists_pair hn j {p, q} Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  refine ⟨swapSwap p q a b hpq hab, fun x => ?_⟩
  rw [swapSwap_apply]
  have hpv : (p : ℕ) = j - 1 := rfl
  have hqv : (q : ℕ) = j := rfl
  by_cases hxp : x = p
  · rw [hxp, swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1), swap_apply_left, hqv, hpv]
    omega
  by_cases hxq : x = q
  · rw [hxq, swap_apply_of_ne_of_ne (Ne.symm ha.2) (Ne.symm hb.2), swap_apply_right, hqv, hpv]
    omega
  · have hy : swap a b x ≠ p ∧ swap a b x ≠ q := by
      rw [swap_apply_def]
      split_ifs with h1 h2
      · exact ⟨hb.1, hb.2⟩
      · exact ⟨ha.1, ha.2⟩
      · exact ⟨hxp, hxq⟩
    rw [swap_apply_of_ne_of_ne hy.1 hy.2, side_swap habside]
    have h1 : (x : ℕ) ≠ j - 1 := fun h => hxp (Fin.ext (by rw [hpv]; exact h))
    have h2 : (x : ℕ) ≠ j := fun h => hxq (Fin.ext (by rw [hqv]; exact h))
    omega

end Proof

end Lemmata.AlgebraicSymmetricEF

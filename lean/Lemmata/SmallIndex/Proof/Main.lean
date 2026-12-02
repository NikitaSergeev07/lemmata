module

public import Lemmata.SmallIndex.Proof.Linked
public import Lemmata.SmallIndex.Proof.Blocks
public import Lemmata.SmallIndex.Proof.Orbit

@[expose] public section

/-!
# Subgroups of small index contain a large alternating group

Let the even permutations of `G` have index less than `C(n, k)` in the alternating group, with
`4k ≤ n` and `n ≥ 10`. Then `G` is transitive on the complement of an invariant set `W` with
fewer than `k` elements. Bochert's bound gives a three-cycle of `G` that fixes `W` pointwise. If
all points outside `W` are linked to a point of this cycle, `G` contains all even permutations
fixing `W` pointwise. Otherwise the classes of linked points form at least two blocks of equal
size that `G` permutes, and `G` is too small.
-/

namespace Lemmata.SmallIndex.Proof

open Equiv Equiv.Perm Nat

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

/-- `n! ≤ 2 [Alt : G ∩ Alt] |G|`. -/
theorem factorial_le_relIndex_mul_card (hn : 2 ≤ Fintype.card α) :
    (Fintype.card α)! ≤ 2 * G.relIndex (alternatingGroup α) * Nat.card G := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h1 := Subgroup.relIndex_mul_card G (alternatingGroup α)
  have h2 : 2 * Nat.card (alternatingGroup α) = (Fintype.card α)! := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_perm]
  have h3 : Nat.card (G ⊓ alternatingGroup α : Subgroup (Perm α)) ≤ Nat.card G :=
    Subgroup.card_le_of_le inf_le_left
  calc (Fintype.card α)!
      = 2 * (G.relIndex (alternatingGroup α) *
          Nat.card (G ⊓ alternatingGroup α : Subgroup (Perm α))) := by rw [h1, h2]
    _ ≤ 2 * (G.relIndex (alternatingGroup α) * Nat.card G) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = 2 * G.relIndex (alternatingGroup α) * Nat.card G := by ring

/-- **Subgroups of small index.** If the even permutations of `G` have index less than
`C(n, k)` in the alternating group, where `4k ≤ n` and `n ≥ 10`, then `G` contains all even
permutations that fix pointwise an invariant set with fewer than `k` elements. -/
theorem small_index {k : ℕ} (hn : 10 ≤ Fintype.card α) (hk : 4 * k ≤ Fintype.card α)
    (hidx : G.relIndex (alternatingGroup α) < (Fintype.card α).choose k) :
    ∃ W : Finset α, W.card < k ∧ IsInvariant G W ∧
      ∀ g ∈ alternatingGroup α, FixesPointwise g W → g ∈ G := by
  classical
  obtain ⟨W, hWk, hWinv, htrans⟩ := exists_large_orbit (by omega) (by omega) hidx
  refine ⟨W, hWk, hWinv, ?_⟩
  have hfact := factorial_le_relIndex_mul_card (G := G) (show 2 ≤ Fintype.card α by omega)
  set n := Fintype.card α with hn_def
  set j := G.relIndex (alternatingGroup α) with hj
  have hWn : W.card ≤ n := Finset.card_le_univ W
  set d := n - W.card with hd_def
  have hd : 9 ≤ d := by omega
  have hk' : 4 * (k - W.card) ≤ d := by omega
  have hd9 : d = 9 → k - W.card ≤ 1 := by omega
  have hchoose : n.choose k ≤ n.choose W.card * d.choose (k - W.card) :=
    choose_le_choose_mul hWk.le
  have hnfact : n.choose W.card * (W.card ! * d !) = n ! := by
    rw [← Nat.choose_mul_factorial_mul_factorial hWn]
    ring
  have hPpos : 0 < W.card ! * d ! := by positivity
  -- a three-cycle of `G` that fixes `W` pointwise
  have hex : ∃ c ∈ G, c.IsThreeCycle ∧ FixesPointwise c W := by
    by_contra hcon
    push Not at hcon
    have h1 : Nat.card G * ((d + 1) / 2)! ≤ W.card ! * d ! := card_mul_factorial_le hWinv hcon
    have h6 := two_mul_choose_le_factorial hd hk' hd9
    have h7 : n.choose W.card * ((d + 1) / 2)! * (W.card ! * d !) ≤
        2 * j * (W.card ! * d !) := by
      calc n.choose W.card * ((d + 1) / 2)! * (W.card ! * d !)
          = (n.choose W.card * (W.card ! * d !)) * ((d + 1) / 2)! := by ring
        _ = n ! * ((d + 1) / 2)! := by rw [hnfact]
        _ ≤ (2 * j * Nat.card G) * ((d + 1) / 2)! := Nat.mul_le_mul_right _ hfact
        _ = 2 * j * (Nat.card G * ((d + 1) / 2)!) := by ring
        _ ≤ 2 * j * (W.card ! * d !) := Nat.mul_le_mul_left _ h1
    have h8 := Nat.le_of_mul_le_mul_right h7 hPpos
    have h9 : 2 * j < n.choose W.card * ((d + 1) / 2)! := by
      calc 2 * j < 2 * n.choose k := by omega
        _ ≤ 2 * (n.choose W.card * d.choose (k - W.card)) := Nat.mul_le_mul_left _ hchoose
        _ = n.choose W.card * (2 * d.choose (k - W.card)) := by ring
        _ ≤ n.choose W.card * ((d + 1) / 2)! := Nat.mul_le_mul_left _ h6
    omega
  obtain ⟨c, hcG, hc3, hcfix⟩ := hex
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ a := by
    by_contra hcon
    push Not at hcon
    exact hc3.ne_one (Perm.ext hcon)
  have haW : a ∉ W := fun h => ha (hcfix a h)
  by_cases hall : ∀ x, x ∉ W → Linked G a x
  · -- all points outside `W` are linked
    intro g hg hgfix
    refine mem_of_even_of_threeCycles (W := W) (fun t ht htfix => ?_) hg hgfix
    refine mem_of_isThreeCycle_of_linked ht fun x y hx hy => ?_
    have hxW : x ∉ W := fun h => hx (htfix x h)
    have hyW : y ∉ W := fun h => hy (htfix y h)
    exact linked_trans (linked_symm (hall x hxW)) (hall y hyW)
  · -- the classes of linked points are at least two blocks
    exfalso
    push Not at hall
    obtain ⟨x₀, hx₀W, hx₀⟩ := hall
    let b : α → Finset α := fun x => Finset.univ.filter fun y => Linked G x y
    have hb : ∀ x y, b x = b y ↔ Linked G x y := by
      intro x y
      constructor
      · intro h
        have hy : y ∈ b y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, linked_refl y⟩
        rw [← h] at hy
        exact (Finset.mem_filter.mp hy).2
      · intro h
        ext z
        simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hz => linked_trans (linked_symm h) hz, fun hz => linked_trans h hz⟩
    have hpres : ∀ g ∈ G, ∀ x y, x ∉ W → y ∉ W → b x = b y → b (g x) = b (g y) :=
      fun g hg x y _ _ h => (hb _ _).mpr (linked_apply hg ((hb _ _).mp h))
    set s := (Finset.univ.filter fun y => y ∉ W ∧ b y = b a).card with hs_def
    have hs : ∀ x, x ∉ W → (Finset.univ.filter fun y => y ∉ W ∧ b y = b x).card = s := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := htrans a haW x hx
      rw [hs_def]
      symm
      refine Finset.card_bij (fun y _ => g y) ?_ ?_ ?_
      · intro y hy
        obtain ⟨-, hyW, hyb⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hyW ((apply_mem_iff hWinv hg y).mp h), hpres g hg y a hyW haW hyb⟩
      · intro y _ y' _ h
        exact g.injective h
      · intro z hz
        obtain ⟨-, hzW, hzb⟩ := Finset.mem_filter.mp hz
        have hgz : g (g⁻¹ z) = z := by simp
        refine ⟨g⁻¹ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hgz⟩
        · intro h
          have h1 := hWinv g hg _ h
          rw [hgz] at h1
          exact hzW h1
        · have h1 := linked_apply (G.inv_mem hg) ((hb _ _).mp hzb)
          have h3 : g⁻¹ (g a) = a := by simp
          rw [h3] at h1
          exact (hb _ _).mpr h1
    set r := (Wᶜ.image b).card with hr_def
    have hrs : d = r * s := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := b) (s := Wᶜ) (t := Wᶜ.image b)
        (fun x hx => Finset.mem_image_of_mem b hx)
      rw [Finset.card_compl] at h1
      have h2 : ∀ β₀ ∈ Wᶜ.image b, (Wᶜ.filter fun x => b x = β₀).card = s := by
        intro β₀ hβ₀
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ₀
        rw [← hs x (Finset.mem_compl.mp hx)]
        congr 1
        ext y
        simp [Finset.mem_filter, Finset.mem_compl]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
      exact h1
    have hr2 : 2 ≤ r := by
      rw [hr_def]
      refine Finset.one_lt_card.mpr ⟨b a, Finset.mem_image_of_mem _ (Finset.mem_compl.mpr haW),
        b x₀, Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hx₀W), ?_⟩
      exact fun h => hx₀ ((hb _ _).mp h)
    have hs2 : 2 ≤ s := by
      have h1 : c.support ⊆ Finset.univ.filter fun y => y ∉ W ∧ b y = b a := by
        intro z hz
        have hz' : c z ≠ z := Perm.mem_support.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hz' (hcfix z h), ?_⟩
        exact (hb _ _).mpr (Or.inr ⟨c, hcG, hc3, hz', ha⟩)
      have h2 := Finset.card_le_card h1
      rw [hc3.card_support] at h2
      omega
    have hcount := card_le_of_blocks b r s hWinv hpres hs hr_def.symm
    have hW2 := factorial_pow_mul_factorial_le hr2 hs2
    rw [← hrs] at hW2
    have hdfact := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self d 2)
    have h3 := four_mul_choose_le_middle hd hk' hd9
    set M := (d / 2)! * (d - d / 2)! with hM
    have hMpos : 0 < W.card ! * M := by positivity
    have hN : Nat.card G ≤ W.card ! * (2 * M) := by
      calc Nat.card G ≤ W.card ! * s ! ^ r * r ! := hcount
        _ = W.card ! * (s ! ^ r * r !) := by ring
        _ ≤ W.card ! * (2 * M) := Nat.mul_le_mul_left _ hW2
    have h7 : n.choose W.card * d.choose (d / 2) * (W.card ! * M) ≤
        4 * j * (W.card ! * M) := by
      calc n.choose W.card * d.choose (d / 2) * (W.card ! * M)
          = n.choose W.card *
              (W.card ! * (d.choose (d / 2) * (d / 2)! * (d - d / 2)!)) := by
            rw [hM]
            ring
        _ = n ! := by rw [hdfact, hnfact]
        _ ≤ 2 * j * Nat.card G := hfact
        _ ≤ 2 * j * (W.card ! * (2 * M)) := Nat.mul_le_mul_left _ hN
        _ = 4 * j * (W.card ! * M) := by ring
    have h8 := Nat.le_of_mul_le_mul_right h7 hMpos
    have h9 : 4 * j < n.choose W.card * d.choose (d / 2) := by
      calc 4 * j < 4 * n.choose k := by omega
        _ ≤ 4 * (n.choose W.card * d.choose (k - W.card)) := Nat.mul_le_mul_left _ hchoose
        _ = n.choose W.card * (4 * d.choose (k - W.card)) := by ring
        _ ≤ n.choose W.card * d.choose (d / 2) := Nat.mul_le_mul_left _ h3
    omega

/-- **Subgroups of small index in the symmetric group.** A group of index less than `C(n, k)`
in the symmetric group, where `4k ≤ n` and `n ≥ 10`, contains all even permutations that fix
pointwise an invariant set with fewer than `k` elements. -/
theorem small_index_symmetric {k : ℕ} (hn : 10 ≤ Fintype.card α)
    (hk : 4 * k ≤ Fintype.card α) (hidx : G.index < (Fintype.card α).choose k) :
    ∃ W : Finset α, W.card < k ∧ IsInvariant G W ∧
      ∀ g ∈ alternatingGroup α, FixesPointwise g W → g ∈ G := by
  refine small_index hn hk (lt_of_le_of_lt ?_ hidx)
  have h := Subgroup.relIndex_le_of_le_right (H := G) (le_top : alternatingGroup α ≤ ⊤)
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  rwa [Subgroup.relIndex_top_right] at h

/-- **Subgroups of small index in the alternating group.** A subgroup of index less than
`C(n, k)` in the alternating group, where `4k ≤ n` and `n ≥ 10`, contains all even permutations
that fix pointwise an invariant set with fewer than `k` elements. -/
theorem small_index_alternating {k : ℕ} (H : Subgroup (alternatingGroup α))
    (hn : 10 ≤ Fintype.card α) (hk : 4 * k ≤ Fintype.card α)
    (hidx : H.index < (Fintype.card α).choose k) :
    ∃ W : Finset α, W.card < k ∧ (∀ g ∈ H, ∀ x ∈ W, (g : Perm α) x ∈ W) ∧
      ∀ g : alternatingGroup α, FixesPointwise (g : Perm α) W → g ∈ H := by
  have h1 : (H.map (alternatingGroup α).subtype).relIndex (alternatingGroup α) = H.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  obtain ⟨W, hWk, hWinv, hW⟩ := small_index (G := H.map (alternatingGroup α).subtype) hn hk
    (by rw [h1]; exact hidx)
  refine ⟨W, hWk, fun g hg x hx => hWinv g.1 (Subgroup.mem_map_of_mem _ hg) x hx,
    fun g hg => ?_⟩
  obtain ⟨h, hh, hhg⟩ := Subgroup.mem_map.mp (hW g.1 g.2 hg)
  have h2 : h = g := Subtype.ext hhg
  rwa [← h2]

end Lemmata.SmallIndex.Proof

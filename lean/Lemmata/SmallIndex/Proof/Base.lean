module

public import Lemmata.SmallIndex.Proof.Commutator

@[expose] public section

/-!
# Groups without three-cycles have small bases

Let `W` be invariant under `G` and suppose that no three-cycle of `G` fixes `W` pointwise. Take
a set `D₀` outside `W`, minimal such that `W ∪ D₀` is a base. Then the complement of `D₀` is a
base as well: an element `y ≠ 1` fixing it and an element `x ≠ 1` fixing `W ∪ D₀ ∖ {δ}`, for a
point `δ` moved by `y`, move only `δ` in common, so their commutator is a three-cycle. One of the
two bases has at most half of the points outside `W`, which bounds the order of `G`.
-/

namespace Lemmata.SmallIndex.Proof

open Equiv Equiv.Perm Nat

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {W : Finset α}

omit [Fintype α] [DecidableEq α] in
/-- An element of the group maps a point into an invariant set only if the point lies in it. -/
theorem apply_mem_iff (hW : IsInvariant G W) {g : Perm α} (hg : g ∈ G) (x : α) :
    g x ∈ W ↔ x ∈ W := by
  refine ⟨fun h => ?_, hW g hg x⟩
  have h1 := hW g⁻¹ (G.inv_mem hg) (g x) h
  have h2 : g⁻¹ (g x) = x := by simp
  rwa [h2] at h1

/-- The complement of an invariant set is invariant. -/
theorem isInvariant_compl (hW : IsInvariant G W) : IsInvariant G Wᶜ := fun g hg x hx => by
  rw [Finset.mem_compl] at hx ⊢
  rwa [apply_mem_iff hW hg]

/-- The complement of a minimal base, taken outside `W`, is a base. -/
theorem isBase_compl_of_minimal {D₀ : Finset α}
    (hno : ∀ t ∈ G, t.IsThreeCycle → ¬ FixesPointwise t W) (hdisj : Disjoint W D₀)
    (hD₀ : IsBase G (W ∪ D₀)) (hmin : ∀ δ ∈ D₀, ¬ IsBase G (W ∪ D₀.erase δ)) :
    IsBase G D₀ᶜ := by
  intro y hy hyfix
  by_contra hy1
  obtain ⟨δ, hδ⟩ : ∃ δ, y δ ≠ δ := by
    by_contra hcon
    push Not at hcon
    exact hy1 (Perm.ext hcon)
  have hδD : δ ∈ D₀ := by
    by_contra hcon
    exact hδ (hyfix δ (Finset.mem_compl.mpr hcon))
  have hnb := hmin δ hδD
  unfold IsBase at hnb
  push Not at hnb
  obtain ⟨x, hx, hxfix, hx1⟩ := hnb
  have hxδ : x δ ≠ δ := fun hcon => hx1 (hD₀ x hx fun z hz => by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hxfix z (Finset.mem_union_left _ hz)
    · by_cases hzδ : z = δ
      · rw [hzδ, hcon]
      · exact hxfix z (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzδ, hz⟩)))
  have hcomm : ∀ z, x z ≠ z → y z ≠ z → z = δ := fun z hxz hyz => by
    by_contra hzδ
    have hzD : z ∈ D₀ := by
      by_contra hcon
      exact hyz (hyfix z (Finset.mem_compl.mpr hcon))
    exact hxz (hxfix z (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzδ, hzD⟩)))
  have h3 := isThreeCycle_commutator hcomm hxδ hδ
  refine hno _ (G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem hx) (G.inv_mem hy)) hx) hy) h3 ?_
  intro z hz
  have hxz : x z = z := hxfix z (Finset.mem_union_left _ hz)
  have hyz : y z = z := hyfix z (Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hz))
  have hxz' : x⁻¹ z = z := by rw [Perm.inv_eq_iff_eq, hxz]
  have hyz' : y⁻¹ z = z := by rw [Perm.inv_eq_iff_eq, hyz]
  simp only [Perm.mul_apply, hyz, hxz, hyz', hxz']

/-- A group with an invariant set `W` and a base `W ∪ D` has at most
`|W|! (n - |W|)(n - |W| - 1) ⋯ (n - |W| - |D| + 1)` elements. -/
theorem card_le_of_isBase {D : Finset α} (hW : IsInvariant G W) (hD : Disjoint W D)
    (hB : IsBase G (W ∪ D)) :
    Nat.card G ≤ W.card ! * (Fintype.card α - W.card).descFactorial D.card := by
  classical
  have hmem : ∀ g ∈ G, ∀ x, g x ∈ W ↔ x ∈ W := fun g hg x => apply_mem_iff hW hg x
  let Φ : G → Perm {x // x ∈ W} × ({x // x ∈ D} ↪ {x // x ∈ Wᶜ}) := fun g =>
    (Perm.subtypePerm g.1 (hmem g.1 g.2),
     ⟨fun x => ⟨g.1 x.1, by
        rw [Finset.mem_compl, hmem g.1 g.2]
        exact fun h => Finset.disjoint_left.mp hD h x.2⟩,
      fun x y hxy => by
        have h1 := congrArg Subtype.val hxy
        exact Subtype.ext (g.1.injective h1)⟩)
  have hΦ : Function.Injective Φ := by
    intro g g' hgg'
    have h1 : ∀ x ∈ W, g.1 x = g'.1 x := fun x hx => by
      have h := congrArg (fun p => ((p.1 ⟨x, hx⟩ : {x // x ∈ W}) : α)) hgg'
      simpa [Φ] using h
    have h2 : ∀ x ∈ D, g.1 x = g'.1 x := fun x hx => by
      have h := congrArg (fun p => ((p.2 ⟨x, hx⟩ : {x // x ∈ Wᶜ}) : α)) hgg'
      exact h
    have h3 : g'.1⁻¹ * g.1 = 1 := hB _ (G.mul_mem (G.inv_mem g'.2) g.2) fun x hx => by
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx
    rw [inv_mul_eq_one] at h3
    exact Subtype.ext h3.symm
  calc Nat.card G ≤ Nat.card (Perm {x // x ∈ W} × ({x // x ∈ D} ↪ {x // x ∈ Wᶜ})) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = W.card ! * (Fintype.card α - W.card).descFactorial D.card := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
          Fintype.card_coe, Finset.card_compl]

/-- **Bochert's bound for groups without three-cycles**, order form: if `W` is invariant under
`G` and no three-cycle of `G` fixes `W` pointwise, then
`|G| ⌈(n - |W|) / 2⌉! ≤ |W|! (n - |W|)!`. -/
theorem card_mul_factorial_le (hW : IsInvariant G W)
    (hno : ∀ t ∈ G, t.IsThreeCycle → ¬ FixesPointwise t W) :
    Nat.card G * ((Fintype.card α - W.card + 1) / 2)! ≤
      W.card ! * (Fintype.card α - W.card)! := by
  classical
  set d := Fintype.card α - W.card with hd
  have hcompl : Wᶜ.card = d := by rw [Finset.card_compl]
  -- a minimal set `D₀` outside `W` such that `W ∪ D₀` is a base
  have hne : (Wᶜ.powerset.filter fun D => IsBase G (W ∪ D)).Nonempty := by
    refine ⟨Wᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, ?_⟩⟩
    intro g _ hg
    exact Perm.ext fun x => hg x (by simp)
  obtain ⟨D₀, hD₀mem, hD₀min⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hD₀sub, hD₀base⟩ := Finset.mem_filter.mp hD₀mem
  rw [Finset.mem_powerset] at hD₀sub
  have hdisj₀ : Disjoint W D₀ := Finset.disjoint_left.mpr fun x hx hx' =>
    Finset.mem_compl.mp (hD₀sub hx') hx
  have hmin : ∀ δ ∈ D₀, ¬ IsBase G (W ∪ D₀.erase δ) := fun δ hδ hcon => by
    have h1 := hD₀min (D₀.erase δ) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hD₀sub), hcon⟩)
    rw [Finset.card_erase_of_mem hδ] at h1
    have h2 : 0 < D₀.card := Finset.card_pos.mpr ⟨δ, hδ⟩
    omega
  have hbase₂ := isBase_compl_of_minimal hno hdisj₀ hD₀base hmin
  -- the two bases `W ∪ D₀` and `W ∪ (Wᶜ \ D₀)`
  have hdisj₁ : Disjoint W (Wᶜ \ D₀) := Finset.disjoint_left.mpr fun x hx hx' =>
    Finset.mem_compl.mp (Finset.mem_sdiff.mp hx').1 hx
  have hbase₁ : IsBase G (W ∪ (Wᶜ \ D₀)) := by
    have h1 : W ∪ (Wᶜ \ D₀) = D₀ᶜ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      constructor
      · rintro (h | h)
        · exact fun h' => Finset.mem_compl.mp (hD₀sub h') h
        · exact h.2
      · intro h
        by_cases hx : x ∈ W
        · exact Or.inl hx
        · exact Or.inr ⟨hx, h⟩
    rw [h1]
    exact hbase₂
  have hsum : D₀.card + (Wᶜ \ D₀).card = d := by
    rw [← hcompl, Finset.card_sdiff_of_subset hD₀sub]
    have := Finset.card_le_card hD₀sub
    omega
  -- a base with at most half of the points outside `W`
  obtain ⟨D, hDdisj, hDbase, hDcard⟩ :
      ∃ D : Finset α, Disjoint W D ∧ IsBase G (W ∪ D) ∧ 2 * D.card ≤ d := by
    by_cases h : 2 * D₀.card ≤ d
    · exact ⟨D₀, hdisj₀, hD₀base, h⟩
    · exact ⟨Wᶜ \ D₀, hdisj₁, hbase₁, by omega⟩
  have hle := card_le_of_isBase hW hDdisj hDbase
  have hD_le : D.card ≤ d := by omega
  have hfac := Nat.factorial_mul_descFactorial hD_le
  have hmono : ((d + 1) / 2)! ≤ (d - D.card)! := Nat.factorial_le (by omega)
  calc Nat.card G * ((d + 1) / 2)!
      ≤ (W.card ! * d.descFactorial D.card) * (d - D.card)! := Nat.mul_le_mul hle hmono
    _ = W.card ! * ((d - D.card)! * d.descFactorial D.card) := by ring
    _ = W.card ! * d ! := by rw [hfac]

/-- **Bochert's bound for groups without three-cycles**, index form: if `W` is invariant under
`G` and no three-cycle of `G` fixes `W` pointwise, then the index of `G` in the symmetric group
is at least `C(n, |W|) ⌈(n - |W|) / 2⌉!`. -/
theorem choose_mul_factorial_le_index (hW : IsInvariant G W)
    (hno : ∀ t ∈ G, t.IsThreeCycle → ¬ FixesPointwise t W) :
    (Fintype.card α).choose W.card * ((Fintype.card α - W.card + 1) / 2)! ≤ G.index := by
  have h1 := card_mul_factorial_le hW hno
  have h2 : Nat.card G * G.index = (Fintype.card α)! := by
    rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, Fintype.card_perm]
  have h3 := Nat.choose_mul_factorial_mul_factorial (Finset.card_le_univ W)
  have hpos : 0 < Nat.card G := Nat.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc Nat.card G * ((Fintype.card α).choose W.card * ((Fintype.card α - W.card + 1) / 2)!)
      = (Fintype.card α).choose W.card *
          (Nat.card G * ((Fintype.card α - W.card + 1) / 2)!) := by ring
    _ ≤ (Fintype.card α).choose W.card * (W.card ! * (Fintype.card α - W.card)!) :=
        Nat.mul_le_mul_left _ h1
    _ = (Fintype.card α)! := by rw [← h3]; ring
    _ = Nat.card G * G.index := h2.symm

/-- **Bochert's bound.** A permutation group of degree `n` without three-cycles has index at
least `⌈n/2⌉!` in the symmetric group. -/
theorem factorial_le_index_of_no_threeCycle (hno : ∀ t ∈ G, ¬ t.IsThreeCycle) :
    ((Fintype.card α + 1) / 2)! ≤ G.index := by
  have h := choose_mul_factorial_le_index (G := G) (W := ∅)
    (fun _ _ _ hx => absurd hx (Finset.notMem_empty _)) (fun t ht h3 _ => hno t ht h3)
  simpa using h

/-- **Bochert's theorem.** A primitive permutation group of degree `n` that does not contain
the alternating group has index at least `⌈n/2⌉!` in the symmetric group. By Jordan's theorem
such a group contains no three-cycle. -/
theorem factorial_le_index_of_isPreprimitive (hG : MulAction.IsPreprimitive G α)
    (hA : ¬ alternatingGroup α ≤ G) : ((Fintype.card α + 1) / 2)! ≤ G.index :=
  factorial_le_index_of_no_threeCycle fun _ ht h3 =>
    hA (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG h3 ht)

end Lemmata.SmallIndex.Proof

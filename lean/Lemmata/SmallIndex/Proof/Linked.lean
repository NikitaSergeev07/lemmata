module

public import Lemmata.SmallIndex.Defs

@[expose] public section

/-!
# Three-cycles in a permutation group

Two points are linked in `G` if a three-cycle of `G` moves both. Conjugating three-cycles of `G`
by each other shows that this is an equivalence relation and that `G` contains every three-cycle
on three points of one class. Hence `G` contains every even permutation that fixes pointwise the
complement of a set of pairwise linked points.
-/

namespace Lemmata.SmallIndex

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- The cycle `a → b → c → a`. -/
def cyc (a b c : α) : Perm α := swap a b * swap b c

namespace Proof

theorem cyc_apply_first {a b c : α} (hab : a ≠ b) (hac : a ≠ c) : cyc a b c a = b := by
  rw [cyc, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left]

theorem cyc_apply_second {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) : cyc a b c b = c := by
  rw [cyc, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm]

theorem cyc_apply_third (a b c : α) : cyc a b c c = a := by
  rw [cyc, Perm.mul_apply, swap_apply_right, swap_apply_right]

theorem cyc_apply_of_ne {a b c x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    cyc a b c x = x := by
  rw [cyc, Perm.mul_apply, swap_apply_of_ne_of_ne hb hc, swap_apply_of_ne_of_ne ha hb]

/-- Rotating the three points does not change the cycle. -/
theorem cyc_rotate {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc a b c = cyc b c a := by
  ext x
  by_cases hxa : x = a
  · rw [hxa, cyc_apply_first hab hac, cyc_apply_third]
  by_cases hxb : x = b
  · rw [hxb, cyc_apply_second hac hbc, cyc_apply_first hbc hab.symm]
  by_cases hxc : x = c
  · rw [hxc, cyc_apply_third, cyc_apply_second hab.symm hac.symm]
  rw [cyc_apply_of_ne hxa hxb hxc, cyc_apply_of_ne hxb hxc hxa]

/-- The inverse of the cycle `a → b → c → a` is the cycle `c → b → a → c`. -/
theorem cyc_inv (a b c : α) : (cyc a b c)⁻¹ = cyc c b a := by
  rw [cyc, cyc, mul_inv_rev, swap_inv, swap_inv, swap_comm b c, swap_comm a b]

/-- Conjugation moves the three points of a cycle. -/
theorem conj_cyc (g : Perm α) (a b c : α) :
    g * cyc a b c * g⁻¹ = cyc (g a) (g b) (g c) := by
  rw [cyc, cyc, swap_apply_apply, swap_apply_apply]
  group

variable {G : Subgroup (Perm α)}

theorem cyc_mem_rotate {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : cyc a b c ∈ G) : cyc b c a ∈ G := by
  rwa [← cyc_rotate hab hac hbc]

theorem cyc_mem_inv {a b c : α} (h : cyc a b c ∈ G) : cyc c b a ∈ G := by
  rw [← cyc_inv]
  exact G.inv_mem h

theorem cyc_mem_rotate' {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : cyc a b c ∈ G) : cyc c a b ∈ G :=
  cyc_mem_rotate hbc hab.symm hac.symm (cyc_mem_rotate hab hac hbc h)

theorem cyc_mem_conj {g : Perm α} (hg : g ∈ G) {a b c : α} (h : cyc a b c ∈ G) :
    cyc (g a) (g b) (g c) ∈ G := by
  rw [← conj_cyc]
  exact G.mul_mem (G.mul_mem hg h) (G.inv_mem hg)

/-- **Exchange.** From the cycles on `x, y, p` and on `y, z, q` one obtains the cycle on
`x, y, z`. -/
theorem cyc_mem_exchange {x y z p q : α} (hxy : x ≠ y) (hxp : x ≠ p) (hyp : y ≠ p)
    (hyz : y ≠ z) (hyq : y ≠ q) (hxz : x ≠ z) (hzp : z ≠ p) (hxq : x ≠ q)
    (h₁ : cyc x y p ∈ G) (h₂ : cyc y z q ∈ G) : cyc x y z ∈ G := by
  have hc := cyc_mem_conj h₂ h₁
  rw [cyc_apply_of_ne hxy hxz hxq, cyc_apply_first hyz hyq] at hc
  by_cases hpq : p = q
  · rw [hpq, cyc_apply_third] at hc
    -- the cycle `x → z → y → x`
    exact cyc_mem_rotate' hyz hxy.symm hxz.symm (cyc_mem_inv hc)
  · rw [cyc_apply_of_ne hyp.symm hzp.symm hpq] at hc
    -- the cycle `x → z → p → x`, conjugated by the cycle `y → p → x → y`
    have hw := cyc_mem_rotate hxy hxp hyp h₁
    have hc' := cyc_mem_conj hw hc
    rw [cyc_apply_third, cyc_apply_of_ne hyz.symm hzp hxz.symm,
      cyc_apply_second hxy.symm hxp.symm] at hc'
    exact cyc_mem_rotate' hyz hxy.symm hxz.symm hc'

variable [Fintype α]

theorem isThreeCycle_cyc {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cyc a b c).IsThreeCycle := by
  rw [cyc, swap_comm a b]
  exact isThreeCycle_swap_mul_swap_same hab.symm hbc hac

/-- Two distinct points are linked exactly if some cycle `a → b → c → a` lies in the group. -/
theorem linked_iff_cyc {a b : α} (hab : a ≠ b) :
    Linked G a b ↔ ∃ c, c ≠ a ∧ c ≠ b ∧ cyc a b c ∈ G := by
  constructor
  · rintro (h | ⟨t, htG, ht3, hta, htb⟩)
    · exact absurd h hab
    · have ha : a ∈ t.support := Perm.mem_support.mpr hta
      have hb : b ∈ t.support := Perm.mem_support.mpr htb
      have hsupp := ht3.support_eq_iff_mem_support.mpr ha
      have hnd := ht3.nodup_iff_mem_support.mpr ha
      have heq := ht3.eq_swap_mul_swap_iff_mem_support.mpr ha
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true] at hnd
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnd
      rw [hsupp] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      have hcyc : cyc a (t a) (t (t a)) ∈ G := by
        rw [cyc, ← heq]
        exact htG
      rcases hb with hb | hb | hb
      · exact absurd hb.symm hab
      · refine ⟨t (t a), Ne.symm h2, ?_, ?_⟩
        · rw [hb]
          exact Ne.symm h3
        · rw [hb]
          exact hcyc
      · refine ⟨t a, Ne.symm h1, ?_, ?_⟩
        · rw [hb]
          exact h3
        · -- the cycle `a → t a → b → a` is the inverse of `a → b → t a → a`
          rw [← hb] at hcyc h3
          exact cyc_mem_rotate' (Ne.symm h3) hab.symm (Ne.symm h1) (cyc_mem_inv hcyc)
  · rintro ⟨c, hca, hcb, hc⟩
    refine Or.inr ⟨cyc a b c, hc, isThreeCycle_cyc hab hca.symm hcb.symm, ?_, ?_⟩
    · rw [cyc_apply_first hab hca.symm]
      exact hab.symm
    · rw [cyc_apply_second hca.symm hcb.symm]
      exact hcb

theorem linked_refl (a : α) : Linked G a a := Or.inl rfl

theorem linked_symm {a b : α} (h : Linked G a b) : Linked G b a := by
  rcases h with h | ⟨t, htG, ht3, hta, htb⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨t, htG, ht3, htb, hta⟩

/-- Three distinct points, the first linked to the second and the second to the third, carry a
cycle of the group. -/
theorem cyc_mem_of_linked {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h₁ : Linked G x y) (h₂ : Linked G y z) : cyc x y z ∈ G := by
  obtain ⟨p, hpx, hpy, hp⟩ := (linked_iff_cyc hxy).mp h₁
  obtain ⟨q, hqy, -, hq⟩ := (linked_iff_cyc hyz).mp h₂
  by_cases hzp : z = p
  · rw [hzp]
    exact hp
  by_cases hxq : x = q
  · rw [← hxq] at hq
    exact cyc_mem_rotate' hyz hxy.symm hxz.symm hq
  exact cyc_mem_exchange hxy hpx.symm hpy.symm hyz hqy.symm hxz hzp hxq hp hq

theorem linked_trans {a b c : α} (h₁ : Linked G a b) (h₂ : Linked G b c) : Linked G a c := by
  by_cases hab : a = b
  · rw [hab]
    exact h₂
  by_cases hbc : b = c
  · rw [← hbc]
    exact h₁
  by_cases hac : a = c
  · exact Or.inl hac
  have h := cyc_mem_of_linked hab hbc hac h₁ h₂
  refine Or.inr ⟨cyc a b c, h, isThreeCycle_cyc hab hac hbc, ?_, ?_⟩
  · rw [cyc_apply_first hab hac]
    exact Ne.symm hab
  · rw [cyc_apply_third]
    exact hac

/-- The elements of the group preserve the relation. -/
theorem linked_apply {g : Perm α} (hg : g ∈ G) {a b : α} (h : Linked G a b) :
    Linked G (g a) (g b) := by
  rcases h with h | ⟨t, htG, ht3, hta, htb⟩
  · exact Or.inl (by rw [h])
  · refine Or.inr ⟨g * t * g⁻¹, G.mul_mem (G.mul_mem hg htG) (G.inv_mem hg), ?_, ?_, ?_⟩
    · rw [IsThreeCycle, Perm.cycleType_conj]
      exact ht3
    · have h1 : (g * t * g⁻¹) (g a) = g (t a) := by simp
      rw [h1]
      exact fun h' => hta (g.injective h')
    · have h1 : (g * t * g⁻¹) (g b) = g (t b) := by simp
      rw [h1]
      exact fun h' => htb (g.injective h')

theorem linked_apply_iff {g : Perm α} (hg : g ∈ G) {a b : α} :
    Linked G (g a) (g b) ↔ Linked G a b := by
  refine ⟨fun h => ?_, linked_apply hg⟩
  have h1 := linked_apply (G.inv_mem hg) h
  simpa using h1

/-- A three-cycle whose moved points are pairwise linked in `G` lies in `G`. -/
theorem mem_of_isThreeCycle_of_linked {t : Perm α} (ht : t.IsThreeCycle)
    (h : ∀ a b, t a ≠ a → t b ≠ b → Linked G a b) : t ∈ G := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ t.support := by
    have h3 := ht.card_support
    exact Finset.card_pos.mp (by omega)
  have hnd := ht.nodup_iff_mem_support.mpr ha
  have heq := ht.eq_swap_mul_swap_iff_mem_support.mpr ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnd
  have hta : t a ≠ a := Perm.mem_support.mp ha
  have htta : t (t a) ≠ t a := fun h' => hta (t.injective h')
  have httta : t (t (t a)) ≠ t (t a) := fun h' => htta (t.injective h')
  rw [heq]
  exact cyc_mem_of_linked h1 h3 h2 (h a (t a) hta htta) (h (t a) (t (t a)) htta httta)

/-- If `G` contains every three-cycle that fixes `W` pointwise, then it contains every even
permutation that fixes `W` pointwise. -/
theorem mem_of_even_of_threeCycles {W : Finset α}
    (h3 : ∀ t : Perm α, t.IsThreeCycle → FixesPointwise t W → t ∈ G)
    {g : Perm α} (hg : g ∈ alternatingGroup α) (hfix : FixesPointwise g W) : g ∈ G := by
  have h₁ : ∀ x, g x ∉ W ↔ x ∉ W := fun x => by
    constructor
    · intro hx hxW
      exact hx (by rw [hfix x hxW]; exact hxW)
    · intro hx hgx
      have h1 : g (g x) = g x := hfix _ hgx
      exact hx (by rw [← g.injective h1]; exact hgx)
  have h₂ : ∀ x, g x ≠ x → x ∉ W := fun x hx hxW => hx (hfix x hxW)
  set g' : Perm {x // x ∉ W} := g.subtypePerm h₁ with hg'
  have hof : Perm.ofSubtype g' = g := Perm.ofSubtype_subtypePerm h₁ h₂
  have hsign : Perm.sign g' = 1 := by
    rw [hg', Perm.sign_subtypePerm g h₁ h₂]
    exact Perm.mem_alternatingGroup.mp hg
  have hmem : g' ∈ Subgroup.closure {σ : Perm {x // x ∉ W} | σ.IsThreeCycle} := by
    rw [Perm.closure_three_cycles_eq_alternating]
    exact Perm.mem_alternatingGroup.mpr hsign
  have key : ∀ σ ∈ Subgroup.closure {σ : Perm {x // x ∉ W} | σ.IsThreeCycle},
      Perm.ofSubtype σ ∈ G := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem σ hσ =>
        refine h3 _ ?_ ?_
        · rw [← card_support_eq_three_iff, Perm.support_ofSubtype, Finset.card_map]
          exact hσ.card_support
        · intro x hx
          exact Perm.ofSubtype_apply_of_not_mem σ (by simpa using hx)
    | one => rw [map_one]; exact G.one_mem
    | mul σ τ _ _ hσ hτ => rw [map_mul]; exact G.mul_mem hσ hτ
    | inv σ _ hσ => rw [map_inv]; exact G.inv_mem hσ
  rw [← hof]
  exact key g' hmem

end Proof

end Lemmata.SmallIndex

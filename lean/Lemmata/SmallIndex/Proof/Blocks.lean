module

public import Lemmata.SmallIndex.Proof.Base

@[expose] public section

/-!
# Groups that preserve a partition

Let `W` be invariant under `G`, and let `G` preserve a partition of the complement of `W` into
`r` blocks with `s` elements each. An element of `G` is determined by the permutation of the
blocks that it induces and by a permutation that maps every block and `W` into itself, so `G`
has at most `|W|! (s!)^r r!` elements. For `r ≥ 2` this is at most twice the order of the
stabilizer of a set with half of the points outside `W`.
-/

namespace Lemmata.SmallIndex.Proof

open Equiv Equiv.Perm Nat

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {W : Finset α}

/-- A group that preserves a partition of the complement of an invariant set `W` into `r`
blocks of size `s` has at most `|W|! (s!)^r r!` elements. The partition is given by a labelling
`b` of the points. -/
theorem card_le_of_blocks {β : Type*} [DecidableEq β] (b : α → β) (r s : ℕ)
    (hW : IsInvariant G W)
    (hpres : ∀ g ∈ G, ∀ x y, x ∉ W → y ∉ W → b x = b y → b (g x) = b (g y))
    (hs : ∀ x, x ∉ W → (Finset.univ.filter fun y => y ∉ W ∧ b y = b x).card = s)
    (hr : (Wᶜ.image b).card = r) :
    Nat.card G ≤ W.card ! * s ! ^ r * r ! := by
  classical
  let f : α → Option β := fun x => if x ∈ W then none else some (b x)
  have hfW : ∀ x, x ∈ W → f x = none := fun x hx => ite_eq_left hx
  have hfW' : ∀ x, x ∉ W → f x = some (b x) := fun x hx => ite_eq_right hx
  -- the permutations that map every block and `W` into itself
  have hstab : Fintype.card {h : Perm α // f ∘ h = f} ≤ W.card ! * s ! ^ r := by
    rw [DomMulAct.stabilizer_card']
    have hsub : Finset.univ.image f ⊆ insert none ((Wᶜ.image b).image some) := by
      intro i hi
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
      by_cases hx : x ∈ W
      · rw [hfW x hx]
        exact Finset.mem_insert_self _ _
      · rw [hfW' x hx]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hx)))
    have hnone : Fintype.card {a // f a = none} = W.card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x ∈ W
      · simp [hfW x hx, hx]
      · simp [hfW' x hx, hx]
    have hsome : ∀ β₀ ∈ Wᶜ.image b, Fintype.card {a // f a = some β₀} = s := by
      intro β₀ hβ₀
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ₀
      rw [Finset.mem_compl] at hx
      rw [← hs x hx, Fintype.card_subtype]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : y ∈ W
      · simp [hfW y hy, hy]
      · simp [hfW' y hy, hy]
    calc ∏ i ∈ Finset.univ.image f, (Fintype.card {a // f a = i})!
        ≤ ∏ i ∈ insert none ((Wᶜ.image b).image some), (Fintype.card {a // f a = i})! :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun i _ _ => Nat.factorial_pos _
      _ = (Fintype.card {a // f a = none})! *
            ∏ i ∈ (Wᶜ.image b).image some, (Fintype.card {a // f a = i})! := by
          rw [Finset.prod_insert]
          simp
      _ = W.card ! * ∏ β₀ ∈ Wᶜ.image b, (Fintype.card {a // f a = some β₀})! := by
          rw [hnone, Finset.prod_image]
          intro x _ y _ hxy
          exact Option.some_injective _ hxy
      _ = W.card ! * ∏ _β₀ ∈ Wᶜ.image b, s ! := by
          congr 1
          exact Finset.prod_congr rfl fun β₀ hβ₀ => by rw [hsome β₀ hβ₀]
      _ = W.card ! * s ! ^ r := by rw [Finset.prod_const, hr]
  -- the permutation of the blocks induced by an element of the group
  have hrep : ∀ β₀ : {β₀ // β₀ ∈ Wᶜ.image b}, ∃ x, x ∉ W ∧ b x = β₀.1 := fun β₀ => by
    obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp β₀.2
    exact ⟨x, Finset.mem_compl.mp hx, hxb⟩
  choose rep hrepW hrepb using hrep
  have hcompl := isInvariant_compl hW
  let Ψ : G → ({β₀ // β₀ ∈ Wᶜ.image b} ↪ {β₀ // β₀ ∈ Wᶜ.image b}) := fun g =>
    ⟨fun β₀ => ⟨b (g.1 (rep β₀)), Finset.mem_image_of_mem _
        (hcompl g.1 g.2 _ (Finset.mem_compl.mpr (hrepW β₀)))⟩,
      fun β₀ β₁ h => by
        have h1 : b (g.1 (rep β₀)) = b (g.1 (rep β₁)) := congrArg Subtype.val h
        have h2 := hpres g.1⁻¹ (G.inv_mem g.2) _ _
          (Finset.mem_compl.mp (hcompl g.1 g.2 _ (Finset.mem_compl.mpr (hrepW β₀))))
          (Finset.mem_compl.mp (hcompl g.1 g.2 _ (Finset.mem_compl.mpr (hrepW β₁)))) h1
        have h3 : ∀ z : α, g.1⁻¹ (g.1 z) = z := fun z => by simp
        rw [h3, h3, hrepb, hrepb] at h2
        exact Subtype.ext h2⟩
  have hΨ : ∀ g g₀ : G, Ψ g = Ψ g₀ → f ∘ g.1 = f ∘ g₀.1 := by
    intro g g₀ h
    funext x
    simp only [Function.comp_apply]
    by_cases hx : x ∈ W
    · rw [hfW _ (hW g.1 g.2 x hx), hfW _ (hW g₀.1 g₀.2 x hx)]
    · have hgx : g.1 x ∉ W := Finset.mem_compl.mp (hcompl g.1 g.2 x (Finset.mem_compl.mpr hx))
      have hg₀x : g₀.1 x ∉ W :=
        Finset.mem_compl.mp (hcompl g₀.1 g₀.2 x (Finset.mem_compl.mpr hx))
      rw [hfW' _ hgx, hfW' _ hg₀x]
      set β₀ : {β₀ // β₀ ∈ Wᶜ.image b} :=
        ⟨b x, Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hx)⟩ with hβ₀
      have h1 : b (g.1 (rep β₀)) = b (g.1 x) :=
        hpres g.1 g.2 _ _ (hrepW β₀) hx (hrepb β₀)
      have h2 : b (g₀.1 (rep β₀)) = b (g₀.1 x) :=
        hpres g₀.1 g₀.2 _ _ (hrepW β₀) hx (hrepb β₀)
      have h3 : b (g.1 (rep β₀)) = b (g₀.1 (rep β₀)) :=
        congrArg (fun τ => ((τ β₀ : {β₀ // β₀ ∈ Wᶜ.image b}) : β)) h
      rw [← h1, ← h2, h3]
  have : Fintype G := Fintype.ofFinite G
  have hfib : ∀ τ ∈ (Finset.univ : Finset ({β₀ // β₀ ∈ Wᶜ.image b} ↪ {β₀ // β₀ ∈ Wᶜ.image b})),
      (Finset.univ.filter fun g : G => Ψ g = τ).card ≤
        Fintype.card {h : Perm α // f ∘ h = f} := by
    intro τ _
    by_cases hne : (Finset.univ.filter fun g : G => Ψ g = τ).Nonempty
    · obtain ⟨g₀, hg₀⟩ := hne
      rw [Finset.mem_filter] at hg₀
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun g => if h : Ψ g = τ then
        ⟨g.1 * g₀.1⁻¹, by
          have h1 := hΨ g g₀ (h.trans hg₀.2.symm)
          funext x
          have h2 := congrFun h1 (g₀.1⁻¹ x)
          simpa using h2⟩ else ⟨1, rfl⟩) (fun g _ => Finset.mem_univ _) ?_
      intro g hg g' hg' hgg'
      rw [Finset.mem_coe, Finset.mem_filter] at hg hg'
      simp only [dite_eq_left hg.2, dite_eq_left hg'.2, Subtype.mk.injEq] at hgg'
      exact Subtype.ext (mul_right_cancel hgg')
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hcount := Finset.card_le_mul_card_image_of_maps_to (s := (Finset.univ : Finset G))
    (f := Ψ) (fun g _ => Finset.mem_univ _) _ hfib
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, hr,
    Nat.descFactorial_self] at hcount
  rw [Nat.card_eq_fintype_card]
  exact hcount.trans (Nat.mul_le_mul_right _ hstab)

/-- For `s + 1 ≤ m` one has `(s + 1)! ≤ m ^ s`. -/
theorem factorial_succ_le_pow {s m : ℕ} (h : s + 1 ≤ m) : (s + 1)! ≤ m ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.factorial_succ, pow_succ, mul_comm]
      exact Nat.mul_le_mul (ih (by omega)) h

/-- The order of the group of all permutations that preserve a partition into `r ≥ 2` blocks of
size `s ≥ 2` is at most `2 ⌊rs/2⌋! ⌈rs/2⌉!`. -/
theorem factorial_pow_mul_factorial_le {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    s ! ^ r * r ! ≤ 2 * ((r * s / 2)! * (r * s - r * s / 2)!) := by
  induction r, hr using Nat.le_induction with
  | base =>
      have h1 : 2 * s / 2 = s := Nat.mul_div_cancel_left s (by norm_num)
      have h2 : 2 * s - s = s := by omega
      rw [h1, h2, pow_two, Nat.factorial_two]
      exact le_of_eq (by ring)
  | succ r hr ih =>
      set m := r * s with hm
      have hm' : (r + 1) * s = m + s := by rw [hm]; ring
      rw [hm']
      have hms : 2 * s ≤ m := by rw [hm]; exact Nat.mul_le_mul_right s hr
      have hmr : 2 * r ≤ m := by rw [hm, mul_comm r s]; exact Nat.mul_le_mul_right r hs
      set a := m / 2 with ha
      set a' := (m + s) / 2 with ha'
      have h1 : a ≤ a' := by omega
      have h2 : m - a ≤ m + s - a' := by omega
      have h3 : (a' - a) + ((m + s - a') - (m - a)) = s := by omega
      have h4 : a ≤ m - a := by omega
      have h5 : s ≤ a + 1 := by omega
      have h6 : r + 1 ≤ a + 1 := by omega
      have hA : a ! * (a + 1) ^ (a' - a) ≤ a' ! := by
        have := Nat.factorial_mul_pow_le_factorial (m := a) (n := a' - a)
        rwa [Nat.add_sub_cancel' h1] at this
      have hB : (m - a)! * (a + 1) ^ ((m + s - a') - (m - a)) ≤ (m + s - a')! := by
        have h := Nat.factorial_mul_pow_le_factorial (m := m - a) (n := (m + s - a') - (m - a))
        rw [Nat.add_sub_cancel' h2] at h
        refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) h
        omega
      have hpow : s ! * (r + 1) ≤ (a + 1) ^ s := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        rw [pow_succ]
        exact Nat.mul_le_mul (factorial_succ_le_pow h5) h6
      have hAB : a ! * (m - a)! * (a + 1) ^ s ≤ a' ! * (m + s - a')! := by
        calc a ! * (m - a)! * (a + 1) ^ s
            = (a ! * (a + 1) ^ (a' - a)) *
                ((m - a)! * (a + 1) ^ ((m + s - a') - (m - a))) := by
              conv_lhs => rw [← h3, pow_add]
              ring
          _ ≤ a' ! * (m + s - a')! := Nat.mul_le_mul hA hB
      calc s ! ^ (r + 1) * (r + 1)!
          = (s ! ^ r * r !) * (s ! * (r + 1)) := by
            rw [pow_succ, Nat.factorial_succ]
            ring
        _ ≤ (2 * (a ! * (m - a)!)) * (a + 1) ^ s := Nat.mul_le_mul ih hpow
        _ = 2 * (a ! * (m - a)! * (a + 1) ^ s) := by ring
        _ ≤ 2 * (a' ! * (m + s - a')!) := Nat.mul_le_mul_left _ hAB

end Lemmata.SmallIndex.Proof

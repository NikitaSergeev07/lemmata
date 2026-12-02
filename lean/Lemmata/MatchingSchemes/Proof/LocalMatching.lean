module

public import Lemmata.MatchingSchemes.Proof.Matching
public import Lemmata.MatchingSchemes.Proof.Local
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# The local case for matchings

The vertices of the local case are pairs of a position and a side: `q` positions of a block and
three positions of the root, each on the side `C` (`false`) or `D` (`true`). The matching `F`
joins the two vertices of every position. A frame is a permutation of the positions; it decides
which three positions form the root.

A factorization of a positive multiple of the slack matrix on these vertices provides the arrays
of the abstract local case, and the identities these have to satisfy come from counting crossing
edges.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations

/-- The positions of the local case: `q` positions of the block and three positions of the
root. -/
abbrev LPos (q : ℕ) := Fin q ⊕ Fin 3

/-- The perfect matchings of a block with `q` positions. -/
abbrev BMatch (q : ℕ) := {x : Fin q × Bool → Fin q × Bool // IsPerfectMatching x}

section Sides

variable {Q : Type*}

/-- The bijection of the vertices that permutes the positions and keeps the sides. -/
def sideE (σ : Equiv.Perm Q) : Q × Bool ≃ Q × Bool := Equiv.prodCongr σ (Equiv.refl Bool)

/-- The matching that looks like `μ` in the frame `σ`. -/
def pull (σ : Equiv.Perm Q) (μ : Q × Bool → Q × Bool) : Q × Bool → Q × Bool :=
  fun v => (σ.symm (μ (σ v.1, v.2)).1, (μ (σ v.1, v.2)).2)

theorem pull_eq_conj (σ : Equiv.Perm Q) (μ : Q × Bool → Q × Bool) :
    pull σ μ = conjMap (sideE σ).symm μ := rfl

/-- A perfect matching in a frame is a perfect matching. -/
theorem isPerfectMatching_pull {μ : Q × Bool → Q × Bool} (h : IsPerfectMatching μ)
    (σ : Equiv.Perm Q) : IsPerfectMatching (pull σ μ) := by
  rw [pull_eq_conj]
  exact h.conjMap _

theorem pull_mul (τ σ : Equiv.Perm Q) (μ : Q × Bool → Q × Bool) :
    pull (τ * σ) μ = pull σ (pull τ μ) := by
  funext v
  simp [pull, Equiv.Perm.mul_def]

variable [DecidableEq Q]

/-- The vertex set that looks like `U` in the frame `σ`. -/
def pullSet (σ : Equiv.Perm Q) (U : Finset (Q × Bool)) : Finset (Q × Bool) :=
  U.map (sideE σ).symm.toEmbedding

omit [DecidableEq Q] in
theorem mem_pullSet {σ : Equiv.Perm Q} {U : Finset (Q × Bool)} {v : Q × Bool} :
    v ∈ pullSet σ U ↔ (σ v.1, v.2) ∈ U := by
  unfold pullSet
  rw [Finset.mem_map_equiv]
  rfl

omit [DecidableEq Q] in
theorem card_pullSet (σ : Equiv.Perm Q) (U : Finset (Q × Bool)) : (pullSet σ U).card = U.card :=
  Finset.card_map _

theorem crossing_pull (σ : Equiv.Perm Q) (μ : Q × Bool → Q × Bool) (U : Finset (Q × Bool)) :
    crossing (pull σ μ) (pullSet σ U) = crossing μ U := by
  rw [pull_eq_conj]
  exact crossing_conjMap _ _ _

omit [DecidableEq Q] in
theorem pullSet_mul (τ σ : Equiv.Perm Q) (U : Finset (Q × Bool)) :
    pullSet (τ * σ) U = pullSet σ (pullSet τ U) := by
  ext v
  simp [mem_pullSet]

omit [DecidableEq Q] in
/-- Sets on the side `C` in a frame. -/
theorem pullSet_product (σ : Equiv.Perm Q) (u : Finset Q) :
    pullSet σ (u ×ˢ ({false} : Finset Bool)) =
      (u.map σ.symm.toEmbedding) ×ˢ ({false} : Finset Bool) := by
  ext v
  rw [mem_pullSet, Finset.mem_product, Finset.mem_product, Finset.mem_map_equiv]
  simp

omit [DecidableEq Q] in
/-- The matching `F`, which joins the two vertices of every position. -/
def vertM : Q × Bool → Q × Bool := fun v => (v.1, !v.2)

omit [DecidableEq Q] in
theorem isPerfectMatching_vertM : IsPerfectMatching (vertM (Q := Q)) :=
  ⟨fun v => by simp [vertM], fun v hv => by
    have := (Prod.ext_iff.mp hv).2
    simp [vertM] at this⟩

omit [DecidableEq Q] in
theorem pull_vertM (σ : Equiv.Perm Q) : pull σ (vertM (Q := Q)) = vertM := by
  funext v
  simp [pull, vertM]

/-- All edges of `F` at the positions of `u` cross the set `u` on the side `C`. -/
theorem crossing_vertM (u : Finset Q) :
    crossing (vertM (Q := Q)) (u ×ˢ ({false} : Finset Bool)) = u.card := by
  rw [crossing_product_false, Finset.filter_true_of_mem]
  intro p _
  simp [vertM]

/-- The matching that arises from `F` by exchanging the edges at the positions `a` and `b`: it
joins `a` and `b` on both sides. -/
def swapM (a b : Q) : Q × Bool → Q × Bool :=
  fun v => if v.1 = a then (b, v.2) else if v.1 = b then (a, v.2) else (v.1, !v.2)

theorem isPerfectMatching_swapM {a b : Q} (hab : a ≠ b) : IsPerfectMatching (swapM a b) := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨p, c⟩ := v
    by_cases h1 : p = a
    · simp [swapM, h1, Ne.symm hab]
    · by_cases h2 : p = b
      · simp [swapM, h2, Ne.symm hab]
      · simp [swapM, h1, h2]
  · obtain ⟨p, c⟩ := v
    by_cases h1 : p = a
    · subst h1
      simp only [swapM, ↓reduceIte, Prod.mk.injEq] at hv
      exact hab hv.1.symm
    · by_cases h2 : p = b
      · subst h2
        simp only [swapM, h1, ↓reduceIte, Prod.mk.injEq] at hv
        exact h1 hv.1.symm
      · simp [swapM, h1, h2] at hv

theorem swapM_comm (a b : Q) : swapM a b = swapM b a := by
  funext ⟨p, c⟩
  by_cases h1 : p = a <;> by_cases h2 : p = b <;> simp_all [swapM]

theorem pull_swapM (σ : Equiv.Perm Q) (a b : Q) :
    pull σ (swapM a b) = swapM (σ.symm a) (σ.symm b) := by
  funext ⟨p, c⟩
  by_cases h1 : σ p = a
  · subst h1
    simp [pull, swapM]
  · have h3 : ¬p = σ.symm a := fun h => h1 (by rw [h]; simp)
    by_cases h2 : σ p = b
    · subst h2
      simp [pull, swapM, h1, h3]
    · have h4 : ¬p = σ.symm b := fun h => h2 (by rw [h]; simp)
      simp [pull, swapM, h1, h2, h3, h4]

/-- Three positions `a`, `b` and one more are crossed once by `swapM a b`. -/
theorem crossing_swapM {a b : Q} {s : Finset Q} (hs : s.card = 3) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : crossing (swapM a b) (s ×ˢ ({false} : Finset Bool)) = 1 := by
  rw [crossing_product_false]
  have e : (s.filter fun p => ¬((swapM a b (p, false)).1 ∈ s ∧ (swapM a b (p, false)).2 = false)) =
      (s.erase a).erase b := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases h1 : p = a
    · simp [swapM, h1, hb]
    · by_cases h2 : p = b
      · simp [swapM, h2, Ne.symm hab, ha]
      · simp [swapM, h1, h2]
  rw [e, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩),
    Finset.card_erase_of_mem ha, hs]

end Sides

/-- A matching keeps the sides if it has no edge between the two sides. -/
def SidePres {Q : Type*} (x : Q × Bool → Q × Bool) : Prop := ∀ v, (x v).2 = v.2

instance {Q : Type*} [Fintype Q] : DecidablePred (SidePres (Q := Q)) := fun x => by
  unfold SidePres
  infer_instance

/-- The perfect matchings of a block that keep the sides. -/
def sideMatchings (q : ℕ) : Finset (BMatch q) := univ.filter fun x => SidePres x.1

theorem sideMatchings_nonempty {q : ℕ} (hq : Even q) : (sideMatchings q).Nonempty := by
  obtain ⟨ν, hν⟩ := exists_isPerfectMatching (V := Fin q) (by simpa using hq)
  refine ⟨⟨fun v => (ν v.1, v.2), fun v => by simp [hν.1], fun v hv => hν.2 v.1 ?_⟩, ?_⟩
  · exact (Prod.ext_iff.mp hv).1
  · exact mem_filter.mpr ⟨mem_univ _, fun v => rfl⟩

section Root

variable {q : ℕ}

/-- The matching of the local case that consists of the three edges of the root and a matching
`x` of the block. -/
def hroot (x : Fin q × Bool → Fin q × Bool) : LPos q × Bool → LPos q × Bool
  | (Sum.inl a, c) => (Sum.inl (x (a, c)).1, (x (a, c)).2)
  | (Sum.inr r, c) => (Sum.inr r, !c)

theorem isPerfectMatching_hroot {x : Fin q × Bool → Fin q × Bool} (hx : IsPerfectMatching x) :
    IsPerfectMatching (hroot x) := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨p, c⟩ := v
    rcases p with a | r
    · simp [hroot, hx.1]
    · simp [hroot]
  · obtain ⟨p, c⟩ := v
    rcases p with a | r
    · simp only [hroot, Prod.mk.injEq, Sum.inl.injEq] at hv
      exact hx.2 (a, c) (Prod.ext hv.1 hv.2)
    · simp [hroot] at hv

theorem hroot_vertM : hroot (vertM (Q := Fin q)) = vertM := by
  funext ⟨p, c⟩
  rcases p with a | r <;> simp [hroot, vertM]

theorem hroot_swapM (a b : Fin q) :
    hroot (swapM a b) = swapM (Sum.inl a : LPos q) (Sum.inl b) := by
  funext ⟨p, c⟩
  rcases p with a' | r
  · by_cases h1 : a' = a
    · subst h1
      simp [hroot, swapM]
    · by_cases h2 : a' = b
      · subst h2
        simp [hroot, swapM, h1]
      · simp [hroot, swapM, h1, h2]
  · simp [hroot, swapM]

/-- The positions of the root. -/
def rootS (q : ℕ) : Finset (LPos q) := (univ : Finset (Fin 3)).map Function.Embedding.inr

theorem card_rootS : (rootS q).card = 3 := by
  simp [rootS]

theorem mem_rootS {p : LPos q} : p ∈ rootS q ↔ p.isRight = true := by
  rcases p with a | r <;> simp [rootS]

/-- The root is crossed by the three edges of the root. -/
theorem crossing_hroot_root (x : Fin q × Bool → Fin q × Bool) :
    crossing (hroot x) (rootS q ×ˢ ({false} : Finset Bool)) = 3 := by
  rw [crossing_product_false, Finset.filter_true_of_mem, card_rootS]
  intro p hp
  rcases p with a | r
  · simp [rootS] at hp
  · simp [hroot]

/-- The side `C` is crossed by the three edges of the root only, if the matching of the block
keeps the sides. -/
theorem crossing_hroot_univ {x : Fin q × Bool → Fin q × Bool} (hx : SidePres x) :
    crossing (hroot x) ((univ : Finset (LPos q)) ×ˢ ({false} : Finset Bool)) = 3 := by
  rw [crossing_product_false]
  have e : (univ.filter fun p : LPos q =>
      ¬((hroot x (p, false)).1 ∈ univ ∧ (hroot x (p, false)).2 = false)) = rootS q := by
    ext p
    rcases p with a | r
    · have := hx (a, false)
      simp [hroot, rootS, this]
    · simp [hroot, rootS]
  rw [e, card_rootS]

/-- The side `C` is crossed by all edges of `F`. -/
theorem crossing_vertM_univ :
    crossing (vertM (Q := LPos q)) ((univ : Finset (LPos q)) ×ˢ ({false} : Finset Bool)) =
      q + 3 := by
  rw [crossing_vertM]
  simp

/-- **Frames.** For every three positions there is a frame in which they form the root. -/
theorem exists_frame (s : Finset (LPos q)) (hs : s.card = 3) :
    ∃ τ : Equiv.Perm (LPos q), ∀ p, p ∈ s ↔ (τ p).isRight = true := by
  classical
  have e₁ : {x // x ∈ s} ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hs])
  have e₂ : {x // ¬x ∈ s} ≃ Fin q :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl]; simp [hs])
  refine ⟨(Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumComm _ _)),
    fun p => ?_⟩
  by_cases hp : p ∈ s
  · simp [hp, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ s)) hp]
  · simp [hp, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ s)) hp]

end Root

section LocalTheorem

variable {q : ℕ} {K : Type*} [Fintype K]

/-- The numbers `α` of the local case: the first factor at the matching that consists, in the
frame of `s`, of the root and the matching `x` of the block. -/
def localα (At : (LPos q × Bool → LPos q × Bool) → K → ℝ)
    (τ : Finset (LPos q) → Equiv.Perm (LPos q)) : K → Finset (LPos q) → BMatch q → ℝ :=
  fun k s x => At (pull (τ s) (hroot x.1)) k

/-- The numbers `β` of the local case: the second factor at the root of the frame of `s`. -/
def localβ (Bt : K → Finset (LPos q) → ℝ) (τ : Finset (LPos q) → Equiv.Perm (LPos q)) :
    K → Finset (LPos q) → ℝ :=
  fun k s => Bt k ((rootS q).map (τ s).symm.toEmbedding)

/-- **The local case.** Let `At` and `Bt` be nonnegative with
`∑ k, At μ k * Bt k u = κ (|δ(u) ∩ μ| - 1 + ε)` for the perfect matchings `μ` on `2 (q + 3)`
vertices and the sets `u` of odd size on the side `C`. Then the mutual information of the pair
and the seed, summed over the frames with the weights of the two values of the coin, is at least
a positive multiple of the number of frames. -/
theorem local_matching_bound (hq : Even q) (hq3 : 3 ≤ q)
    (At : (LPos q × Bool → LPos q × Bool) → K → ℝ) (Bt : K → Finset (LPos q) → ℝ)
    (hA : ∀ μ k, 0 ≤ At μ k) (hB : ∀ k u, 0 ≤ Bt k u) {κ ε δ θ : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hAB : ∀ μ u, IsPerfectMatching μ → Odd u.card →
      ∑ k, At μ k * Bt k u = κ * ((crossing μ (u ×ˢ ({false} : Finset Bool)) : ℝ) - 1 + ε))
    (τ : Finset (LPos q) → Equiv.Perm (LPos q))
    (hτ : ∀ s, s.card = 3 → ∀ p, p ∈ s ↔ (τ s p).isRight = true)
    (hkey : (1 + δ) ^ 2 * (((q : ℝ) + 1) * ((q : ℝ) + 2 + ε) + 3 * ε * (q + 3).choose 3) ≤
      (1 - δ) ^ 2 * ((2 + ε - θ) * (q + 3).choose 3)) :
    δ ^ 2 * (sideMatchings q).card * θ / (18 * Fintype.card (BMatch q) * (2 + ε)) *
        (q + 3).choose 3 ≤
      ∑ s ∈ powersetCard 3 (univ : Finset (LPos q)),
        (Fintype.card (BMatch q) * weightInfo (weightZero (localα At τ) (localβ Bt τ) s) +
          2 * (sideMatchings q).card * weightInfo
            (weightOne (sideMatchings q) (localα At τ) (localβ Bt τ) (fun k => Bt k univ) s)) := by
  have hcard : Fintype.card (LPos q) = q + 3 := by simp
  have hcardR : (Fintype.card (LPos q) : ℝ) = (q : ℝ) + 3 := by
    rw [hcard]
    push_cast
    ring
  have hodd : Odd (univ : Finset (LPos q)).card := by
    rw [Finset.card_univ, hcard]
    exact hq.add_odd (by decide)
  have hmap : ∀ s, s.card = 3 → (rootS q).map (τ s).symm.toEmbedding = s := by
    intro s hs
    ext p
    rw [Finset.mem_map_equiv, Equiv.symm_symm, mem_rootS, hτ s hs]
  have h := local_bound (sideMatchings q) (⟨vertM, isPerfectMatching_vertM⟩ : BMatch q)
    (localα At τ) (localβ Bt τ) (fun k => Bt k univ) (fun k => At vertM k)
    (fun k a b => At (swapM a b) k) κ ε δ θ (fun k s t => hA _ _) (fun k s => hB _ _)
    (fun k => hB _ _) (fun k => hA _ _) (fun k a b => hA _ _)
    (fun k a b => by rw [swapM_comm]) hκ hε hδ0 hδ1 (sideMatchings_nonempty hq)
    (by rw [hcard]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hcard] at h
  · -- the matching `F` contains every root
    intro k s _
    change At (pull (τ s) (hroot vertM)) k = At vertM k
    rw [hroot_vertM, pull_vertM]
  · -- the exchanged matching contains a root that avoids the two positions
    intro a b s' hs' hab ha hb
    have ha2 : (τ s' a).isRight = false := by
      have := (hτ s' hs' a).not.mp ha
      simpa using this
    have hb2 : (τ s' b).isRight = false := by
      have := (hτ s' hs' b).not.mp hb
      simpa using this
    obtain ⟨a', ha'⟩ : ∃ a', τ s' a = Sum.inl a' := by
      cases h : τ s' a with
      | inl a' => exact ⟨a', rfl⟩
      | inr r => simp [h] at ha2
    obtain ⟨b', hb'⟩ : ∃ b', τ s' b = Sum.inl b' := by
      cases h : τ s' b with
      | inl b' => exact ⟨b', rfl⟩
      | inr r => simp [h] at hb2
    have hne : a' ≠ b' := by
      rintro rfl
      exact hab ((τ s').injective (ha'.trans hb'.symm))
    refine ⟨⟨swapM a' b', isPerfectMatching_swapM hne⟩, fun k => ?_⟩
    change At (pull (τ s') (hroot (swapM a' b'))) k = At (swapM a b) k
    rw [hroot_swapM, pull_swapM, ← ha', ← hb', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · -- three crossing edges at the root
    intro s t _
    change ∑ k, At (pull (τ s) (hroot t.1)) k * Bt k ((rootS q).map (τ s).symm.toEmbedding) =
      κ * (2 + ε)
    rw [hAB _ _ (isPerfectMatching_pull (isPerfectMatching_hroot t.2) _)
      (by rw [Finset.card_map, card_rootS]; decide), ← pullSet_product, crossing_pull,
      crossing_hroot_root]
    push_cast
    ring
  · -- three crossing edges at the side `C`
    intro s t _ ht
    have hside : SidePres t.1 := (mem_filter.mp ht).2
    have e : (univ : Finset (LPos q)) ×ˢ ({false} : Finset Bool) =
        pullSet (τ s) (univ ×ˢ ({false} : Finset Bool)) := by
      rw [pullSet_product, Finset.map_univ_equiv]
    change ∑ k, At (pull (τ s) (hroot t.1)) k * Bt k univ = κ * (2 + ε)
    rw [hAB _ _ (isPerfectMatching_pull (isPerfectMatching_hroot t.2) _) hodd, e, crossing_pull,
      crossing_hroot_univ hside]
    push_cast
    ring
  · -- all edges of `F` cross the side `C`
    change ∑ k, At vertM k * Bt k univ = κ * ((Fintype.card (LPos q) : ℝ) - 1 + ε)
    rw [hAB _ _ isPerfectMatching_vertM hodd, crossing_vertM_univ, hcardR]
    push_cast
    ring
  · -- one crossing edge after the exchange
    intro a b s hs ha hb hab
    change ∑ k, At (swapM a b) k * Bt k ((rootS q).map (τ s).symm.toEmbedding) = κ * ε
    rw [hmap s hs, hAB _ _ (isPerfectMatching_swapM hab) (by rw [hs]; decide),
      crossing_swapM hs ha hb hab]
    push_cast
    ring
  · rw [hcardR, hcard]
    refine le_trans (le_of_eq ?_) hkey
    ring

end LocalTheorem

end Lemmata.MatchingSchemes

module

public import Lemmata.StrongReductions.Defs

@[expose] public section

/-!
# Odd cycles

In a cycle of odd length, the path that remains after removing a vertex `x` has a perfect
matching: a vertex at odd distance from `x` along the cycle is matched with its successor, and a
vertex at even distance with its predecessor.
-/

namespace Lemmata.StrongReductions

/-- The predecessor of `i` in the cycle on `0, …, L - 1`. -/
def predMod (L i : ℕ) : ℕ :=
  if i = 0 then L - 1 else i - 1

/-- The partner of `y` when `x` is removed from the cycle on `0, …, L - 1`. -/
def partnerMod (L x y : ℕ) : ℕ :=
  if y = x then x
  else if (if x < y then y - x else y + L - x) % 2 = 1 then succMod L y else predMod L y

variable {L : ℕ}

/-- The predecessor of `i` in the cycle on `Fin L`. -/
def cycPred (i : Fin L) : Fin L :=
  ⟨predMod L i.1, by
    have := i.2
    unfold predMod
    split_ifs <;> omega⟩

/-- The partner of `y` in the perfect matching of the path that remains when the vertex `x` is
removed from the cycle on `Fin L`; the vertex `x` is its own partner. -/
def pathPartner (x y : Fin L) : Fin L :=
  ⟨partnerMod L x.1 y.1, by
    have := x.2
    have := y.2
    unfold partnerMod succMod predMod
    split_ifs <;> omega⟩

namespace Proof

theorem pathPartner_self (x : Fin L) : pathPartner x x = x := by
  apply Fin.ext
  simp [pathPartner, partnerMod]

theorem cycSucc_ne (hL : 2 ≤ L) (i : Fin L) : cycSucc i ≠ i := by
  intro h
  have h1 : succMod L i.1 = i.1 := congrArg Fin.val h
  have := i.2
  unfold succMod at h1
  split_ifs at h1 <;> omega

theorem cycSucc_cycPred (i : Fin L) : cycSucc (cycPred i) = i := by
  have := i.2
  apply Fin.ext
  change succMod L (predMod L i.1) = i.1
  unfold succMod predMod
  split_ifs <;> omega

theorem cycPred_cycSucc (i : Fin L) : cycPred (cycSucc i) = i := by
  have := i.2
  apply Fin.ext
  change predMod L (succMod L i.1) = i.1
  by_cases h : i.1 + 1 = L
  · have e : succMod L i.1 = 0 := by simp [succMod, h]
    rw [e]
    simp only [predMod, ↓reduceIte]
    omega
  · have e : succMod L i.1 = i.1 + 1 := by simp [succMod, h]
    rw [e]
    simp [predMod]

theorem cycSucc_ne_cycPred (hL : 3 ≤ L) (i : Fin L) : cycSucc i ≠ cycPred i := by
  intro h
  have h1 : succMod L i.1 = predMod L i.1 := congrArg Fin.val h
  have := i.2
  unfold succMod predMod at h1
  split_ifs at h1 <;> omega

/-- The partner of a vertex other than `x` is not `x`. -/
theorem pathPartner_ne_left (hL : L % 2 = 1) {x y : Fin L} (hy : y ≠ x) :
    pathPartner x y ≠ x := by
  intro h
  have h1 : partnerMod L x.1 y.1 = x.1 := congrArg Fin.val h
  have hx := x.2
  have hy' := y.2
  have hne : y.1 ≠ x.1 := fun h => hy (Fin.ext h)
  unfold partnerMod succMod predMod at h1
  split_ifs at h1 <;> omega

/-- The partner of a vertex other than `x` is another vertex. -/
theorem pathPartner_ne_self (hL : L % 2 = 1) {x y : Fin L} (hy : y ≠ x) :
    pathPartner x y ≠ y := by
  intro h
  have h1 : partnerMod L x.1 y.1 = y.1 := congrArg Fin.val h
  have hx := x.2
  have hy' := y.2
  have hne : y.1 ≠ x.1 := fun h => hy (Fin.ext h)
  unfold partnerMod succMod predMod at h1
  split_ifs at h1 <;> omega

/-- The partner map on the numbers below an odd `L` is an involution. -/
theorem partnerMod_partnerMod {x y : ℕ} (hL : L % 2 = 1) (hx : x < L) (hy : y < L) :
    partnerMod L x (partnerMod L x y) = y := by
  by_cases hyx : y = x
  · simp [partnerMod, hyx]
  · have key : ∀ p : ℕ, p = partnerMod L x y → partnerMod L x p = y := by
      intro p hp
      unfold partnerMod succMod predMod at hp ⊢
      split_ifs at hp ⊢ <;> omega
    exact key _ rfl

/-- The partner map is an involution. -/
theorem pathPartner_pathPartner (hL : L % 2 = 1) (x y : Fin L) :
    pathPartner x (pathPartner x y) = y :=
  Fin.ext (partnerMod_partnerMod hL x.2 y.2)

/-- A vertex other than `x` and its partner are neighbours in the cycle. -/
theorem pathPartner_adj {x y : Fin L} (hy : y ≠ x) :
    cycSucc y = pathPartner x y ∨ cycSucc (pathPartner x y) = y := by
  have hne : y.1 ≠ x.1 := fun h => hy (Fin.ext h)
  by_cases hc : (if x.1 < y.1 then y.1 - x.1 else y.1 + L - x.1) % 2 = 1
  · left
    apply Fin.ext
    change succMod L y.1 = partnerMod L x.1 y.1
    simp only [partnerMod, hne, ↓reduceIte, hc]
  · right
    have e : pathPartner x y = cycPred y := by
      apply Fin.ext
      change partnerMod L x.1 y.1 = predMod L y.1
      simp only [partnerMod, hne, ↓reduceIte, hc]
    rw [e, cycSucc_cycPred]

end Proof

end Lemmata.StrongReductions

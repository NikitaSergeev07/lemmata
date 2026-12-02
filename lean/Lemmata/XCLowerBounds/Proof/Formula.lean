module

public import Lemmata.XCLowerBounds.Proof.Stable
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The formula for the correlation polytope

The formula has a variable `b i` for every `i` in `Fin n` and a variable `y p` for every pair
`p = (i, j)` with `i < j`, and for every pair the three clauses

`¬y p ∨ b i`, `¬y p ∨ b j`, `y p ∨ ¬b i ∨ ¬b j`,

which say that `y p` is the conjunction of `b i` and `b j`. The satisfying assignments are the
0/1 vectors `b` with their products, that is the vertices of the correlation polytope. The
variable `y p` has three positions, one for every clause of `p`. The variable `b i` has `2 n`
positions, two for every `j`: for `j ≠ i` they carry its positive and its negated occurrence in
the clauses of the pair of `i` and `j`.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

section Formula

variable {n : ℕ}

/-- The number of positions of a variable of the formula. -/
def fPos (n : ℕ) : Fin n ⊕ OrdPair n → ℕ
  | Sum.inl _ => n * 2
  | Sum.inr _ => 3

/-- The occurrences of the variable `b i`: at the positions of `j ≠ i`, the positive occurrence
in the first or second clause of the pair, and the negated occurrence in its third clause. -/
def fOccVar (n : ℕ) (i : Fin n) (q : Fin n × Fin 2) : Option ((OrdPair n × Fin 3) × Bool) :=
  if h : i < q.1 then
    some ((⟨(i, q.1), h⟩, if q.2 = 0 then 0 else 2), decide (q.2 = 0))
  else if h : q.1 < i then
    some ((⟨(q.1, i), h⟩, if q.2 = 0 then 1 else 2), decide (q.2 = 0))
  else none

/-- The occurrences of the variable `y p`: negated in the first two clauses of the pair,
positive in the third. -/
def fOccPair (n : ℕ) (p : OrdPair n) (r : Fin 3) : Option ((OrdPair n × Fin 3) × Bool) :=
  some ((p, r), decide (r = 2))

/-- The occurrences of the formula. -/
def fOcc (n : ℕ) : (k : Fin n ⊕ OrdPair n) → Fin (fPos n k) →
    Option ((OrdPair n × Fin 3) × Bool)
  | Sum.inl i, ℓ => fOccVar n i (finProdFinEquiv.symm ℓ)
  | Sum.inr p, ℓ => fOccPair n p ℓ

theorem fOccVar_eq_some {i : Fin n} {q : Fin n × Fin 2} {p : OrdPair n} {r : Fin 3} {s : Bool}
    (h : fOccVar n i q = some ((p, r), s)) :
    (i = p.1.1 ∧ ((r = 0 ∧ s = true) ∨ (r = 2 ∧ s = false))) ∨
      (i = p.1.2 ∧ ((r = 1 ∧ s = true) ∨ (r = 2 ∧ s = false))) := by
  by_cases h1 : i < q.1
  · simp only [fOccVar, h1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hp, hr⟩, hs⟩ := h
    refine Or.inl ⟨by rw [← hp], ?_⟩
    by_cases hq : q.2 = 0
    · simp only [hq, ↓reduceIte] at hr
      exact Or.inl ⟨hr.symm, by rw [← hs]; exact decide_eq_true hq⟩
    · simp only [hq, ↓reduceIte] at hr
      exact Or.inr ⟨hr.symm, by rw [← hs]; exact decide_eq_false hq⟩
  · by_cases h2 : q.1 < i
    · simp only [fOccVar, h1, h2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hp, hr⟩, hs⟩ := h
      refine Or.inr ⟨by rw [← hp], ?_⟩
      by_cases hq : q.2 = 0
      · simp only [hq, ↓reduceIte] at hr
        exact Or.inl ⟨hr.symm, by rw [← hs]; exact decide_eq_true hq⟩
      · simp only [hq, ↓reduceIte] at hr
        exact Or.inr ⟨hr.symm, by rw [← hs]; exact decide_eq_false hq⟩
    · simp only [fOccVar, h1, h2, ↓reduceDIte, reduceCtorEq] at h

theorem fOccPair_eq_some {p' : OrdPair n} {r' : Fin 3} {p : OrdPair n} {r : Fin 3} {s : Bool}
    (h : fOccPair n p' r' = some ((p, r), s)) : p' = p ∧ r' = r ∧ s = decide (r = 2) := by
  simp only [fOccPair, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨hp, hr⟩, hs⟩ := h
  exact ⟨hp, hr, by rw [← hs, hr]⟩

/-- **Satisfying assignments are products.** If every clause has an occurrence that the
assignment makes true, the value of `y p` is the conjunction of the values of `b i` and
`b j`. -/
theorem and_of_fSat {β : Fin n ⊕ OrdPair n → Bool}
    (h : ∀ c, ∃ (k : Fin n ⊕ OrdPair n) (ℓ : Fin (fPos n k)), fOcc n k ℓ = some (c, β k))
    (p : OrdPair n) :
    β (Sum.inr p) = (β (Sum.inl p.1.1) && β (Sum.inl p.1.2)) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  -- the first clause
  have hA : β (Sum.inr p) = false ∨ β (Sum.inl p.1.1) = true := by
    obtain ⟨k, ℓ, hk⟩ := h (p, 0)
    rcases k with i | p'
    · have hk' : fOccVar n i (finProdFinEquiv.symm ℓ) = some ((p, 0), β (Sum.inl i)) := hk
      rcases fOccVar_eq_some hk' with ⟨hi, ⟨_, hs⟩ | ⟨hr, _⟩⟩ | ⟨_, ⟨hr, _⟩ | ⟨hr, _⟩⟩
      · exact Or.inr (by rw [← hi]; exact hs)
      · exact absurd hr h02
      · exact absurd hr h01
      · exact absurd hr h02
    · have hk' : fOccPair n p' ℓ = some ((p, 0), β (Sum.inr p')) := hk
      obtain ⟨hp, _, hs⟩ := fOccPair_eq_some hk'
      refine Or.inl ?_
      rw [← hp, hs]
      rfl
  -- the second clause
  have hB : β (Sum.inr p) = false ∨ β (Sum.inl p.1.2) = true := by
    obtain ⟨k, ℓ, hk⟩ := h (p, 1)
    rcases k with i | p'
    · have hk' : fOccVar n i (finProdFinEquiv.symm ℓ) = some ((p, 1), β (Sum.inl i)) := hk
      rcases fOccVar_eq_some hk' with ⟨_, ⟨hr, _⟩ | ⟨hr, _⟩⟩ | ⟨hi, ⟨_, hs⟩ | ⟨hr, _⟩⟩
      · exact absurd hr h01.symm
      · exact absurd hr h12
      · exact Or.inr (by rw [← hi]; exact hs)
      · exact absurd hr h12
    · have hk' : fOccPair n p' ℓ = some ((p, 1), β (Sum.inr p')) := hk
      obtain ⟨hp, _, hs⟩ := fOccPair_eq_some hk'
      refine Or.inl ?_
      rw [← hp, hs]
      rfl
  -- the third clause
  have hC : β (Sum.inr p) = true ∨ β (Sum.inl p.1.1) = false ∨ β (Sum.inl p.1.2) = false := by
    obtain ⟨k, ℓ, hk⟩ := h (p, 2)
    rcases k with i | p'
    · have hk' : fOccVar n i (finProdFinEquiv.symm ℓ) = some ((p, 2), β (Sum.inl i)) := hk
      rcases fOccVar_eq_some hk' with ⟨hi, ⟨hr, _⟩ | ⟨_, hs⟩⟩ | ⟨hi, ⟨hr, _⟩ | ⟨_, hs⟩⟩
      · exact absurd hr h02.symm
      · exact Or.inr (Or.inl (by rw [← hi]; exact hs))
      · exact absurd hr h12.symm
      · exact Or.inr (Or.inr (by rw [← hi]; exact hs))
    · have hk' : fOccPair n p' ℓ = some ((p, 2), β (Sum.inr p')) := hk
      obtain ⟨hp, _, hs⟩ := fOccPair_eq_some hk'
      refine Or.inl ?_
      rw [← hp, hs]
      rfl
  clear h
  cases h1 : β (Sum.inr p) <;> cases h2 : β (Sum.inl p.1.1) <;> cases h3 : β (Sum.inl p.1.2) <;>
    simp_all

/-- **Products are satisfying assignments.** If the value of every `y p` is the conjunction of
the values of `b i` and `b j`, every clause has an occurrence that the assignment makes true. -/
theorem fSat_of_and {β : Fin n ⊕ OrdPair n → Bool}
    (h : ∀ p : OrdPair n, β (Sum.inr p) = (β (Sum.inl p.1.1) && β (Sum.inl p.1.2)))
    (c : OrdPair n × Fin 3) :
    ∃ (k : Fin n ⊕ OrdPair n) (ℓ : Fin (fPos n k)), fOcc n k ℓ = some (c, β k) := by
  obtain ⟨p, r⟩ := c
  have hp := h p
  have hlt : p.1.1 < p.1.2 := p.2
  have hnlt : ¬p.1.2 < p.1.1 := not_lt.mpr hlt.le
  -- the occurrences of `b i` and `b j` for the pair `p`
  have occ1 : ∀ r' : Fin 2, fOcc n (Sum.inl p.1.1) (finProdFinEquiv (p.1.2, r')) =
      some ((p, if r' = 0 then 0 else 2), decide (r' = 0)) := by
    intro r'
    change fOccVar n p.1.1 (finProdFinEquiv.symm (finProdFinEquiv (p.1.2, r'))) = _
    rw [Equiv.symm_apply_apply]
    simp [fOccVar, hlt]
  have occ2 : ∀ r' : Fin 2, fOcc n (Sum.inl p.1.2) (finProdFinEquiv (p.1.1, r')) =
      some ((p, if r' = 0 then 1 else 2), decide (r' = 0)) := by
    intro r'
    change fOccVar n p.1.2 (finProdFinEquiv.symm (finProdFinEquiv (p.1.1, r'))) = _
    rw [Equiv.symm_apply_apply]
    simp [fOccVar, hlt, hnlt]
  have occ3 : ∀ r' : Fin 3, fOcc n (Sum.inr p) r' = some ((p, r'), decide (r' = 2)) :=
    fun r' => rfl
  fin_cases r
  · -- `¬y p ∨ b i`
    cases hy : β (Sum.inr p)
    · exact ⟨Sum.inr p, (0 : Fin 3), by rw [occ3, hy]; rfl⟩
    · have hb : β (Sum.inl p.1.1) = true := by
        rw [hy] at hp
        cases hb : β (Sum.inl p.1.1) <;> simp_all
      exact ⟨Sum.inl p.1.1, finProdFinEquiv (p.1.2, 0), by rw [occ1, hb]; rfl⟩
  · -- `¬y p ∨ b j`
    cases hy : β (Sum.inr p)
    · exact ⟨Sum.inr p, (1 : Fin 3), by rw [occ3, hy]; rfl⟩
    · have hb : β (Sum.inl p.1.2) = true := by
        rw [hy] at hp
        cases hb : β (Sum.inl p.1.2) <;> simp_all
      exact ⟨Sum.inl p.1.2, finProdFinEquiv (p.1.1, 0), by rw [occ2, hb]; rfl⟩
  · -- `y p ∨ ¬b i ∨ ¬b j`
    cases hy : β (Sum.inr p)
    · rw [hy] at hp
      cases hb : β (Sum.inl p.1.1)
      · exact ⟨Sum.inl p.1.1, finProdFinEquiv (p.1.2, 1), by rw [occ1, hb]; rfl⟩
      · have hb2 : β (Sum.inl p.1.2) = false := by
          cases hb2 : β (Sum.inl p.1.2) <;> simp_all
        exact ⟨Sum.inl p.1.2, finProdFinEquiv (p.1.1, 1), by rw [occ2, hb2]; rfl⟩
    · exact ⟨Sum.inr p, (2 : Fin 3), by rw [occ3, hy]; rfl⟩

theorem fPos_pos (hn : 1 ≤ n) (k : Fin n ⊕ OrdPair n) : 1 ≤ fPos n k := by
  rcases k with i | p
  · change 1 ≤ n * 2
    omega
  · change 1 ≤ 3
    omega

end Formula

end Lemmata.XCLowerBounds

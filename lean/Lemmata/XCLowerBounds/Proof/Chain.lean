module

public import Lemmata.XCLowerBounds.Proof.Tour
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Traversing a chain

A chain is a path `e 0, e 1, ..., e (3 m)` with arcs in both directions between consecutive
nodes. Its ends are joined to an entry node `s` and an exit node `s'`. The nodes `e (3 t)` have no
other neighbors, and at the nodes `e (3 t + 1)` and `e (3 t + 2)` one further node `u`, a clause
node, may be attached, either by the arcs `e (3 t + 1) → u → e (3 t + 2)` or by the two arcs in
the opposite direction. A directed tour that enters the chain at `e 0` runs through it from
`e 0` to `e (3 m)`, and it leaves the chain only for clause nodes attached in the first way, to
which it returns immediately.
-/

namespace Lemmata.XCLowerBounds

open Equiv

/-- **Traversing a chain.** See the description at the top of the file. The function `cl`
gives the node attached at position `t` and whether it is attached in the forward direction. -/
theorem chain_forward {N : Type*} (Arc : N → N → Prop) (σ : Perm N)
    (hσ : ∀ v, Arc v (σ v)) (h2 : ∀ v, σ (σ v) ≠ v) (m : ℕ) (hm : 1 ≤ m) (e : ℕ → N) (s s' : N)
    (cl : ℕ → Option (N × Bool))
    (he : ∀ i j, i ≤ 3 * m → j ≤ 3 * m → e i = e j → i = j)
    (out_sep : ∀ t, t ≤ m → ∀ v, Arc (e (3 * t)) v →
      (1 ≤ t ∧ v = e (3 * t - 1)) ∨ (t < m ∧ v = e (3 * t + 1)) ∨ ((t = 0 ∨ t = m) ∧ v = s'))
    (in_sep : ∀ t, t ≤ m → ∀ v, Arc v (e (3 * t)) →
      (1 ≤ t ∧ v = e (3 * t - 1)) ∨ (t < m ∧ v = e (3 * t + 1)) ∨ ((t = 0 ∨ t = m) ∧ v = s))
    (out_fst : ∀ t, t < m → ∀ v, Arc (e (3 * t + 1)) v →
      v = e (3 * t) ∨ v = e (3 * t + 2) ∨ cl t = some (v, true))
    (in_snd : ∀ t, t < m → ∀ v, Arc v (e (3 * t + 2)) →
      v = e (3 * t + 1) ∨ v = e (3 * t + 3) ∨ cl t = some (v, true))
    (out_snd : ∀ t, t < m → ∀ v, Arc (e (3 * t + 2)) v →
      v = e (3 * t + 1) ∨ v = e (3 * t + 3) ∨ cl t = some (v, false))
    (hs : σ s = e 0) :
    ∀ t, t < m → σ (e (3 * t)) = e (3 * t + 1) ∧ σ (e (3 * t + 2)) = e (3 * t + 3) ∧
      (σ (e (3 * t + 1)) = e (3 * t + 2) ∨
        ∃ u, cl t = some (u, true) ∧ σ (e (3 * t + 1)) = u ∧ σ u = e (3 * t + 2)) := by
  -- arcs into a node, in terms of the previous node of the tour
  have hin : ∀ v, Arc (σ.symm v) v := fun v => by
    have h := hσ (σ.symm v)
    rwa [Equiv.apply_symm_apply] at h
  -- the tour does not leave the chain right after entering it
  have h01 : σ (e 0) = e 1 := by
    rcases out_sep 0 (Nat.zero_le m) (σ (e 0)) (hσ (e 0)) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · omega
    · exact h
    · exfalso
      have hz : σ (e (3 * m - 1)) = e (3 * m) := by
        rcases in_sep m le_rfl (σ.symm (e (3 * m))) (hin _) with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨_, h'⟩
        · rw [← h', Equiv.apply_symm_apply]
        · omega
        · have h3 : e (3 * m) = e 0 := by rw [← hs, ← h', Equiv.apply_symm_apply]
          have := he _ _ le_rfl (Nat.zero_le _) h3
          omega
      rcases out_sep m le_rfl (σ (e (3 * m))) (hσ _) with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨_, h'⟩
      · exact h2 (e (3 * m - 1)) (by rw [hz, h'])
      · omega
      · have h3 : e (3 * m) = e 0 := σ.injective (h'.trans h.symm)
        have := he _ _ le_rfl (Nat.zero_le _) h3
        omega
  -- one position: if the separator `e (3 t)` is entered from the left, the tour runs through
  -- the position and enters the next separator from the left
  have step : ∀ t, t < m → (t = 0 ∨ σ (e (3 * t - 1)) = e (3 * t)) →
      (σ (e (3 * t)) = e (3 * t + 1) ∧ σ (e (3 * t + 2)) = e (3 * t + 3) ∧
        (σ (e (3 * t + 1)) = e (3 * t + 2) ∨
          ∃ u, cl t = some (u, true) ∧ σ (e (3 * t + 1)) = u ∧ σ u = e (3 * t + 2))) := by
    intro t ht hS
    have e3 : 3 * (t + 1) = 3 * t + 3 := by ring
    have e3a : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
    have e3b : 3 * (t + 1) + 1 = 3 * t + 4 := by omega
    -- step 1
    have h1 : σ (e (3 * t)) = e (3 * t + 1) := by
      by_cases ht0 : t = 0
      · subst ht0
        simpa using h01
      · have hS' := hS.resolve_left ht0
        rcases out_sep t ht.le (σ (e (3 * t))) (hσ _) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd (by rw [hS', h]) (h2 (e (3 * t - 1)))
        · exact h
        · omega
    have hne02 : e (3 * t) ≠ e (3 * t + 2) := fun h => by
      have := he _ _ (by omega) (by omega) h
      omega
    have hne13 : e (3 * t + 1) ≠ e (3 * t + 3) := fun h => by
      have := he _ _ (by omega) (by omega) h
      omega
    have hne03 : e 0 ≠ e (3 * t + 3) := fun h => by
      have := he _ _ (by omega) (by omega) h
      omega
    -- the second node is left to the right, once it is known how it is entered
    have h23 : σ (e (3 * t + 2)) ≠ e (3 * t + 1) →
        (∀ v, cl t = some (v, false) → False) ∨ σ (e (3 * t + 1)) = e (3 * t + 2) →
        σ (e (3 * t + 2)) = e (3 * t + 3) := by
      intro hna hcl
      by_contra hne
      -- the next separator is not entered from the left
      have hz : t + 1 < m ∧ σ (e (3 * t + 4)) = e (3 * t + 3) := by
        rcases in_sep (t + 1) (by omega) (σ.symm (e (3 * (t + 1)))) (hin _) with
          ⟨_, h⟩ | ⟨h', h⟩ | ⟨_, h⟩
        · rw [e3a, e3] at h
          exact absurd (by rw [← h, Equiv.apply_symm_apply]) hne
        · rw [e3b, e3] at h
          exact ⟨h', by rw [← h, Equiv.apply_symm_apply]⟩
        · rw [e3] at h
          exact absurd (by rw [← hs, ← h, Equiv.apply_symm_apply]) hne03
      rcases out_sep (t + 1) (by omega) (σ (e (3 * (t + 1)))) (hσ _) with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · rw [e3a, e3] at h
        -- the separator returns to the second node
        rcases out_snd t ht (σ (e (3 * t + 2))) (hσ _) with h' | h' | h'
        · exact hna h'
        · exact hne h'
        · rcases hcl with hcl | hcl
          · exact hcl _ h'
          · -- then the second node has two predecessors
            exact hne13 (σ.injective (hcl.trans h.symm))
      · rw [e3b, e3] at h
        exact h2 (e (3 * t + 4)) (by rw [hz.2, h])
      · omega
    by_cases h12 : σ (e (3 * t + 1)) = e (3 * t + 2)
    · have hna : σ (e (3 * t + 2)) ≠ e (3 * t + 1) := fun h => h2 (e (3 * t + 1)) (by rw [h12, h])
      exact ⟨h1, h23 hna (Or.inr h12), Or.inl h12⟩
    · rcases out_fst t ht (σ (e (3 * t + 1))) (hσ _) with h | h | hcl
      · exact absurd (by rw [h1, h]) (h2 (e (3 * t)))
      · exact absurd h h12
      · have hna : σ (e (3 * t + 2)) ≠ e (3 * t + 1) := fun h =>
          hne02 (σ.injective (h1.trans h.symm))
        have hclf : ∀ v, cl t = some (v, false) → False := fun v hv => by
          rw [hcl] at hv
          exact Bool.noConfusion (Prod.ext_iff.mp (Option.some.inj hv)).2
        have h3 := h23 hna (Or.inl hclf)
        refine ⟨h1, h3, Or.inr ⟨_, hcl, rfl, ?_⟩⟩
        rcases in_snd t ht (σ.symm (e (3 * t + 2))) (hin _) with h | h | h
        · exact absurd (by rw [← h, Equiv.apply_symm_apply]) h12
        · exfalso
          have : σ (e (3 * t + 3)) = e (3 * t + 2) := by rw [← h, Equiv.apply_symm_apply]
          exact h2 (e (3 * t + 2)) (by rw [h3, this])
        · rw [hcl] at h
          have : σ (e (3 * t + 1)) = σ.symm (e (3 * t + 2)) :=
            (Prod.ext_iff.mp (Option.some.inj h)).1
          rw [this, Equiv.apply_symm_apply]
  -- induction over the positions
  have hall : ∀ t, t ≤ m → (t = 0 ∨ σ (e (3 * t - 1)) = e (3 * t)) := by
    intro t
    induction t with
    | zero => exact fun _ => Or.inl rfl
    | succ t ih =>
      intro ht
      have h := (step t (by omega) (ih (by omega))).2.1
      have e3 : 3 * (t + 1) = 3 * t + 3 := by ring
      have e3a : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
      rw [e3a, e3]
      exact Or.inr h
  exact fun t ht => step t ht (hall t ht.le)

end Lemmata.XCLowerBounds

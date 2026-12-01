module

public import Lemmata.XCLowerBounds.Proof.Chain
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# The directed graph of a formula

The standard reduction from satisfiability to directed Hamiltonian cycles. Every variable `k`
has a junction node and a chain of `3 m k + 1` nodes with arcs in both directions between
consecutive nodes; the junction of `k` has arcs to both ends of the chain, and both ends have
arcs to the junction of the next variable. A tour runs through the chain of `k` from left to
right or from right to left, and this is the truth value of `k`. Position `ℓ` of the chain
consists of the nodes `3 ℓ + 1` and `3 ℓ + 2`. A clause node can be attached to it, for a negated
occurrence by arcs that allow a detour through the clause node when the chain is traversed from
left to right, and for a positive occurrence when it is traversed from right to left. This file
defines the graph and shows that a tour defines a satisfying assignment.
-/

namespace Lemmata.XCLowerBounds

open Equiv

section Gadget

variable {X C : Type*}

/-- The nodes of the graph of a formula with variables `X` and clauses `C`, where the variable
`k` has `m k` positions: the junctions, the chain nodes and the clause nodes. -/
abbrev GNode (X C : Type*) (m : X → ℕ) := X ⊕ (Σ k : X, Fin (3 * m k + 1)) ⊕ C

variable {m : X → ℕ}

instance instDecidableEqGNode [DecidableEq X] [DecidableEq C] : DecidableEq (GNode X C m) :=
  letI : DecidableEq ((Σ k : X, Fin (3 * m k + 1)) ⊕ C) := instDecidableEqSum
  instDecidableEqSum

/-- The junction node of the variable `k`. -/
def jn (k : X) : GNode X C m := Sum.inl k

/-- The node `j` of the chain of the variable `k`. -/
def chn (k : X) (j : ℕ) (hj : j ≤ 3 * m k) : GNode X C m :=
  Sum.inr (Sum.inl ⟨k, ⟨j, Nat.lt_succ_of_le hj⟩⟩)

/-- The node of the clause `c`. -/
def cln (c : C) : GNode X C m := Sum.inr (Sum.inr c)

/-- The arcs of the graph of a formula. The occurrence `occ k ℓ = some (c, false)` attaches the
clause `c` to position `ℓ` of the variable `k` as a negated occurrence, and
`occ k ℓ = some (c, true)` as a positive one. -/
def GArc (nxt : Perm X) (m : X → ℕ) (occ : (k : X) → Fin (m k) → Option (C × Bool)) :
    GNode X C m → GNode X C m → Prop
  | Sum.inl k, Sum.inr (Sum.inl ⟨k', j⟩) => k' = k ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = 3 * m k')
  | Sum.inr (Sum.inl ⟨k, j⟩), Sum.inl k' => k' = nxt k ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = 3 * m k)
  | Sum.inr (Sum.inl ⟨k, j⟩), Sum.inr (Sum.inl ⟨k', j'⟩) =>
      k = k' ∧ ((j' : ℕ) = j + 1 ∨ (j : ℕ) = j' + 1)
  | Sum.inr (Sum.inl ⟨k, j⟩), Sum.inr (Sum.inr c) =>
      ∃ ℓ : Fin (m k), ((j : ℕ) = 3 * ℓ + 1 ∧ occ k ℓ = some (c, false)) ∨
        ((j : ℕ) = 3 * ℓ + 2 ∧ occ k ℓ = some (c, true))
  | Sum.inr (Sum.inr c), Sum.inr (Sum.inl ⟨k, j⟩) =>
      ∃ ℓ : Fin (m k), ((j : ℕ) = 3 * ℓ + 2 ∧ occ k ℓ = some (c, false)) ∨
        ((j : ℕ) = 3 * ℓ + 1 ∧ occ k ℓ = some (c, true))
  | _, _ => False

variable (nxt : Perm X) (occ : (k : X) → Fin (m k) → Option (C × Bool))

theorem chn_congr (k : X) {j j' : ℕ} (hj : j ≤ 3 * m k) (h : j = j') :
    (chn k j hj : GNode X C m) = chn k j' (h ▸ hj) := by
  subst h
  rfl

theorem chn_inj {k : X} {j j' : ℕ} {hj : j ≤ 3 * m k} {hj' : j' ≤ 3 * m k}
    (h : (chn k j hj : GNode X C m) = chn k j' hj') : j = j' := by
  simpa [chn] using h

theorem chn_ne_cln (k : X) (j : ℕ) (hj : j ≤ 3 * m k) (c : C) :
    (chn k j hj : GNode X C m) ≠ cln c := by
  simp [chn, cln]

/-- The arcs that leave a chain node. -/
theorem arc_from_chn {k : X} {j : ℕ} {hj : j ≤ 3 * m k} {v : GNode X C m}
    (h : GArc nxt m occ (chn k j hj) v) :
    (v = jn (nxt k) ∧ (j = 0 ∨ j = 3 * m k)) ∨
      (∃ j' hj', v = chn k j' hj' ∧ (j' = j + 1 ∨ j = j' + 1)) ∨
        ∃ (c : C) (ℓ : Fin (m k)), v = cln c ∧
          ((j = 3 * ℓ + 1 ∧ occ k ℓ = some (c, false)) ∨
            (j = 3 * ℓ + 2 ∧ occ k ℓ = some (c, true))) := by
  rcases v with k' | ⟨k', ⟨j', hj'⟩⟩ | c
  · obtain ⟨rfl, h⟩ := h
    exact Or.inl ⟨rfl, h⟩
  · obtain ⟨rfl, h⟩ := h
    exact Or.inr (Or.inl ⟨j', Nat.le_of_lt_succ hj', rfl, h⟩)
  · obtain ⟨ℓ, h⟩ := h
    exact Or.inr (Or.inr ⟨c, ℓ, rfl, h⟩)

/-- The arcs that enter a chain node. -/
theorem arc_to_chn {k : X} {j : ℕ} {hj : j ≤ 3 * m k} {v : GNode X C m}
    (h : GArc nxt m occ v (chn k j hj)) :
    (v = jn k ∧ (j = 0 ∨ j = 3 * m k)) ∨
      (∃ j' hj', v = chn k j' hj' ∧ (j = j' + 1 ∨ j' = j + 1)) ∨
        ∃ (c : C) (ℓ : Fin (m k)), v = cln c ∧
          ((j = 3 * ℓ + 2 ∧ occ k ℓ = some (c, false)) ∨
            (j = 3 * ℓ + 1 ∧ occ k ℓ = some (c, true))) := by
  rcases v with k' | ⟨k', ⟨j', hj'⟩⟩ | c
  · obtain ⟨rfl, h⟩ := h
    exact Or.inl ⟨rfl, h⟩
  · obtain ⟨rfl, h⟩ := h
    exact Or.inr (Or.inl ⟨j', Nat.le_of_lt_succ hj', rfl, h⟩)
  · obtain ⟨ℓ, h⟩ := h
    exact Or.inr (Or.inr ⟨c, ℓ, rfl, h⟩)

/-- The chain of the variable `k` as a function on all natural numbers. -/
def chE (m : X → ℕ) (k : X) (j : ℕ) : GNode X C m :=
  if h : j ≤ 3 * m k then chn k j h else jn k

theorem chE_of_le {k : X} {j : ℕ} (h : j ≤ 3 * m k) : (chE m k j : GNode X C m) = chn k j h := by
  simp [chE, h]

theorem chE_inj {k : X} {i j : ℕ} (hi : i ≤ 3 * m k) (hj : j ≤ 3 * m k)
    (h : (chE m k i : GNode X C m) = chE m k j) : i = j := by
  rw [chE_of_le hi, chE_of_le hj] at h
  exact chn_inj h

/-- The clause attached at position `t`, counted from the left, and whether its detour is
available from left to right. -/
def clLR (occ : (k : X) → Fin (m k) → Option (C × Bool)) (k : X) (t : ℕ) :
    Option (GNode X C m × Bool) :=
  if h : t < m k then (occ k ⟨t, h⟩).map fun p => (cln p.1, !p.2) else none

theorem clLR_eq {k : X} (ℓ : Fin (m k)) {c : C} {sg : Bool} (h : occ k ℓ = some (c, sg)) :
    clLR occ k ℓ = some (cln c, !sg) := by
  simp [clLR, h]

/-- The clause attached at position `t`, counted from the right, and whether its detour is
available from right to left. -/
def clRL (occ : (k : X) → Fin (m k) → Option (C × Bool)) (k : X) (t : ℕ) :
    Option (GNode X C m × Bool) :=
  if h : t < m k then (occ k ⟨m k - 1 - t, by omega⟩).map fun p => (cln p.1, p.2) else none

theorem clRL_eq {k : X} (ℓ : Fin (m k)) {c : C} {sg : Bool} (h : occ k ℓ = some (c, sg)) :
    clRL occ k (m k - 1 - ℓ) = some (cln c, sg) := by
  have h1 : m k - 1 - (ℓ : ℕ) < m k := by omega
  have h2 : (⟨m k - 1 - (m k - 1 - (ℓ : ℕ)), by omega⟩ : Fin (m k)) = ℓ := Fin.ext (by
    have := ℓ.isLt
    change m k - 1 - (m k - 1 - (ℓ : ℕ)) = ℓ
    omega)
  simp only [clRL, h1, ↓reduceDIte, h2, h, Option.map_some]

variable {nxt occ}

/-- **A chain entered at its left end** is traversed from left to right. -/
theorem chain_LR {σ : Perm (GNode X C m)} (hσ : ∀ v, GArc nxt m occ v (σ v))
    (h2 : ∀ v, σ (σ v) ≠ v) {k : X} (hm : 1 ≤ m k) (hs : σ (jn k) = chn k 0 (Nat.zero_le _)) :
    ∀ t, t < m k → σ (chE m k (3 * t)) = chE m k (3 * t + 1) ∧
      σ (chE m k (3 * t + 2)) = chE m k (3 * t + 3) ∧
      (σ (chE m k (3 * t + 1)) = chE m k (3 * t + 2) ∨
        ∃ u, clLR occ k t = some (u, true) ∧ σ (chE m k (3 * t + 1)) = u ∧
          σ u = chE m k (3 * t + 2)) := by
  refine chain_forward (GArc nxt m occ) σ hσ h2 (m k) hm (chE m k) (jn k) (jn (nxt k))
    (clLR occ k) (fun i j hi hj h => chE_inj hi hj h) ?_ ?_ ?_ ?_ ?_
    (by rw [hs, chE_of_le (Nat.zero_le _)])
  · intro t ht v h
    rw [chE_of_le (by omega)] at h
    rcases arc_from_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inl ⟨by omega, by rw [chE_of_le (by omega)]; exact chn_congr k hj' h1⟩)
    · exact Or.inl ⟨by omega, by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)⟩
    · omega
    · omega
  · intro t ht v h
    rw [chE_of_le (by omega)] at h
    rcases arc_to_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · exact Or.inl ⟨by omega, by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)⟩
    · exact Or.inr (Or.inl ⟨by omega, by rw [chE_of_le (by omega)]; exact chn_congr k hj' h1⟩)
    · omega
    · omega
  · intro t ht v h
    rw [chE_of_le (by omega)] at h
    rcases arc_from_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · omega
    · exact Or.inr (Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' h1))
    · exact Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega))
    · have ht' : t = ℓ := by omega
      rw [ht']
      exact Or.inr (Or.inr (clLR_eq occ ℓ h1.2))
    · omega
  · intro t ht v h
    rw [chE_of_le (by omega)] at h
    rcases arc_to_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · omega
    · exact Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega))
    · exact Or.inr (Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' h1))
    · have ht' : t = ℓ := by omega
      rw [ht']
      exact Or.inr (Or.inr (clLR_eq occ ℓ h1.2))
    · omega
  · intro t ht v h
    rw [chE_of_le (by omega)] at h
    rcases arc_from_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · omega
    · exact Or.inr (Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' h1))
    · exact Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega))
    · omega
    · have ht' : t = ℓ := by omega
      rw [ht']
      exact Or.inr (Or.inr (clLR_eq occ ℓ h1.2))

/-- **A chain entered at its right end** is traversed from right to left. -/
theorem chain_RL {σ : Perm (GNode X C m)} (hσ : ∀ v, GArc nxt m occ v (σ v))
    (h2 : ∀ v, σ (σ v) ≠ v) {k : X} (hm : 1 ≤ m k) (hs : σ (jn k) = chn k (3 * m k) le_rfl) :
    ∀ t, t < m k → σ (chE m k (3 * m k - 3 * t)) = chE m k (3 * m k - (3 * t + 1)) ∧
      σ (chE m k (3 * m k - (3 * t + 2))) = chE m k (3 * m k - (3 * t + 3)) ∧
      (σ (chE m k (3 * m k - (3 * t + 1))) = chE m k (3 * m k - (3 * t + 2)) ∨
        ∃ u, clRL occ k t = some (u, true) ∧ σ (chE m k (3 * m k - (3 * t + 1))) = u ∧
          σ u = chE m k (3 * m k - (3 * t + 2))) := by
  refine chain_forward (GArc nxt m occ) σ hσ h2 (m k) hm (fun j => chE m k (3 * m k - j)) (jn k)
    (jn (nxt k)) (clRL occ k) (fun i j hi hj h => ?_) ?_ ?_ ?_ ?_ ?_
    (by rw [hs, Nat.sub_zero, chE_of_le le_rfl])
  · have := chE_inj (Nat.sub_le _ _) (Nat.sub_le _ _) h
    omega
  · intro t ht v h
    change GArc nxt m occ (chE m k (3 * m k - 3 * t)) v at h
    change (1 ≤ t ∧ v = chE m k (3 * m k - (3 * t - 1))) ∨
      (t < m k ∧ v = chE m k (3 * m k - (3 * t + 1))) ∨ ((t = 0 ∨ t = m k) ∧ v = jn (nxt k))
    rw [chE_of_le (by omega)] at h
    rcases arc_from_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · exact Or.inl ⟨by omega, by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)⟩
    · exact Or.inr (Or.inl ⟨by omega, by
        rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)⟩)
    · omega
    · omega
  · intro t ht v h
    change GArc nxt m occ v (chE m k (3 * m k - 3 * t)) at h
    change (1 ≤ t ∧ v = chE m k (3 * m k - (3 * t - 1))) ∨
      (t < m k ∧ v = chE m k (3 * m k - (3 * t + 1))) ∨ ((t = 0 ∨ t = m k) ∧ v = jn k)
    rw [chE_of_le (by omega)] at h
    rcases arc_to_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inl ⟨by omega, by
        rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)⟩)
    · exact Or.inl ⟨by omega, by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)⟩
    · omega
    · omega
  · intro t ht v h
    change GArc nxt m occ (chE m k (3 * m k - (3 * t + 1))) v at h
    change v = chE m k (3 * m k - 3 * t) ∨ v = chE m k (3 * m k - (3 * t + 2)) ∨
      clRL occ k t = some (v, true)
    rw [chE_of_le (by omega)] at h
    rcases arc_from_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · omega
    · exact Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega))
    · exact Or.inr (Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)))
    · omega
    · have ht' : t = m k - 1 - ℓ := by omega
      rw [ht']
      exact Or.inr (Or.inr (clRL_eq occ ℓ h1.2))
  · intro t ht v h
    change GArc nxt m occ v (chE m k (3 * m k - (3 * t + 2))) at h
    change v = chE m k (3 * m k - (3 * t + 1)) ∨ v = chE m k (3 * m k - (3 * t + 3)) ∨
      clRL occ k t = some (v, true)
    rw [chE_of_le (by omega)] at h
    rcases arc_to_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · omega
    · exact Or.inr (Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)))
    · exact Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega))
    · omega
    · have ht' : t = m k - 1 - ℓ := by omega
      rw [ht']
      exact Or.inr (Or.inr (clRL_eq occ ℓ h1.2))
  · intro t ht v h
    change GArc nxt m occ (chE m k (3 * m k - (3 * t + 2))) v at h
    change v = chE m k (3 * m k - (3 * t + 1)) ∨ v = chE m k (3 * m k - (3 * t + 3)) ∨
      clRL occ k t = some (v, false)
    rw [chE_of_le (by omega)] at h
    rcases arc_from_chn nxt occ h with ⟨rfl, h0⟩ | ⟨j', hj', rfl, h1 | h1⟩ | ⟨c, ℓ, rfl, h1 | h1⟩
    · omega
    · exact Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega))
    · exact Or.inr (Or.inl (by rw [chE_of_le (by omega)]; exact chn_congr k hj' (by omega)))
    · have ht' : t = m k - 1 - ℓ := by omega
      rw [ht']
      exact Or.inr (Or.inr (clRL_eq occ ℓ h1.2))
    · omega

/-- A tour leaves the junction of a variable for one of the two ends of its chain. -/
theorem jn_next {σ : Perm (GNode X C m)} (hσ : ∀ v, GArc nxt m occ v (σ v)) (k : X) :
    σ (jn k) = chn k 0 (Nat.zero_le _) ∨ σ (jn k) = chn k (3 * m k) le_rfl := by
  have h := hσ (jn k)
  rcases hv : σ (jn k) with k' | ⟨k', ⟨j, hj⟩⟩ | c
  · rw [hv] at h
    exact h.elim
  · rw [hv] at h
    obtain ⟨rfl, h | h⟩ := h
    · exact Or.inl (chn_congr k' (Nat.le_of_lt_succ hj) h)
    · exact Or.inr (chn_congr k' (Nat.le_of_lt_succ hj) h)
  · rw [hv] at h
    exact h.elim

/-- **From a tour to a satisfying assignment.** Let `σ` be a permutation of the nodes along the
arcs of the graph that never returns after two steps, and let `β k` say whether `σ` leaves the
junction of `k` for the right end of the chain. Then every clause has an occurrence that `β`
makes true, and `σ` uses the arc from node `1` to node `0` of a chain exactly when `β` is true
for its variable. -/
theorem gadget_assignment {σ : Perm (GNode X C m)} (hσ : ∀ v, GArc nxt m occ v (σ v))
    (h2 : ∀ v, σ (σ v) ≠ v) (hm : ∀ k, 1 ≤ m k) (β : X → Bool)
    (hβ : ∀ k, β k = true ↔ σ (jn k) = chn k (3 * m k) le_rfl) :
    (∀ c, ∃ (k : X) (ℓ : Fin (m k)), occ k ℓ = some (c, β k)) ∧
      ∀ k, σ (chn k 1 (by have := hm k; omega)) = chn k 0 (Nat.zero_le _) ↔ β k = true := by
  have hne : ∀ k, (chn k 0 (Nat.zero_le _) : GNode X C m) ≠ chn k (3 * m k) le_rfl := fun k h => by
    have := chn_inj h
    have := hm k
    omega
  constructor
  · intro c
    have harc := hσ (σ.symm (cln c))
    rw [Equiv.apply_symm_apply] at harc
    rcases hu : σ.symm (cln c) with k | ⟨k, ⟨j, hj⟩⟩ | c'
    · rw [hu] at harc
      exact harc.elim
    · rw [hu] at harc
      have hσu : σ (chn k j (Nat.le_of_lt_succ hj)) = cln c := by
        change σ (Sum.inr (Sum.inl ⟨k, ⟨j, hj⟩⟩)) = cln c
        rw [← hu, Equiv.apply_symm_apply]
      obtain ⟨ℓ, ⟨h1, hocc⟩ | ⟨h1, hocc⟩⟩ := harc
      · -- a negated occurrence: the chain is traversed from left to right
        change j = 3 * ℓ + 1 at h1
        refine ⟨k, ℓ, ?_⟩
        have hβk : β k = false := by
          by_contra hb
          have hs := (hβ k).mp (by simpa using hb)
          have h := (chain_RL hσ h2 (hm k) hs (m k - 1 - ℓ) (by omega)).2.1
          have e1 : 3 * m k - (3 * (m k - 1 - ℓ) + 2) = j := by omega
          rw [e1, chE_of_le (Nat.le_of_lt_succ hj), hσu, chE_of_le (Nat.sub_le _ _)] at h
          exact chn_ne_cln _ _ _ _ h.symm
        rw [hβk]
        exact hocc
      · -- a positive occurrence: the chain is traversed from right to left
        change j = 3 * ℓ + 2 at h1
        refine ⟨k, ℓ, ?_⟩
        have hβk : β k = true := by
          rw [hβ k]
          rcases jn_next hσ k with hs | hs
          · exfalso
            have h := (chain_LR hσ h2 (hm k) hs ℓ ℓ.isLt).2.1
            have e1 : 3 * (ℓ : ℕ) + 2 = j := by omega
            rw [e1, chE_of_le (Nat.le_of_lt_succ hj), hσu, chE_of_le (by omega)] at h
            exact chn_ne_cln _ _ _ _ h.symm
          · exact hs
        rw [hβk]
        exact hocc
    · rw [hu] at harc
      exact harc.elim
  · intro k
    rw [hβ k]
    rcases jn_next hσ k with hs | hs
    · -- from left to right: the arc from `0` to `1` is used
      have h := (chain_LR hσ h2 (hm k) hs 0 (hm k)).1
      rw [chE_of_le (by omega), chE_of_le (by have := hm k; omega)] at h
      constructor
      · intro h'
        exfalso
        refine h2 (chn k 0 (Nat.zero_le _)) ?_
        rw [chn_congr k (Nat.zero_le _) (by omega : 0 = 3 * 0), h,
          chn_congr k _ (by omega : 3 * 0 + 1 = 1), h']
      · intro h'
        exact absurd (hs.symm.trans h') (hne k)
    · -- from right to left: the arc from `1` to `0` is used
      have h := (chain_RL hσ h2 (hm k) hs (m k - 1) (by have := hm k; omega)).2.1
      have e1 : 3 * m k - (3 * (m k - 1) + 2) = 1 := by have := hm k; omega
      have e2 : 3 * m k - (3 * (m k - 1) + 3) = 0 := by have := hm k; omega
      rw [e1, e2, chE_of_le (by have := hm k; omega), chE_of_le (Nat.zero_le _)] at h
      exact ⟨fun _ => hs, fun _ => h⟩

end Gadget

end Lemmata.XCLowerBounds

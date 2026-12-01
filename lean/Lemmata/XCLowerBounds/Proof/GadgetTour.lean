module

public import Lemmata.XCLowerBounds.Proof.Gadget

@[expose] public section

/-!
# From a satisfying assignment to a tour

For an assignment `β` that makes one occurrence of every clause true, the tour runs through the
chain of every variable `k` in the direction given by `β k`, and it visits every clause node by
a detour from the position of one chosen true occurrence. Chain nodes are addressed by their
index in the direction of traversal, so that both directions are treated at once.
-/

namespace Lemmata.XCLowerBounds

open Equiv

section GadgetTour

variable {X C : Type*} {m : X → ℕ}

/-- The index of a chain node from its index in the direction of traversal, and back. -/
def trav (m : X → ℕ) (β : X → Bool) (k : X) (p : ℕ) : ℕ :=
  if β k then 3 * m k - p else p

theorem trav_le (β : X → Bool) {k : X} {p : ℕ} (hp : p ≤ 3 * m k) : trav m β k p ≤ 3 * m k := by
  unfold trav
  split_ifs <;> omega

theorem trav_trav (β : X → Bool) {k : X} {p : ℕ} (hp : p ≤ 3 * m k) :
    trav m β k (trav m β k p) = p := by
  unfold trav
  split_ifs <;> omega

/-- The `p`-th node of the chain of `k` in the direction of traversal. -/
def eN (β : X → Bool) (k : X) (p : ℕ) : GNode X C m := chE m k (trav m β k p)

theorem eN_eq (β : X → Bool) {k : X} {p : ℕ} (hp : p ≤ 3 * m k) :
    (eN β k p : GNode X C m) = chn k (trav m β k p) (trav_le β hp) :=
  chE_of_le _

/-- A chain node as a node in the direction of traversal. -/
theorem chn_eq_eN (β : X → Bool) {k : X} {j : ℕ} (hj : j ≤ 3 * m k) :
    (chn k j hj : GNode X C m) = eN β k (trav m β k j) := by
  rw [eN_eq β (trav_le β hj)]
  exact chn_congr k hj (trav_trav β hj).symm

/-- The index of a position from its index in the direction of traversal, and back. -/
def travPos (m : X → ℕ) (β : X → Bool) (k : X) (t : ℕ) : ℕ :=
  if β k then m k - 1 - t else t

theorem travPos_lt (β : X → Bool) {k : X} {t : ℕ} (ht : t < m k) : travPos m β k t < m k := by
  unfold travPos
  split_ifs <;> omega

theorem travPos_travPos (β : X → Bool) {k : X} {t : ℕ} (ht : t < m k) :
    travPos m β k (travPos m β k t) = t := by
  unfold travPos
  split_ifs <;> omega

theorem trav_false {β : X → Bool} {k : X} (hb : β k = false) (p : ℕ) : trav m β k p = p := by
  simp [trav, hb]

theorem trav_true {β : X → Bool} {k : X} (hb : β k = true) (p : ℕ) :
    trav m β k p = 3 * m k - p := by
  simp [trav, hb]

theorem travPos_false {β : X → Bool} {k : X} (hb : β k = false) (t : ℕ) : travPos m β k t = t := by
  simp [travPos, hb]

theorem travPos_true {β : X → Bool} {k : X} (hb : β k = true) (t : ℕ) :
    travPos m β k t = m k - 1 - t := by
  simp [travPos, hb]

variable [DecidableEq X]

/-- The clause that is visited by a detour from position `ℓ` of the chain of `k`: the clause
attached there, if this position is its chosen occurrence. -/
def detour (occ : (k : X) → Fin (m k) → Option (C × Bool)) (wit : C → Σ k : X, Fin (m k))
    (k : X) (ℓ : Fin (m k)) : Option C :=
  (occ k ℓ).bind fun p => if wit p.1 = ⟨k, ℓ⟩ then some p.1 else none

/-- The clause visited from the `t`-th position in the direction of traversal. -/
def detourAt (β : X → Bool) (occ : (k : X) → Fin (m k) → Option (C × Bool))
    (wit : C → Σ k : X, Fin (m k)) (k : X) (t : ℕ) : Option C :=
  if h : t < m k then detour occ wit k ⟨travPos m β k t, travPos_lt β h⟩ else none

/-- The node after the `p`-th node of the chain of `k` in the direction of traversal. -/
def nextE (nxt : Perm X) (β : X → Bool) (occ : (k : X) → Fin (m k) → Option (C × Bool))
    (wit : C → Σ k : X, Fin (m k)) (k : X) (p : ℕ) : GNode X C m :=
  if p = 3 * m k then jn (nxt k)
  else if p % 3 = 1 then (detourAt β occ wit k (p / 3)).elim (eN β k (p + 1)) cln
  else eN β k (p + 1)

/-- The tour of an assignment, as a function on the nodes. -/
def tourFun (nxt : Perm X) (β : X → Bool) (occ : (k : X) → Fin (m k) → Option (C × Bool))
    (wit : C → Σ k : X, Fin (m k)) : GNode X C m → GNode X C m
  | Sum.inl k => eN β k 0
  | Sum.inr (Sum.inl ⟨k, j⟩) => nextE nxt β occ wit k (trav m β k j)
  | Sum.inr (Sum.inr c) => eN β (wit c).1 (3 * travPos m β (wit c).1 (wit c).2 + 2)

variable (nxt : Perm X) (β : X → Bool) (occ : (k : X) → Fin (m k) → Option (C × Bool))
  (wit : C → Σ k : X, Fin (m k))

theorem tourFun_jn (k : X) : tourFun nxt β occ wit (jn k) = eN β k 0 := rfl

theorem tourFun_cln (c : C) : tourFun nxt β occ wit (cln c) =
    eN β (wit c).1 (3 * travPos m β (wit c).1 (wit c).2 + 2) := rfl

theorem tourFun_eN {k : X} {p : ℕ} (hp : p ≤ 3 * m k) :
    tourFun nxt β occ wit (eN β k p) = nextE nxt β occ wit k p := by
  rw [eN_eq β hp]
  change nextE nxt β occ wit k (trav m β k (trav m β k p)) = _
  rw [trav_trav β hp]

theorem nextE_last (k : X) : nextE nxt β occ wit k (3 * m k) = jn (nxt k) := by
  simp [nextE]

theorem nextE_step {k : X} {p : ℕ} (hp : p ≠ 3 * m k)
    (h : p % 3 ≠ 1 ∨ detourAt β occ wit k (p / 3) = none) :
    nextE nxt β occ wit k p = eN β k (p + 1) := by
  unfold nextE
  rcases h with h | h
  · simp [hp, h]
  · by_cases h1 : p % 3 = 1
    · simp [hp, h1, h]
    · simp [hp, h1]

theorem nextE_detour {k : X} {t : ℕ} {c : C} (h : detourAt β occ wit k t = some c) :
    nextE nxt β occ wit k (3 * t + 1) = cln c := by
  have h1 : 3 * t + 1 ≠ 3 * m k := by omega
  have h2 : (3 * t + 1) % 3 = 1 := by omega
  have h3 : (3 * t + 1) / 3 = t := by omega
  simp [nextE, h1, h2, h3, h]

variable {β occ wit}

/-- With one chosen true occurrence for every clause, the detour from a position visits the
clause that chose it. -/
theorem detour_eq_some (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1)) {k : X}
    {ℓ : Fin (m k)} {c : C} : detour occ wit k ℓ = some c ↔ wit c = ⟨k, ℓ⟩ := by
  unfold detour
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Option.bind_eq_some_iff.mp h
    by_cases hc : wit p.1 = ⟨k, ℓ⟩
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hp
      rw [← hp]
      exact hc
    · simp [hc] at hp
  · intro h
    have h1 := hw c
    rw [h] at h1
    change occ k ℓ = some (c, β k) at h1
    simp [h1, h]

theorem detourAt_eq_some (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1)) {k : X}
    {t : ℕ} (ht : t < m k) {c : C} :
    detourAt β occ wit k t = some c ↔ wit c = ⟨k, ⟨travPos m β k t, travPos_lt β ht⟩⟩ := by
  unfold detourAt
  simp only [ht, ↓reduceDIte]
  exact detour_eq_some hw

/-- The occurrence behind a detour is true under the assignment. -/
theorem occ_of_detourAt (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1)) {k : X}
    {t : ℕ} (ht : t < m k) {c : C} (h : detourAt β occ wit k t = some c) :
    occ k ⟨travPos m β k t, travPos_lt β ht⟩ = some (c, β k) := by
  have h1 := hw c
  rw [(detourAt_eq_some hw ht).mp h] at h1
  exact h1

/-- The tour returns from a clause node to the chain behind the detour. -/
theorem tourFun_cln_of_detourAt (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1))
    {k : X} {t : ℕ} (ht : t < m k) {c : C} (h : detourAt β occ wit k t = some c) :
    tourFun nxt β occ wit (cln c) = eN β k (3 * t + 2) := by
  rw [tourFun_cln, (detourAt_eq_some hw ht).mp h]
  change eN β k (3 * travPos m β k (travPos m β k t) + 2) = _
  rw [travPos_travPos β ht]

/-- Two steps of the tour: from a node of a chain to the next one, directly or through a clause
node. -/
theorem tourFun_chain_step (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1)) {k : X}
    {p : ℕ} (hp : p < 3 * m k) :
    tourFun nxt β occ wit (eN β k p) = eN β k (p + 1) ∨
      ∃ c, tourFun nxt β occ wit (eN β k p) = cln c ∧
        tourFun nxt β occ wit (cln c) = eN β k (p + 1) := by
  rw [tourFun_eN nxt β occ wit hp.le]
  by_cases h1 : p % 3 = 1
  · rcases hd : detourAt β occ wit k (p / 3) with _ | c
    · exact Or.inl (nextE_step nxt β occ wit (by omega) (Or.inr hd))
    · have ht : p / 3 < m k := by omega
      have e1 : 3 * (p / 3) + 1 = p := by omega
      refine Or.inr ⟨c, ?_, ?_⟩
      · rw [← e1]
        simpa [e1] using nextE_detour nxt β occ wit hd
      · rw [tourFun_cln_of_detourAt nxt hw ht hd]
        congr 1
        omega
  · exact Or.inl (nextE_step nxt β occ wit (by omega) (Or.inl h1))

/-- Every clause node is the next node after a chain node. -/
theorem exists_eN_to_cln (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1)) (c : C) :
    ∃ (k : X) (p : ℕ), p ≤ 3 * m k ∧ tourFun nxt β occ wit (eN β k p) = cln c := by
  rcases hwc : wit c with ⟨k, ℓ⟩
  have hℓ := ℓ.isLt
  have ht : travPos m β k ℓ < m k := travPos_lt β hℓ
  refine ⟨k, 3 * travPos m β k ℓ + 1, by omega, ?_⟩
  rw [tourFun_eN nxt β occ wit (by omega)]
  refine nextE_detour nxt β occ wit ((detourAt_eq_some hw ht).mpr ?_)
  rw [hwc]
  congr 1
  exact Fin.ext (travPos_travPos β hℓ).symm

/-- The tour function is onto. -/
theorem tourFun_surjective (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1)) :
    Function.Surjective (tourFun nxt β occ wit) := by
  rintro (k' | ⟨k, ⟨j, hj⟩⟩ | c)
  · refine ⟨eN β (nxt.symm k') (3 * m (nxt.symm k')), ?_⟩
    rw [tourFun_eN nxt β occ wit le_rfl, nextE_last, Equiv.apply_symm_apply]
    rfl
  · have hj' := Nat.le_of_lt_succ hj
    change ∃ x, tourFun nxt β occ wit x = chn k j hj'
    rw [chn_eq_eN β hj']
    have hp_le : trav m β k j ≤ 3 * m k := trav_le β hj'
    rcases Nat.eq_zero_or_pos (trav m β k j) with h0 | hpos
    · exact ⟨jn k, by rw [tourFun_jn, h0]⟩
    · have hq : trav m β k j - 1 < 3 * m k := by omega
      have e1 : trav m β k j - 1 + 1 = trav m β k j := by omega
      rcases tourFun_chain_step nxt hw hq with h | ⟨c, _, h⟩
      · exact ⟨eN β k (trav m β k j - 1), by rw [h, e1]⟩
      · exact ⟨cln c, by rw [h, e1]⟩
  · obtain ⟨k, p, _, h⟩ := exists_eN_to_cln nxt hw c
    exact ⟨_, h⟩

/-- The tour function follows the arcs of the graph. -/
theorem tourFun_arc (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1))
    (v : GNode X C m) : GArc nxt m occ v (tourFun nxt β occ wit v) := by
  rcases v with k | ⟨k, ⟨j, hj⟩⟩ | c
  · change GArc nxt m occ (jn k) (eN β k 0)
    rw [eN_eq β (Nat.zero_le _)]
    refine ⟨rfl, ?_⟩
    change trav m β k 0 = 0 ∨ trav m β k 0 = 3 * m k
    unfold trav
    split_ifs <;> omega
  · have hj' := Nat.le_of_lt_succ hj
    change GArc nxt m occ (chn k j hj') (nextE nxt β occ wit k (trav m β k j))
    have hp_le : trav m β k j ≤ 3 * m k := trav_le β hj'
    have hjp : trav m β k (trav m β k j) = j := trav_trav β hj'
    by_cases hlast : trav m β k j = 3 * m k
    · rw [hlast, nextE_last]
      refine ⟨rfl, ?_⟩
      change j = 0 ∨ j = 3 * m k
      revert hlast
      unfold trav
      split_ifs <;> omega
    · have hstep : ∀ hle : trav m β k j + 1 ≤ 3 * m k,
          GArc nxt m occ (chn k j hj') (chn k (trav m β k (trav m β k j + 1)) (trav_le β hle)) := by
        intro hle
        refine ⟨rfl, ?_⟩
        change trav m β k (trav m β k j + 1) = j + 1 ∨ j = trav m β k (trav m β k j + 1) + 1
        revert hlast hle
        unfold trav
        split_ifs <;> omega
      by_cases h1 : trav m β k j % 3 = 1
      · rcases hd : detourAt β occ wit k (trav m β k j / 3) with _ | c
        · rw [nextE_step nxt β occ wit hlast (Or.inr hd), eN_eq β (by omega)]
          exact hstep (by omega)
        · have ht : trav m β k j / 3 < m k := by omega
          have e1 : 3 * (trav m β k j / 3) + 1 = trav m β k j := by omega
          have hn : nextE nxt β occ wit k (trav m β k j) = cln c := by
            rw [← e1]
            simpa [e1] using nextE_detour nxt β occ wit hd
          rw [hn]
          have hocc := occ_of_detourAt hw ht hd
          refine ⟨⟨travPos m β k (trav m β k j / 3), travPos_lt β ht⟩, ?_⟩
          cases hb : β k
          · rw [hb] at hocc
            refine Or.inl ⟨?_, hocc⟩
            change j = 3 * travPos m β k (trav m β k j / 3) + 1
            rw [travPos_false hb]
            rw [trav_false hb] at e1
            rw [trav_false hb]
            omega
          · rw [hb] at hocc
            refine Or.inr ⟨?_, hocc⟩
            change j = 3 * travPos m β k (trav m β k j / 3) + 2
            rw [travPos_true hb]
            rw [trav_true hb] at e1 ht
            rw [trav_true hb]
            omega
      · rw [nextE_step nxt β occ wit hlast (Or.inl h1), eN_eq β (by omega)]
        exact hstep (by omega)
  · change GArc nxt m occ (cln c) (eN β (wit c).1 (3 * travPos m β (wit c).1 (wit c).2 + 2))
    have hocc := hw c
    rcases hwc : wit c with ⟨k, ℓ⟩
    rw [hwc] at hocc
    change occ k ℓ = some (c, β k) at hocc
    change GArc nxt m occ (cln c) (eN β k (3 * travPos m β k ℓ + 2))
    have hℓ := ℓ.isLt
    have ht : travPos m β k ℓ < m k := travPos_lt β hℓ
    rw [eN_eq β (by omega)]
    refine ⟨ℓ, ?_⟩
    cases hb : β k
    · rw [hb] at hocc
      refine Or.inl ⟨?_, hocc⟩
      change trav m β k (3 * travPos m β k ℓ + 2) = 3 * ℓ + 2
      rw [trav_false hb, travPos_false hb]
    · rw [hb] at hocc
      refine Or.inr ⟨?_, hocc⟩
      change trav m β k (3 * travPos m β k ℓ + 2) = 3 * ℓ + 1
      rw [trav_true hb, travPos_true hb]
      omega

/-- All nodes of the chain of `k` lie in the cycle of the junction of `k`. -/
theorem sameCycle_chain (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1))
    (τ : Perm (GNode X C m)) (hτ : ∀ v, τ v = tourFun nxt β occ wit v) (k : X) :
    ∀ p, p ≤ 3 * m k → τ.SameCycle (jn k) (eN β k p) := by
  intro p
  induction p with
  | zero =>
    intro _
    rw [← tourFun_jn nxt β occ wit k, ← hτ]
    exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
  | succ p ih =>
    intro hp
    have h := ih (by omega)
    rcases tourFun_chain_step nxt hw (by omega : p < 3 * m k) with h1 | ⟨c, h1, h2⟩
    · rw [← h1, ← hτ]
      exact Perm.sameCycle_apply_right.mpr h
    · rw [← h2, ← hτ, ← h1, ← hτ]
      exact Perm.sameCycle_apply_right.mpr (Perm.sameCycle_apply_right.mpr h)

/-- The tour of an assignment is a single cycle. -/
theorem tour_isCycleOn [Finite X] (hnxt : nxt.IsCycleOn Set.univ)
    (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1))
    (τ : Perm (GNode X C m)) (hτ : ∀ v, τ v = tourFun nxt β occ wit v) (k₀ : X) :
    τ.IsCycleOn Set.univ := by
  have hjn : ∀ k, τ.SameCycle (jn k₀) (jn k) := by
    refine cycle_induction hnxt (fun k => τ.SameCycle (jn k₀) (jn k)) k₀
      (Perm.SameCycle.refl _ _) ?_
    intro k hk
    have h1 := sameCycle_chain nxt hw τ hτ k (3 * m k) le_rfl
    have h2 : τ (eN β k (3 * m k)) = jn (nxt k) := by
      rw [hτ, tourFun_eN nxt β occ wit le_rfl, nextE_last]
    rw [← h2]
    exact Perm.sameCycle_apply_right.mpr (hk.trans h1)
  refine isCycleOn_univ_of_sameCycle (jn k₀) ?_
  rintro (k | ⟨k, ⟨j, hj⟩⟩ | c)
  · exact hjn k
  · have hj' := Nat.le_of_lt_succ hj
    change τ.SameCycle (jn k₀) (chn k j hj')
    rw [chn_eq_eN β hj']
    exact (hjn k).trans (sameCycle_chain nxt hw τ hτ k _ (trav_le β hj'))
  · obtain ⟨k, p, hp, h⟩ := exists_eN_to_cln nxt hw c
    change τ.SameCycle (jn k₀) (cln c)
    rw [← h, ← hτ]
    exact Perm.sameCycle_apply_right.mpr ((hjn k).trans (sameCycle_chain nxt hw τ hτ k p hp))

/-- The tour uses the arc from node `1` to node `0` of a chain exactly when the assignment is
true for its variable. -/
theorem tourFun_one (hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1)) {k : X}
    (hm : 1 ≤ m k) :
    tourFun nxt β occ wit (chn k 1 (by omega)) = chn k 0 (Nat.zero_le _) ↔ β k = true := by
  have h1 : (1 : ℕ) ≤ 3 * m k := by omega
  cases hb : β k
  · constructor
    · intro h
      exfalso
      have e1 : (chn k 1 h1 : GNode X C m) = eN β k 1 := by
        rw [chn_eq_eN β h1, trav_false hb]
      rw [e1] at h
      rcases tourFun_chain_step nxt hw (by omega : 1 < 3 * m k) with h' | ⟨c, h', _⟩
      · rw [h', eN_eq β (by omega)] at h
        have := chn_inj h
        rw [trav_false hb] at this
        omega
      · rw [h'] at h
        exact chn_ne_cln _ _ _ _ h.symm
    · intro h
      exact absurd h (by simp)
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    have e1 : (chn k 1 h1 : GNode X C m) = eN β k (3 * m k - 1) := by
      rw [chn_eq_eN β h1, trav_true hb]
    rw [e1, tourFun_eN nxt β occ wit (by omega),
      nextE_step nxt β occ wit (by omega) (Or.inl (by omega)), eN_eq β (by omega)]
    exact (chn_congr k _ (by rw [trav_true hb]; omega)).trans rfl

variable {nxt}

/-- **From a satisfying assignment to a tour.** If the assignment `β` makes an occurrence of
every clause true, there is a tour along the arcs of the graph that uses the arc from node `1` to
node `0` of a chain exactly when `β` is true for its variable. -/
theorem gadget_tour [Finite X] [Finite C] [Nonempty X] (hnxt : nxt.IsCycleOn Set.univ)
    (hm : ∀ k, 1 ≤ m k) (β : X → Bool)
    (hsat : ∀ c, ∃ (k : X) (ℓ : Fin (m k)), occ k ℓ = some (c, β k)) :
    ∃ σ : Perm (GNode X C m), σ.IsCycleOn Set.univ ∧ (∀ v, GArc nxt m occ v (σ v)) ∧
      ∀ k, σ (chn k 1 (by have := hm k; omega)) = chn k 0 (Nat.zero_le _) ↔ β k = true := by
  choose wk wℓ hwit using hsat
  let wit : C → Σ k : X, Fin (m k) := fun c => ⟨wk c, wℓ c⟩
  have hw : ∀ c, occ (wit c).1 (wit c).2 = some (c, β (wit c).1) := hwit
  have hsurj := tourFun_surjective nxt hw
  let σ : Perm (GNode X C m) := Equiv.ofBijective (tourFun nxt β occ wit)
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hσ : ∀ v, σ v = tourFun nxt β occ wit v := fun v => rfl
  obtain ⟨k₀⟩ := ‹Nonempty X›
  refine ⟨σ, tour_isCycleOn nxt hnxt hw σ hσ k₀, fun v => ?_, fun k => ?_⟩
  · rw [hσ]
    exact tourFun_arc nxt hw v
  · rw [hσ]
    exact tourFun_one nxt hw (hm k)

end GadgetTour

end Lemmata.XCLowerBounds

module

public import Lemmata.XCLowerBounds.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Tours

A tour of the complete graph on `V` is given by a permutation of `V` that is a single cycle on
all of `V`. This file contains the characteristic vector of a tour on a given edge, an induction
principle along a tour, and the passage from a directed graph to an undirected one: every node
`v` becomes a path `(v, 0), (v, 1), (v, 2)`, and an arc from `v` to `u` becomes the edge between
`(v, 2)` and `(u, 0)`. The tours of the complete graph that use only these edges are the lifts of
the directed tours.
-/

namespace Lemmata.XCLowerBounds

open Equiv

section Basic

variable {V : Type*}

/-- The characteristic vector of the tour of `σ` on the edge `{u, v}`. -/
theorem tourVector_mk [DecidableEq V] (σ : Perm V) (u v : V) (h : ¬(s(u, v)).IsDiag) :
    tourVector σ ⟨s(u, v), h⟩ = if σ u = v ∨ σ v = u then 1 else 0 := by
  unfold tourVector
  have e : (⟨s(u, v), h⟩ : {e : Sym2 V // ¬e.IsDiag}) ∈
      {e : {e : Sym2 V // ¬e.IsDiag} | ∃ w, e.1 = s(w, σ w)} ↔ (σ u = v ∨ σ v = u) := by
    simp only [Set.mem_ofPred_eq, Sym2.eq_iff]
    constructor
    · rintro ⟨w, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨u, Or.inl ⟨rfl, h.symm⟩⟩
      · exact ⟨v, Or.inr ⟨h.symm, rfl⟩⟩
  by_cases hc : σ u = v ∨ σ v = u
  · rw [Set.indicator_of_mem (e.mpr hc)]
    simp only [hc, ↓reduceIte, Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt e.mp hc)]
    simp only [hc, ↓reduceIte]

/-- A tour and the reversed tour have the same edges. -/
theorem tourVector_inv (σ : Perm V) : tourVector σ⁻¹ = tourVector σ := by
  classical
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [tourVector_mk, tourVector_mk]
    have e1 : (σ⁻¹ u = v ∨ σ⁻¹ v = u) ↔ (σ u = v ∨ σ v = u) := by
      rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
      constructor
      · rintro (h | h)
        · exact Or.inr h.symm
        · exact Or.inl h.symm
      · rintro (h | h)
        · exact Or.inr h.symm
        · exact Or.inl h.symm
    simp only [e1]

/-- **Induction along a tour.** A property that holds at one vertex and is passed on from every
vertex to the next one holds at all vertices. -/
theorem cycle_induction [Finite V] {σ : Perm V} (hσ : σ.IsCycleOn Set.univ) (P : V → Prop)
    (v : V) (h0 : P v) (hs : ∀ x, P x → P (σ x)) (y : V) : P y := by
  obtain ⟨i, rfl⟩ := (hσ.2 (Set.mem_univ v) (Set.mem_univ y)).exists_nat_pow_eq
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hs _ ih

/-- A permutation is a single cycle on all points if all points lie in the cycle of one point. -/
theorem isCycleOn_univ_of_sameCycle {σ : Perm V} (v : V) (h : ∀ y, σ.SameCycle v y) :
    σ.IsCycleOn Set.univ :=
  ⟨Set.bijOn_univ.mpr σ.bijective, fun x _ y _ => (h x).symm.trans (h y)⟩

/-- A tour of at least three vertices does not return after two steps. -/
theorem no_two_cycle [Fintype V] {σ : Perm V} (hσ : σ.IsCycleOn Set.univ)
    (h3 : 3 ≤ Fintype.card V) (v : V) : σ (σ v) ≠ v := by
  classical
  intro h
  have key : ∀ y, y = v ∨ y = σ v :=
    cycle_induction hσ (fun y => y = v ∨ y = σ v) v (Or.inl rfl) (by
      rintro x (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl h)
  have hle : Fintype.card V ≤ 2 :=
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ ({v, σ v} : Finset V).card := Finset.card_le_card fun y _ => by
          rcases key y with rfl | rfl <;> simp
      _ ≤ 2 := Finset.card_le_two
  omega

/-- A tour of at least two vertices has no fixed point. -/
theorem no_fixed_point [Fintype V] {σ : Perm V} (hσ : σ.IsCycleOn Set.univ)
    (h2 : 2 ≤ Fintype.card V) (v : V) : σ v ≠ v := by
  classical
  intro h
  have key : ∀ y, y = v :=
    cycle_induction hσ (fun y => y = v) v rfl (by
      rintro x rfl
      exact h)
  have hle : Fintype.card V ≤ 1 :=
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ ({v} : Finset V).card := Finset.card_le_card fun y _ => by
          rw [key y]
          simp
      _ = 1 := Finset.card_singleton v
  omega

end Basic

/-! ### From directed to undirected graphs -/

section Lift

variable {N : Type*}

/-- The adjacency of the lifted graph on `N × Fin 3`: the edges `(v, 0) - (v, 1)` and
`(v, 1) - (v, 2)` for every node `v`, and the edge `(v, 2) - (u, 0)` for every arc from `v` to
`u`. -/
def liftAdj (Arc : N → N → Prop) (x y : N × Fin 3) : Prop :=
  (x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0) ∨ (x.2 = 1 ∧ y.2 = 2) ∨
      (x.2 = 2 ∧ y.2 = 1))) ∨
    (x.2 = 2 ∧ y.2 = 0 ∧ Arc x.1 y.1) ∨ (x.2 = 0 ∧ y.2 = 2 ∧ Arc y.1 x.1)

theorem liftAdj_symm {Arc : N → N → Prop} {x y : N × Fin 3} (h : liftAdj Arc x y) :
    liftAdj Arc y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h1.symm, ?_⟩
    rcases h2 with h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
  · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
  · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)

/-- The lift of a permutation `σ` of the nodes: it runs through the path of `v` and continues
with the path of `σ v`. -/
def liftPerm (σ : Perm N) : Perm (N × Fin 3) where
  toFun x :=
    match x.2 with
    | 0 => (x.1, 1)
    | 1 => (x.1, 2)
    | 2 => (σ x.1, 0)
  invFun x :=
    match x.2 with
    | 0 => (σ.symm x.1, 2)
    | 1 => (x.1, 0)
    | 2 => (x.1, 1)
  left_inv := by
    rintro ⟨v, a⟩
    fin_cases a <;> simp
  right_inv := by
    rintro ⟨v, a⟩
    fin_cases a <;> simp

theorem liftPerm_zero (σ : Perm N) (v : N) : liftPerm σ (v, 0) = (v, 1) := rfl

theorem liftPerm_one (σ : Perm N) (v : N) : liftPerm σ (v, 1) = (v, 2) := rfl

theorem liftPerm_two (σ : Perm N) (v : N) : liftPerm σ (v, 2) = (σ v, 0) := rfl

/-- The lifted permutation uses only edges of the lifted graph. -/
theorem liftAdj_liftPerm {Arc : N → N → Prop} {σ : Perm N} (hσ : ∀ v, Arc v (σ v))
    (x : N × Fin 3) : liftAdj Arc x (liftPerm σ x) := by
  obtain ⟨v, a⟩ := x
  fin_cases a
  · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, hσ v⟩)

theorem liftPerm_pow (σ : Perm N) (v : N) (i : ℕ) :
    (liftPerm σ ^ (3 * i)) (v, 0) = ((σ ^ i) v, 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h3 : ∀ w : N, (liftPerm σ ^ 3) (w, 0) = (σ w, 0) := fun w => by
      simp [pow_succ, Perm.mul_apply, liftPerm_zero, liftPerm_one, liftPerm_two]
    rw [show 3 * (i + 1) = 3 + 3 * i by ring, pow_add, Perm.mul_apply, ih, h3, pow_succ' σ,
      Perm.mul_apply]

/-- The lift of a tour is a tour. -/
theorem liftPerm_isCycleOn [Finite N] {σ : Perm N} (hσ : σ.IsCycleOn Set.univ) :
    (liftPerm σ).IsCycleOn Set.univ := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨v₀⟩⟩
  · exact Perm.isCycleOn_of_subsingleton _ _
  · refine isCycleOn_univ_of_sameCycle (v₀, 0) ?_
    rintro ⟨u, a⟩
    obtain ⟨i, rfl⟩ := (hσ.2 (Set.mem_univ v₀) (Set.mem_univ u)).exists_nat_pow_eq
    have h0 : (liftPerm σ).SameCycle (v₀, 0) ((σ ^ i) v₀, 0) :=
      ⟨(3 * i : ℕ), by rw [zpow_natCast, liftPerm_pow]⟩
    have h1 : (liftPerm σ).SameCycle (v₀, 0) ((σ ^ i) v₀, 1) := by
      rw [← liftPerm_zero σ]
      exact Perm.sameCycle_apply_right.mpr h0
    fin_cases a
    · exact h0
    · exact h1
    · change (liftPerm σ).SameCycle (v₀, 0) ((σ ^ i) v₀, 2)
      rw [← liftPerm_one σ]
      exact Perm.sameCycle_apply_right.mpr h1

/-- The characteristic vector of a lifted tour on the edge of an arc. -/
theorem tourVector_liftPerm [DecidableEq N] (σ : Perm N) (v u : N)
    (h : ¬(s((v, (2 : Fin 3)), (u, 0))).IsDiag) :
    tourVector (liftPerm σ) ⟨s((v, 2), (u, 0)), h⟩ = if σ v = u then 1 else 0 := by
  rw [tourVector_mk, liftPerm_two, liftPerm_zero]
  have e : ((σ v, (0 : Fin 3)) = (u, 0) ∨ (u, (1 : Fin 3)) = (v, 2)) ↔ σ v = u := by
    constructor
    · rintro (h | h)
      · exact (Prod.ext_iff.mp h).1
      · exact absurd (show (1 : Fin 3) = 2 from (Prod.ext_iff.mp h).2) (by decide)
    · intro h
      exact Or.inl (by rw [h])
  simp only [e]

/-- **Forward tours of the lifted graph.** A tour of `N × Fin 3` along the edges of the lifted
graph that runs through one path from `(v, 1)` to `(v, 2)` is the lift of a directed tour. -/
theorem lift_forward [Finite N] (Arc : N → N → Prop) (τ : Perm (N × Fin 3))
    (hτ : τ.IsCycleOn Set.univ) (hadj : ∀ x, liftAdj Arc x (τ x)) (h2 : ∀ x, τ (τ x) ≠ x)
    (v₀ : N) (hf : τ (v₀, 1) = (v₀, 2)) :
    ∃ σ : Perm N, σ.IsCycleOn Set.univ ∧ (∀ v, Arc v (σ v)) ∧ τ = liftPerm σ := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hmid : ∀ v, τ (v, 1) = (v, 0) ∨ τ (v, 1) = (v, 2) := by
    intro v
    rcases hadj (v, 1) with ⟨h1, h | h | h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h.1 h10
    · exact Or.inl (Prod.ext h1.symm h.2)
    · exact Or.inr (Prod.ext h1.symm h.2)
    · exact absurd h.1 h12
    · exact absurd h h12
    · exact absurd h h10
  have pmid : ∀ v, τ.symm (v, 1) = (v, 0) ∨ τ.symm (v, 1) = (v, 2) := by
    intro v
    have h := hadj (τ.symm (v, 1))
    rw [Equiv.apply_symm_apply] at h
    rcases h with ⟨h1, h | h | h | h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact Or.inl (Prod.ext h1 h.1)
    · exact absurd h.2 h10
    · exact absurd h.2 h12
    · exact Or.inr (Prod.ext h1 h.1)
    · exact absurd h h10
    · exact absurd h h12
  have stepB : ∀ v, τ (v, 1) = (v, 2) →
      τ (v, 0) = (v, 1) ∧ ∃ u, τ (v, 2) = (u, 0) ∧ Arc v u ∧ τ (u, 1) = (u, 2) := by
    intro v hv
    have h0 : τ (v, 0) = (v, 1) := by
      rcases pmid v with h | h
      · rw [← h, Equiv.apply_symm_apply]
      · exfalso
        have : τ (v, 2) = (v, 1) := by rw [← h, Equiv.apply_symm_apply]
        exact h2 (v, 1) (by rw [hv, this])
    refine ⟨h0, ?_⟩
    rcases hadj (v, 2) with ⟨h1, h | h | h | h⟩ | ⟨_, h, harc⟩ | ⟨h, _⟩
    · exact absurd h.1 h20
    · exact absurd h.1 h12.symm
    · exact absurd h.1 h12.symm
    · exfalso
      have : τ (v, 2) = τ (v, 0) := by
        rw [h0]
        exact Prod.ext h1.symm h.2
      exact h20 (Prod.ext_iff.mp (τ.injective this)).2
    · refine ⟨(τ (v, 2)).1, Prod.ext rfl h, harc, ?_⟩
      rcases hmid (τ (v, 2)).1 with hu | hu
      · exfalso
        have : τ ((τ (v, 2)).1, 1) = τ (v, 2) := by
          rw [hu]
          exact Prod.ext rfl h.symm
        exact h12 (Prod.ext_iff.mp (τ.injective this)).2
      · exact hu
    · exact absurd h h20
  have hall : ∀ x : N × Fin 3, τ (x.1, 1) = (x.1, 2) := by
    refine cycle_induction hτ (fun x => τ (x.1, 1) = (x.1, 2)) (v₀, 0) hf ?_
    rintro ⟨v, a⟩ hv
    change τ (v, 1) = (v, 2) at hv
    obtain ⟨h0, u, hu, _, hu1⟩ := stepB v hv
    fin_cases a
    · change τ ((τ (v, 0)).1, 1) = ((τ (v, 0)).1, 2)
      rw [h0]
      exact hv
    · change τ ((τ (v, 1)).1, 1) = ((τ (v, 1)).1, 2)
      rw [hv]
      exact hv
    · change τ ((τ (v, 2)).1, 1) = ((τ (v, 2)).1, 2)
      rw [hu]
      exact hu1
  have hF : ∀ v, τ (v, 1) = (v, 2) := fun v => hall (v, 0)
  have h0 : ∀ v, τ (v, 0) = (v, 1) := fun v => (stepB v (hF v)).1
  have hnext : ∀ v, ∃ u, τ (v, 2) = (u, 0) ∧ Arc v u := fun v => by
    obtain ⟨_, u, hu, harc, _⟩ := stepB v (hF v)
    exact ⟨u, hu, harc⟩
  choose f hf2 hfarc using hnext
  have hinj : Function.Injective f := by
    intro v v' h
    have : τ (v, 2) = τ (v', 2) := by rw [hf2, hf2, h]
    exact (Prod.ext_iff.mp (τ.injective this)).1
  let σ : Perm N := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hσf : ∀ v, σ v = f v := fun v => rfl
  have hτσ : τ = liftPerm σ := by
    ext1 ⟨v, a⟩
    fin_cases a
    · exact h0 v
    · exact hF v
    · exact hf2 v
  refine ⟨σ, ?_, hfarc, hτσ⟩
  refine isCycleOn_univ_of_sameCycle v₀ fun u => ?_
  have hP : ∀ x : N × Fin 3, σ.SameCycle v₀ x.1 := by
    refine cycle_induction hτ (fun x => σ.SameCycle v₀ x.1) (v₀, 0) (Perm.SameCycle.refl _ _) ?_
    rintro ⟨w, a⟩ hw
    change σ.SameCycle v₀ w at hw
    fin_cases a
    · change σ.SameCycle v₀ (τ (w, 0)).1
      rw [h0]
      exact hw
    · change σ.SameCycle v₀ (τ (w, 1)).1
      rw [hF]
      exact hw
    · change σ.SameCycle v₀ (τ (w, 2)).1
      rw [hf2]
      exact Perm.sameCycle_apply_right.mpr hw
  exact hP (u, 0)

/-- **Tours of the lifted graph.** Every tour of `N × Fin 3` along the edges of the lifted graph
has the same edges as the lift of a directed tour. -/
theorem exists_perm_of_lift_tour [Fintype N] [Nonempty N] (Arc : N → N → Prop)
    (τ : Perm (N × Fin 3)) (hτ : τ.IsCycleOn Set.univ) (hadj : ∀ x, liftAdj Arc x (τ x)) :
    ∃ σ : Perm N, σ.IsCycleOn Set.univ ∧ (∀ v, Arc v (σ v)) ∧
      tourVector τ = tourVector (liftPerm σ) := by
  obtain ⟨v₀⟩ := ‹Nonempty N›
  have hcard : 3 ≤ Fintype.card (N × Fin 3) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have : 0 < Fintype.card N := Fintype.card_pos
    omega
  have h2 := no_two_cycle hτ hcard
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases hf : τ (v₀, 1) = (v₀, 2)
  · obtain ⟨σ, h1, h3, h4⟩ := lift_forward Arc τ hτ hadj h2 v₀ hf
    exact ⟨σ, h1, h3, by rw [h4]⟩
  · -- the tour runs backward: reverse it
    have hb : τ (v₀, 1) = (v₀, 0) := by
      rcases hadj (v₀, 1) with ⟨h1, h | h | h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h.1 h10
      · exact Prod.ext h1.symm h.2
      · exact absurd (show τ (v₀, 1) = (v₀, 2) from Prod.ext h1.symm h.2) hf
      · exact absurd h.1 h12
      · exact absurd h h12
      · exact absurd h h10
    have hadj' : ∀ x, liftAdj Arc x (τ⁻¹ x) := fun x => by
      have h := hadj (τ⁻¹ x)
      rw [Perm.inv_def, Equiv.apply_symm_apply] at h
      exact liftAdj_symm h
    have h2' := no_two_cycle hτ.inv hcard
    have hf' : τ⁻¹ (v₀, 1) = (v₀, 2) := by
      have h := hadj (τ⁻¹ (v₀, 1))
      rw [Perm.inv_def, Equiv.apply_symm_apply] at h
      rcases h with ⟨h1, h | h | h | h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · exfalso
        have e0 : τ⁻¹ (v₀, 1) = (v₀, 0) := Prod.ext h1 h.1
        have e1 : τ (v₀, 0) = (v₀, 1) := by rw [← e0, Perm.inv_def, Equiv.apply_symm_apply]
        exact h2 (v₀, 0) (by rw [e1, hb])
      · exact absurd h.2 h10
      · exact absurd h.2 h12
      · exact Prod.ext h1 h.1
      · exact absurd h h10
      · exact absurd h h12
    obtain ⟨σ, h1, h3, h4⟩ := lift_forward Arc τ⁻¹ hτ.inv hadj' h2' v₀ hf'
    exact ⟨σ, h1, h3, by rw [← tourVector_inv τ, h4]⟩

end Lift

end Lemmata.XCLowerBounds

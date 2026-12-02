module

public import Lemmata.ExtendedFormulations.Defs.Matching
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Perfect matchings: parity and relabelling

A perfect matching pairs up the vertices of a set `U` that are matched inside `U`, so the number
of crossing edges has the parity of `|U|`. In particular a set of odd size is crossed by every
perfect matching, and a perfect matching has at most `(|U| - 1) / 2` edges inside it.
-/

namespace Lemmata.ExtendedFormulations

variable {V W : Type*}

/-- A map on `V` transported along a bijection `e : V ≃ W`. -/
def conjMap (e : V ≃ W) (μ : V → V) : W → W := fun w => e (μ (e.symm w))

@[simp] theorem conjMap_apply (e : V ≃ W) (μ : V → V) (w : W) :
    conjMap e μ w = e (μ (e.symm w)) := rfl

/-- A transported perfect matching is a perfect matching. -/
theorem IsPerfectMatching.conjMap {μ : V → V} (h : IsPerfectMatching μ) (e : V ≃ W) :
    IsPerfectMatching (conjMap e μ) :=
  ⟨fun w => by simp [h.1], fun w hw => h.2 (e.symm w) (by
    have := congrArg e.symm hw
    simpa using this)⟩

/-- Transport does not change the number of crossing edges. -/
theorem crossing_conjMap [DecidableEq V] [DecidableEq W] (e : V ≃ W) (μ : V → V) (U : Finset V) :
    crossing (conjMap e μ) (U.map e.toEmbedding) = crossing μ U := by
  unfold crossing
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  simp

/-- Two perfect matchings on disjoint vertex sets form a perfect matching of the union. -/
theorem IsPerfectMatching.sumMap {μ : V → V} {ν : W → W} (hμ : IsPerfectMatching μ)
    (hν : IsPerfectMatching ν) : IsPerfectMatching (Sum.map μ ν) := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rcases v with v | w
    · simp [hμ.1]
    · simp [hν.1]
  · rcases v with v | w
    · exact hμ.2 v (by simpa using hv)
    · exact hν.2 w (by simpa using hv)

/-- A set of vertices of the first part is crossed only by the edges of the first matching. -/
theorem crossing_sumMap_inl [DecidableEq V] [DecidableEq W] (μ : V → V) (ν : W → W)
    (U : Finset V) :
    crossing (Sum.map μ ν) (U.map Function.Embedding.inl) = crossing μ U := by
  unfold crossing
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  simp

/-- The vertices of `U` whose partner lies in `U` come in pairs. -/
theorem even_card_filter_mem [DecidableEq V] {μ : V → V} (hμ : IsPerfectMatching μ)
    (U : Finset V) : Even (U.filter fun v => μ v ∈ U).card := by
  have h := Finset.sum_involution (s := U.filter fun v => μ v ∈ U) (f := fun _ => (1 : ZMod 2))
    (fun a _ => μ a) (fun _ _ => by decide) (fun a _ _ => hμ.2 a)
    (fun a ha => by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.2, by rw [hμ.1]; exact ha.1⟩)
    (fun a _ => hμ.1 a)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

/-- **Parity.** A set is crossed by an odd number of edges of a perfect matching exactly when it
has an odd number of elements. -/
theorem odd_crossing_iff [DecidableEq V] {μ : V → V} (hμ : IsPerfectMatching μ) (U : Finset V) :
    Odd (crossing μ U) ↔ Odd U.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := U) (fun v => μ v ∈ U)
  have h2 := even_card_filter_mem hμ U
  unfold crossing
  rw [← h1]
  constructor
  · intro h
    exact h2.add_odd h
  · intro h
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    exact (Nat.not_odd_iff_even.mpr (h2.add hne)) h

/-- A set of odd size is crossed by at least one edge of every perfect matching. -/
theorem one_le_crossing [DecidableEq V] {μ : V → V} (hμ : IsPerfectMatching μ) {U : Finset V}
    (hU : Odd U.card) : 1 ≤ crossing μ U :=
  ((odd_crossing_iff hμ U).mpr hU).pos

/-- A finite set with an even number of elements has a perfect matching. -/
theorem exists_isPerfectMatching [Fintype V] (h : Even (Fintype.card V)) :
    ∃ μ : V → V, IsPerfectMatching μ := by
  classical
  obtain ⟨r, hr⟩ := h
  have e : V ≃ Fin r ⊕ Fin r := Fintype.equivOfCardEq (by simp [hr])
  refine ⟨fun v => e.symm (Sum.swap (e v)), fun v => by simp, fun v hv => ?_⟩
  have h1 := congrArg e hv
  simp only [Equiv.apply_symm_apply] at h1
  cases h2 : e v <;> simp [h2] at h1

variable [DecidableEq V]

/-- The edges inside `U` and the crossing edges account for the vertices of `U`. -/
theorem insideEdges_eq (μ : V → V) (U : Finset V) :
    insideEdges μ U = ((U.card : ℝ) - crossing μ U) / 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := U) (fun v => μ v ∈ U)
  have h2 : ((U.filter fun v => μ v ∈ U).card : ℝ) =
      (U.card : ℝ) - ((U.filter fun v => μ v ∉ U).card : ℝ) := by
    rw [← h]
    push_cast
    ring
  unfold insideEdges crossing
  rw [h2]

/-- A perfect matching has at most `(|U| - 1) / 2` edges inside a set `U` of odd size. -/
theorem insideEdges_le {μ : V → V} (hμ : IsPerfectMatching μ) {U : Finset V} (hU : Odd U.card) :
    insideEdges μ U ≤ ((U.card : ℝ) - 1) / 2 := by
  rw [insideEdges_eq]
  have h : (1 : ℝ) ≤ crossing μ U := by exact_mod_cast one_le_crossing hμ hU
  linarith

end Lemmata.ExtendedFormulations

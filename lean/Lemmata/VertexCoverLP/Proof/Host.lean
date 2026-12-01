module

public import Lemmata.VertexCoverLP.Proof.Reduction

@[expose] public section

/-!
# The host graph

The vertices of the host graph are the accepting configurations of the one-free-bit predicates.
An assignment of the variables is compatible with a set of pairwise compatible configurations,
which is an independent set, and the configurations that are not compatible with it form a vertex
cover. Conversely the complement of every vertex cover consists of configurations that are
compatible with a common assignment. For a set of predicates, the numbers of compatible and of
incompatible configurations of its predicates count the satisfied predicates.
-/

namespace Lemmata.VertexCoverLP

open Finset Lemmata.ExtendedFormulations

variable {n k : ℕ}

/-- The assignment `x` is compatible with the configuration `v`: it agrees with it on the
variables of the predicate. -/
def Compatible (x : Fin n → Bool) (v : HostVertex n k) : Prop :=
  ∀ i ∈ v.1.1.1.1, x i = v.1.2 i

instance (x : Fin n → Bool) : DecidablePred (Compatible (k := k) x) := fun v => by
  unfold Compatible
  infer_instance

/-- The configurations that are not compatible with the assignment `x`. -/
def coverOf (x : Fin n → Bool) : Finset (HostVertex n k) := univ.filter fun v => ¬Compatible x v

/-- The configurations that are compatible with the assignment `x`. -/
def indepOf (x : Fin n → Bool) : Finset (HostVertex n k) := univ.filter fun v => Compatible x v

/-- The configurations of the predicates of the set `C`. -/
def cloud (C : Finset (OneFreeBit n k)) : Finset (HostVertex n k) :=
  univ.filter fun v => v.1.1 ∈ C

/-- Two accepting configurations of a predicate that agree on its variables are equal. -/
theorem accepting_ext (P : OneFreeBit n k) {α β : Fin n → Bool} (hα : α ∈ P.1.2)
    (hβ : β ∈ P.1.2) (h : ∀ i ∈ P.1.1, α i = β i) : α = β := by
  funext i
  by_cases hi : i ∈ P.1.1
  · exact h i hi
  · rw [P.2.2.2 α hα i hi, P.2.2.2 β hβ i hi]

/-- An assignment is compatible with one accepting configuration of a predicate if it satisfies
the predicate, and with none otherwise. -/
theorem card_filter_compatible (x : Fin n → Bool) (P : OneFreeBit n k)
    [Decidable (Satisfies x P)] :
    (P.1.2.filter fun α => ∀ i ∈ P.1.1, x i = α i).card = if Satisfies x P then 1 else 0 := by
  by_cases h : Satisfies x P
  · rw [ite_eq_left h]
    obtain ⟨α, hα, hc⟩ := h
    have e : (P.1.2.filter fun α => ∀ i ∈ P.1.1, x i = α i) = {α} := by
      ext β
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hβ, hβc⟩
        exact accepting_ext P hβ hα fun i hi => (hβc i hi).symm.trans (hc i hi)
      · rintro rfl
        exact ⟨hα, hc⟩
    rw [e, card_singleton]
  · rw [ite_eq_right h, card_eq_zero]
    ext β
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    exact fun hβ hc => h ⟨β, hβ, hc⟩

/-- The configurations that are not compatible with an assignment form a vertex cover. -/
theorem isVertexCover_coverOf (x : Fin n → Bool) :
    IsVertexCover (hostGraph n k) (coverOf x) := by
  rintro v w ⟨i, h1, h2, h3⟩
  by_contra h
  push Not at h
  have hv : Compatible x v := by
    by_contra hv
    exact h.1 (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have hw : Compatible x w := by
    by_contra hw
    exact h.2 (mem_filter.mpr ⟨mem_univ _, hw⟩)
  exact h3 ((hv i h1).symm.trans (hw i h2))

/-- The configurations that are compatible with an assignment form an independent set. -/
theorem isIndependentSet_indepOf (x : Fin n → Bool) :
    IsIndependentSet (hostGraph n k) (indepOf x) := by
  rintro v hv w hw ⟨i, h1, h2, h3⟩
  exact h3 (((mem_filter.mp hv).2 i h1).symm.trans ((mem_filter.mp hw).2 i h2))

/-- **Vertex covers come from assignments.** Every vertex cover of the host graph contains the
vertex cover of an assignment. -/
theorem exists_coverOf_subset {U : Finset (HostVertex n k)}
    (hU : IsVertexCover (hostGraph n k) U) : ∃ x : Fin n → Bool, coverOf x ⊆ U := by
  classical
  refine ⟨fun i => decide (∃ v : HostVertex n k, v ∉ U ∧ i ∈ v.1.1.1.1 ∧ v.1.2 i = true),
    fun v hv => ?_⟩
  by_contra hvU
  refine (mem_filter.mp hv).2 fun i hi => ?_
  cases h : v.1.2 i
  · rw [decide_eq_false_iff_not]
    rintro ⟨w, hwU, hiw, hw⟩
    rcases hU v w ⟨i, hi, hiw, by rw [h, hw]; decide⟩ with h1 | h1
    · exact hvU h1
    · exact hwU h1
  · exact decide_eq_true ⟨v, hvU, hi, h⟩

/-- Every independent set of the host graph consists of configurations that are compatible with
a common assignment. -/
theorem exists_subset_indepOf {I : Finset (HostVertex n k)}
    (hI : IsIndependentSet (hostGraph n k) I) : ∃ x : Fin n → Bool, I ⊆ indepOf x := by
  have hU : IsVertexCover (hostGraph n k) (univ \ I) := by
    intro v w hvw
    by_contra h
    push Not at h
    have hv : v ∈ I := by
      by_contra hv
      exact h.1 (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
    have hw : w ∈ I := by
      by_contra hw
      exact h.2 (mem_sdiff.mpr ⟨mem_univ _, hw⟩)
    exact hI v hv w hw hvw
  obtain ⟨x, hx⟩ := exists_coverOf_subset hU
  refine ⟨x, fun v hv => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  by_contra hc
  exact (mem_sdiff.mp (hx (mem_filter.mpr ⟨mem_univ _, hc⟩))).2 hv

/-- **Counting configurations.** The number of configurations of the predicates of `C` with a
property is the sum, over the predicates, of the numbers of their accepting configurations with
the property. -/
theorem card_cloud_filter (C : Finset (OneFreeBit n k))
    (q : OneFreeBit n k → (Fin n → Bool) → Prop) [∀ P α, Decidable (q P α)] :
    ((cloud C).filter fun v => q v.1.1 v.1.2).card = ∑ P ∈ C, (P.1.2.filter (q P)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun v : HostVertex n k => v.1.1)
    (s := (cloud C).filter fun v => q v.1.1 v.1.2) (t := C)
    (fun v hv => mem_coe.mpr (mem_filter.mp (mem_filter.mp (mem_coe.mp hv)).1).2)]
  refine Finset.sum_congr rfl fun P hP => ?_
  refine card_bij (fun v _ => v.1.2) (fun v hv => ?_) (fun v hv w hw h => ?_) (fun α hα => ?_)
  · rw [mem_filter] at hv
    obtain ⟨hv1, rfl⟩ := hv
    exact mem_filter.mpr ⟨v.2, (mem_filter.mp hv1).2⟩
  · rw [mem_filter] at hv hw
    exact Subtype.ext (Prod.ext (hv.2.trans hw.2.symm) h)
  · rw [mem_filter] at hα
    refine ⟨⟨(P, α), hα.1⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hP⟩, hα.2⟩, rfl⟩

/-- A set of `m` predicates has `2 m` configurations. -/
theorem card_cloud (C : Finset (OneFreeBit n k)) : (cloud C).card = 2 * C.card := by
  have h := card_cloud_filter C fun _ _ => True
  simp only [filter_true] at h
  rw [h, Finset.sum_congr rfl fun P _ => P.2.2.1, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The compatible configurations of the predicates of `C` count the satisfied predicates. -/
theorem card_indepOf_inter_cloud (x : Fin n → Bool) (C : Finset (OneFreeBit n k)) :
    (indepOf x ∩ cloud C).card = Set.ncard {P | P ∈ C ∧ Satisfies x P} := by
  classical
  have e1 : indepOf x ∩ cloud C =
      (cloud C).filter fun v => ∀ i ∈ v.1.1.1.1, x i = v.1.2 i := by
    ext v
    rw [mem_inter, mem_filter, indepOf, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨mem_univ _, h.2⟩, h.1⟩⟩
  have e2 : {P | P ∈ C ∧ Satisfies x P} = ↑(C.filter fun P => Satisfies x P) := by
    ext P
    simp
  have h := card_cloud_filter C fun P α => ∀ i ∈ P.1.1, x i = α i
  rw [e1, e2, Set.ncard_coe_finset]
  exact h.trans ((Finset.sum_congr rfl fun P _ => card_filter_compatible x P).trans
    (card_filter _ _).symm)

/-- The incompatible configurations of the predicates of `C` count the predicates twice, minus
the satisfied ones. -/
theorem card_coverOf_inter_cloud (x : Fin n → Bool) (C : Finset (OneFreeBit n k)) :
    (coverOf x ∩ cloud C).card + Set.ncard {P | P ∈ C ∧ Satisfies x P} = 2 * C.card := by
  rw [← card_indepOf_inter_cloud, ← card_cloud]
  have e1 : coverOf x ∩ cloud C = (cloud C).filter fun v => ¬Compatible x v := by
    ext v
    rw [mem_inter, mem_filter, coverOf, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨mem_univ _, h.2⟩, h.1⟩⟩
  have e2 : indepOf x ∩ cloud C = (cloud C).filter fun v => Compatible x v := by
    ext v
    rw [mem_inter, mem_filter, indepOf, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨mem_univ _, h.2⟩, h.1⟩⟩
  rw [e1, e2, add_comm]
  exact card_filter_add_card_filter_not _

end Lemmata.VertexCoverLP

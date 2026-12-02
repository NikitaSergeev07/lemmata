module

public import Lemmata.AffineReductions.Proof.Count

@[expose] public section

/-!
# Vertex cover and independent set on the conflict graph

A graph `K` on `n` vertices is mapped to the set of the partial assignments of its edges, two
for every edge, in the conflict graph. A total assignment is mapped to the set of the partial
assignments that it does not extend, a vertex cover, or to the set of those that it extends, an
independent set. An edge of `K` contributes one extended partial assignment if it is cut and
none otherwise.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations Lemmata.VertexCoverLP

variable {n : ℕ}

/-- The total assignment `s` **extends** the partial assignment `v`. -/
def Extends (s : Assignment n) (v : Edge n × Bool) : Prop :=
  s v.1.1.1 = v.2 ∧ s v.1.1.2 = !v.2

instance (s : Assignment n) (v : Edge n × Bool) : Decidable (Extends s v) := by
  unfold Extends
  infer_instance

/-- The partial assignments that `s` does not extend. -/
def coverOf (s : Assignment n) : Finset (Edge n × Bool) :=
  Finset.univ.filter fun v => ¬Extends s v

/-- The partial assignments that `s` extends. -/
def indepOf (s : Assignment n) : Finset (Edge n × Bool) :=
  Finset.univ.filter fun v => Extends s v

/-- The partial assignments of the edges in `L`. -/
def partials (L : Finset (Edge n)) : Finset (Edge n × Bool) :=
  L ×ˢ Finset.univ

namespace Proof

theorem assigns_fst (v : Edge n × Bool) : Assigns v v.1.1.1 v.2 :=
  Or.inl ⟨rfl, rfl⟩

theorem assigns_snd (v : Edge n × Bool) : Assigns v v.1.1.2 (!v.2) :=
  Or.inr ⟨rfl, rfl⟩

theorem eq_of_extends_of_assigns {s : Assignment n} {v : Edge n × Bool} (h : Extends s v)
    {k : Fin n} {a : Bool} (ha : Assigns v k a) : s k = a := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.1
  · exact h.2

/-- Two partial assignments with a common extension are not adjacent. -/
theorem not_adj_of_extends {s : Assignment n} {v w : Edge n × Bool} (hv : Extends s v)
    (hw : Extends s w) : ¬(conflictGraph n).Adj v w := by
  rintro ⟨k, a, h1, h2⟩
  have e1 := eq_of_extends_of_assigns hv h1
  have e2 := eq_of_extends_of_assigns hw h2
  rw [e1] at e2
  simp at e2

theorem isVertexCover_coverOf (s : Assignment n) :
    IsVertexCover (conflictGraph n) (coverOf s) := by
  intro v w hvw
  by_contra hcon
  push Not at hcon
  have hv : Extends s v := by
    by_contra h
    exact hcon.1 (by simp [coverOf, h])
  have hw : Extends s w := by
    by_contra h
    exact hcon.2 (by simp [coverOf, h])
  exact not_adj_of_extends hv hw hvw

theorem isIndependentSet_indepOf (s : Assignment n) :
    IsIndependentSet (conflictGraph n) (indepOf s) := by
  intro v hv w hw
  simp only [indepOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
  exact not_adj_of_extends hv hw

/-- Pairwise non-adjacent partial assignments have a common extension. -/
theorem exists_extends (A : Set (Edge n × Bool))
    (hA : ∀ v ∈ A, ∀ w ∈ A, ¬(conflictGraph n).Adj v w) :
    ∃ s : Assignment n, ∀ v ∈ A, Extends s v := by
  classical
  refine ⟨fun k => decide (∃ v ∈ A, Assigns v k true), fun v hv => ?_⟩
  have key : ∀ (k : Fin n) (a : Bool), Assigns v k a →
      decide (∃ w ∈ A, Assigns w k true) = a := by
    intro k a ha
    cases a
    · rw [decide_eq_false_iff_not]
      rintro ⟨w, hw, hwk⟩
      exact hA v hv w hw ⟨k, false, ha, by simpa using hwk⟩
    · rw [decide_eq_true_eq]
      exact ⟨v, hv, ha⟩
  exact ⟨key _ _ (assigns_fst v), key _ _ (assigns_snd v)⟩

/-! ### Values -/

theorem card_partials (L : Finset (Edge n)) : ((partials L).card : ℝ) = 2 * L.card := by
  rw [partials, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  push_cast
  ring

theorem card_indepOf_inter (L : Finset (Edge n)) (s : Assignment n) :
    ((indepOf s ∩ partials L).card : ℝ) = satCount cutHolds L s := by
  have e : indepOf s ∩ partials L = (partials L).filter fun v => Extends s v := by
    ext v
    simp only [indepOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [e, satCount_eq_sum, Finset.card_filter, partials, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  obtain ⟨⟨i, j⟩, hij⟩ := e
  cases hi : s i <;> cases hj : s j <;> simp [Extends, cutHolds, hi, hj]

theorem card_coverOf_inter (L : Finset (Edge n)) (s : Assignment n) :
    ((coverOf s ∩ partials L).card : ℝ) = -1 * satCount cutHolds L s + 2 * L.card := by
  have e : coverOf s ∩ partials L = (partials L).filter fun v => ¬Extends s v := by
    ext v
    simp only [coverOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have e' : indepOf s ∩ partials L = (partials L).filter fun v => Extends s v := by
    ext v
    simp only [indepOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have h := Finset.card_filter_add_card_filter_not (s := partials L) fun v => Extends s v
  have h1 := card_indepOf_inter L s
  rw [e'] at h1
  rw [e]
  have h2 : (((partials L).filter fun v => Extends s v).card : ℝ) +
      ((partials L).filter fun v => ¬Extends s v).card = (partials L).card := by
    exact_mod_cast h
  rw [card_partials] at h2
  linarith

/-! ### Degrees -/

/-- Adjacency in the conflict graph, in terms of the end points and the bits. -/
theorem adj_iff (i j i' j' : Fin n) (hij : i < j) (hij' : i' < j') (b b' : Bool) :
    (conflictGraph n).Adj (⟨(i, j), hij⟩, b) (⟨(i', j'), hij'⟩, b') ↔
      (i = i' ∧ b ≠ b') ∨ (j = j' ∧ b ≠ b') ∨ (i = j' ∧ b = b') ∨ (j = i' ∧ b = b') := by
  constructor
  · rintro ⟨k, a, h1, h2⟩
    simp only [Assigns] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine Or.inl ⟨h, ?_⟩
      revert h'
      cases a <;> cases b' <;> simp
    · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
      revert h'
      cases a <;> cases b' <;> simp
    · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
      revert h'
      cases b <;> cases b' <;> simp
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      revert h'
      cases b <;> cases b' <;> simp
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨i, b, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, by
        revert h
        cases b <;> cases b' <;> simp⟩⟩
    · exact ⟨j, !b, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, by
        revert h
        cases b <;> cases b' <;> simp⟩⟩
    · exact ⟨i, b, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, by simp⟩⟩
    · exact ⟨j, !b, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, by simp⟩⟩

/-- The induced subgraph of the conflict graph on the partial assignments of the edges of a
graph of maximum degree at most `Δ` has maximum degree at most `2Δ - 1`. -/
theorem inducedDegreeLE_partials (L : Finset (Edge n)) (Δ : ℕ)
    (hL : ∀ v, edgeDegree L v ≤ Δ) :
    InducedDegreeLE (conflictGraph n) (partials L) (2 * Δ - 1) := by
  classical
  rintro ⟨⟨⟨i, j⟩, hij⟩, b⟩ hv
  have heL : (⟨(i, j), hij⟩ : Edge n) ∈ L := by
    simpa [partials] using hv
  simp only at hij
  set A := L.filter fun e : Edge n => e.1.1 = i ∨ e.1.2 = i with hA
  set B := L.filter fun e : Edge n => e.1.1 = j ∨ e.1.2 = j with hB
  -- the neighbours are determined by their edges, which meet `i` or `j`
  have h1 : ((partials L).filter fun w =>
      (conflictGraph n).Adj (⟨(i, j), hij⟩, b) w).card ≤ (A ∪ B).card := by
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
    · rintro ⟨⟨⟨i', j'⟩, hij'⟩, b'⟩ hw
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, partials, Finset.mem_product,
        Finset.mem_univ, and_true] at hw
      obtain ⟨hwL, hadj⟩ := hw
      rw [adj_iff] at hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hA, hB, Finset.mem_filter]
      rcases hadj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl ⟨hwL, Or.inl h.symm⟩
      · exact Or.inr ⟨hwL, Or.inr h.symm⟩
      · exact Or.inl ⟨hwL, Or.inr h.symm⟩
      · exact Or.inr ⟨hwL, Or.inl h.symm⟩
    · rintro ⟨⟨⟨i', j'⟩, hij'⟩, b'⟩ hw ⟨⟨⟨i'', j''⟩, hij''⟩, b''⟩ hw' heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw hw'
      have hadj := hw.2
      have hadj' := hw'.2
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [adj_iff] at hadj hadj'
      simp only at hij'
      have hb : b' = b'' := by
        by_contra hne
        have hi : i ≠ j := ne_of_lt hij
        have hi' : i' ≠ j' := ne_of_lt hij'
        rcases hadj with ⟨h, hbb⟩ | ⟨h, hbb⟩ | ⟨h, hbb⟩ | ⟨h, hbb⟩ <;>
          rcases hadj' with ⟨h', hbb'⟩ | ⟨h', hbb'⟩ | ⟨h', hbb'⟩ | ⟨h', hbb'⟩ <;>
          first
          | exact hi' (h.symm.trans h')
          | exact hi (h.trans h'.symm)
          | exact hi (h'.trans h.symm)
          | exact hi' (h'.symm.trans h)
          | (revert hbb hbb' hne; cases b <;> cases b' <;> cases b'' <;> simp)
      rw [hb]
  -- both `i` and `j` lie on the edge itself
  have h2 : 1 ≤ (A ∩ B).card := by
    refine Finset.card_pos.mpr ⟨⟨(i, j), hij⟩, ?_⟩
    simp [hA, hB, heL]
  have h3 := Finset.card_union_add_card_inter A B
  have h4 : A.card ≤ Δ := hL i
  have h5 : B.card ≤ Δ := hL j
  have h6 : (A ∪ B).card ≤ 2 * Δ - 1 := by omega
  convert h1.trans h6

/-! ### The reductions -/

/-- MaxCUT on graphs of maximum degree at most `Δ` reduces to vertex cover on the induced
subgraphs of maximum degree at most `2Δ - 1` of the conflict graph. -/
theorem vertexCover_from_maxCut (n Δ : ℕ) (τ σ : ℝ) :
    fcMaxCutDeg n Δ τ σ ≤
        fcVertexCoverDeg (conflictGraph n) (2 * Δ - 1) (1 - τ / 2) (1 - σ / 2) ∧
      fcMaxCutDegSDP n Δ τ σ ≤
        fcVertexCoverDegSDP (conflictGraph n) (2 * Δ - 1) (1 - τ / 2) (1 - σ / 2) := by
  have h := simple_reduction_exact 1 (-1) one_ne_zero (by norm_num)
    (fun (L : {L : Finset (Edge n) // ∀ v, edgeDegree L v ≤ Δ}) (s : Assignment n) =>
      satCount cutHolds L.1 s)
    (fun (W : {W : Finset (Edge n × Bool) // InducedDegreeLE (conflictGraph n) W (2 * Δ - 1)})
        (U : {U : Finset (Edge n × Bool) // IsVertexCover (conflictGraph n) U}) =>
      ((U.1 ∩ W.1).card : ℝ))
    (fun L => (L.1.card : ℝ)) (fun W => (W.1.card : ℝ))
    (fun L => ⟨partials L.1, inducedDegreeLE_partials L.1 Δ L.2⟩)
    (fun s => ⟨coverOf s, isVertexCover_coverOf s⟩) (-1) 2 2 τ σ (by norm_num) two_ne_zero
    (fun L s => card_coverOf_inter L.1 s) (fun L => card_partials L.1) (fun L U => by
      obtain ⟨s, hs⟩ := exists_extends {v | v ∉ U.1} fun v hv w hw hvw => by
        rcases U.2 v w hvw with h | h
        · exact hv h
        · exact hw h
      refine ⟨s, ?_⟩
      have hsub : coverOf s ⊆ U.1 := fun v hv => by
        by_contra hcon
        simp only [coverOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hv (hs v hcon)
      have hle : (coverOf s ∩ partials L.1).card ≤ (U.1 ∩ partials L.1).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right hsub)
      have hle' : ((coverOf s ∩ partials L.1).card : ℝ) ≤ (U.1 ∩ partials L.1).card := by
        exact_mod_cast hle
      linarith)
  have e1 : (-1 * τ + 2) / 2 = 1 - τ / 2 := by ring
  have e2 : (-1 * σ + 2) / 2 = 1 - σ / 2 := by ring
  rw [e1, e2] at h
  exact h

/-- MaxCUT on graphs of maximum degree at most `Δ` reduces to independent set on the induced
subgraphs of maximum degree at most `2Δ - 1` of the conflict graph. -/
theorem independentSet_from_maxCut (n Δ : ℕ) (τ σ : ℝ) :
    fcMaxCutDeg n Δ τ σ ≤
        fcIndependentSetDeg (conflictGraph n) (2 * Δ - 1) (τ / 2) (σ / 2) ∧
      fcMaxCutDegSDP n Δ τ σ ≤
        fcIndependentSetDegSDP (conflictGraph n) (2 * Δ - 1) (τ / 2) (σ / 2) := by
  have h := simple_reduction_exact 1 1 one_ne_zero one_ne_zero
    (fun (L : {L : Finset (Edge n) // ∀ v, edgeDegree L v ≤ Δ}) (s : Assignment n) =>
      satCount cutHolds L.1 s)
    (fun (W : {W : Finset (Edge n × Bool) // InducedDegreeLE (conflictGraph n) W (2 * Δ - 1)})
        (I : {I : Finset (Edge n × Bool) // IsIndependentSet (conflictGraph n) I}) =>
      ((I.1 ∩ W.1).card : ℝ))
    (fun L => (L.1.card : ℝ)) (fun W => (W.1.card : ℝ))
    (fun L => ⟨partials L.1, inducedDegreeLE_partials L.1 Δ L.2⟩)
    (fun s => ⟨indepOf s, isIndependentSet_indepOf s⟩) 1 0 2 τ σ (by norm_num) two_ne_zero
    (fun L s => by
      rw [card_indepOf_inter]
      ring) (fun L => card_partials L.1) (fun L I => by
      obtain ⟨s, hs⟩ := exists_extends {v | v ∈ I.1} fun v hv w hw => I.2 v hv w hw
      refine ⟨s, ?_⟩
      have hsub : I.1 ⊆ indepOf s := fun v hv => by
        simp only [indepOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs v hv
      have hle : (I.1 ∩ partials L.1).card ≤ (indepOf s ∩ partials L.1).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right hsub)
      have hle' : ((I.1 ∩ partials L.1).card : ℝ) ≤ (indepOf s ∩ partials L.1).card := by
        exact_mod_cast hle
      linarith)
  have e1 : (1 * τ + 0) / 2 = τ / 2 := by ring
  have e2 : (1 * σ + 0) / 2 = σ / 2 := by ring
  rw [e1, e2] at h
  exact h

/-- MaxCUT on graphs of bounded degree is a subproblem of MaxCUT. -/
theorem maxCutDeg_le_maxCut (n Δ : ℕ) (τ σ : ℝ) :
    fcMaxCutDeg n Δ τ σ ≤ fcMax (cutHolds (n := n)) τ σ ∧
      fcMaxCutDegSDP n Δ τ σ ≤ fcMaxSDP (cutHolds (n := n)) τ σ := by
  have h := simple_reduction_exact 1 1 one_ne_zero one_ne_zero
    (fun (L : {L : Finset (Edge n) // ∀ v, edgeDegree L v ≤ Δ}) (s : Assignment n) =>
      satCount cutHolds L.1 s)
    (satCount (cutHolds (n := n))) (fun L => (L.1.card : ℝ)) (fun L => (L.card : ℝ))
    (fun L => L.1) id 1 0 1 τ σ (by norm_num) one_ne_zero (fun L s => by simp)
    (fun L => by simp) (fun L u => ⟨u, le_rfl⟩)
  have e1 : (1 * τ + 0) / 1 = τ := by ring
  have e2 : (1 * σ + 0) / 1 = σ := by ring
  rw [e1, e2] at h
  exact h

/-- The conflict graph on `n` variables has `n (n - 1)` vertices. -/
theorem card_conflictGraph (n : ℕ) : Fintype.card (Edge n × Bool) = n * (n - 1) := by
  classical
  have h1 : Fintype.card (Edge n) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
      fun q hq => ⟨(q.2, q.1), ?_, rfl⟩
    · simpa using hp
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · simpa using hq
  have h3 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
        (Finset.univ : Finset (Fin n)).offDiag.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag]
      exact lt_or_lt_iff_ne
    · rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      exact lt_asymm hp hp'
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, h2] at h3
  rw [Fintype.card_prod, Fintype.card_bool, h1]
  have h4 : n * n - n = n * (n - 1) := by
    rw [Nat.mul_sub_one]
  omega

end Proof

end Lemmata.AffineReductions

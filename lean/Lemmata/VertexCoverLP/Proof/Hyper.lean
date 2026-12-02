module

public import Lemmata.VertexCoverLP.Proof.VertexCover

@[expose] public section

/-!
# From not-equal constraint satisfaction to vertex cover in hypergraphs

The vertices of the host hypergraph are the not-equal predicates. The predicates that an
assignment violates form a vertex cover, every vertex cover contains one of these, and the
fraction of satisfied predicates of an instance is one minus the fraction of its predicates in
the vertex cover.
-/

namespace Lemmata.VertexCoverLP

open Finset Lemmata.ExtendedFormulations

variable {n q k : ℕ}

instance (x : Fin n → Fin q) : DecidablePred (SatisfiesNE (k := k) x) := fun P => by
  unfold SatisfiesNE
  infer_instance

/-- The predicates that the assignment `x` violates. -/
def coverNE (x : Fin n → Fin q) : Finset (NotEqual n q k) := univ.filter fun P => ¬SatisfiesNE x P

/-- The violated predicates form a vertex cover of the host hypergraph. -/
theorem isHyperVertexCover_coverNE (x : Fin n → Fin q) :
    IsHyperVertexCover (hostHyperedges n q k) (coverNE x) := by
  rintro e ⟨hcard, i, hi, hdist⟩
  have hinj : Set.InjOn (fun v : NotEqual n q k => v.1.2 i) e := by
    intro v hv w hw h
    by_contra hne
    exact hdist v hv w hw hne h
  have himg : e.image (fun v : NotEqual n q k => v.1.2 i) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn hinj, hcard, Fintype.card_fin]
  have hx : x i ∈ e.image (fun v : NotEqual n q k => v.1.2 i) := by
    rw [himg]
    exact mem_univ _
  obtain ⟨v, hv, hvx⟩ := mem_image.mp hx
  exact ⟨v, hv, mem_filter.mpr ⟨mem_univ _, fun hs => hs i (hi v hv) hvx.symm⟩⟩

/-- **Vertex covers come from assignments.** Every vertex cover of the host hypergraph contains
the vertex cover of an assignment. -/
theorem exists_coverNE_subset {U : Finset (NotEqual n q k)}
    (hU : IsHyperVertexCover (hostHyperedges n q k) U) :
    ∃ x : Fin n → Fin q, coverNE x ⊆ U := by
  classical
  have h : ∀ i : Fin n, ∃ c : Fin q, ∀ v : NotEqual n q k, v ∉ U → i ∈ v.1.1 → v.1.2 i ≠ c := by
    intro i
    by_contra hcon
    push Not at hcon
    choose f hf using hcon
    have hinj : Function.Injective f := by
      intro c c' h
      have h1 := (hf c).2.2
      rw [h, (hf c').2.2] at h1
      exact h1.symm
    have he : univ.image f ∈ hostHyperedges n q k := by
      refine ⟨by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin], i, ?_, ?_⟩
      · intro v hv
        obtain ⟨c, _, rfl⟩ := mem_image.mp hv
        exact (hf c).2.1
      · intro v hv w hw hne
        obtain ⟨c, _, rfl⟩ := mem_image.mp hv
        obtain ⟨c', _, rfl⟩ := mem_image.mp hw
        rw [(hf c).2.2, (hf c').2.2]
        exact fun h => hne (by rw [h])
    obtain ⟨v, hv, hvU⟩ := hU _ he
    obtain ⟨c, _, rfl⟩ := mem_image.mp hv
    exact (hf c).1 hvU
  choose x hx using h
  refine ⟨x, fun v hv => ?_⟩
  by_contra hvU
  exact (mem_filter.mp hv).2 fun i hi => (hx i v hvU hi).symm

/-- The value of an assignment in terms of the violated predicates. -/
theorem neValue_eq_cover (C : Finset (NotEqual n q k)) (hC : C.Nonempty) (x : Fin n → Fin q) :
    neValue C x = 1 - 1 / (C.card : ℝ) * ((coverNE x ∩ C).card : ℝ) := by
  classical
  have hm : (0 : ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr hC)
  have e1 : {P | P ∈ C ∧ SatisfiesNE x P} = ↑(C.filter fun P => SatisfiesNE x P) := by
    ext P
    simp
  have e2 : coverNE x ∩ C = C.filter fun P => ¬SatisfiesNE x P := by
    ext P
    rw [mem_inter, mem_filter, coverNE, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨mem_univ _, h.2⟩, h.1⟩⟩
  have h := card_filter_add_card_filter_not (s := C) fun P => SatisfiesNE x P
  have h' : ((C.filter fun P => SatisfiesNE x P).card : ℝ) +
      ((C.filter fun P => ¬SatisfiesNE x P).card : ℝ) = C.card := by exact_mod_cast h
  unfold neValue
  rw [e1, Set.ncard_coe_finset, e2]
  field_simp
  linarith

section Optimum

variable {V : Type*} [DecidableEq V]

theorem hyperVertexCoverOpt_nonneg (E : Set (Finset V)) (W : Finset V) :
    0 ≤ hyperVertexCoverOpt E W :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

theorem hyperVertexCoverOpt_le (E : Set (Finset V)) (W : Finset V)
    (U : {U : Finset V // IsHyperVertexCover E U}) :
    hyperVertexCoverOpt E W ≤ ((U.1 ∩ W).card : ℝ) :=
  ciInf_le ⟨0, by
    rintro _ ⟨U, rfl⟩
    exact Nat.cast_nonneg _⟩ U

/-- **Larger factors are easier, for vertex cover in hypergraphs.** -/
theorem fcHyperVertexCover_anti (E : Set (Finset V)) {ρ ρ' : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ρ') :
    fcHyperVertexCover E ρ' ≤ fcHyperVertexCover E ρ := by
  unfold fcHyperVertexCover
  refine (guarantee_monotone (-1 : ℝ) (by norm_num) _ _ _ _ _ (fun W => ?_) fun W => le_rfl).1
  have h1 : hyperVertexCoverOpt E W / ρ' ≤ hyperVertexCoverOpt E W / ρ :=
    div_le_div_of_nonneg_left (hyperVertexCoverOpt_nonneg E W) hρ h
  linarith

end Optimum

/-- **From not-equal constraint satisfaction to vertex cover in hypergraphs.** A linear program
for vertex cover in the host hypergraph with approximation factor `(1 - s) / (1 - c)` gives a
linear program of the same size for the not-equal constraint satisfaction problem with
completeness `c` and soundness `s`. -/
theorem fcNotEqual_le_fcHyperVertexCover (n k : ℕ) {q : ℕ} (hq : 0 < q) {c s : ℝ} (hc : c < 1)
    (hs : s < 1) :
    fcNotEqual n q k c s ≤ fcHyperVertexCover (hostHyperedges n q k) ((1 - s) / (1 - c)) := by
  refine (reduction_to_min
    (fun (C : {C : Finset (NotEqual n q k) // C.Nonempty}) (x : Fin n → Fin q) => neValue C.1 x)
    (fun (W : Finset (NotEqual n q k))
      (U : {U : Finset (NotEqual n q k) // IsHyperVertexCover (hostHyperedges n q k) U}) =>
        ((U.1 ∩ W).card : ℝ))
    (hyperVertexCoverOpt (hostHyperedges n q k)) (fun C => C.1)
    (fun x => ⟨coverNE x, isHyperVertexCover_coverNE x⟩) 1 (fun C => 1 / (C.1.card : ℝ)) c s
    hc hs (fun C => by positivity) (fun W U => hyperVertexCoverOpt_le _ W U)
    (fun C x => neValue_eq_cover C.1 C.2 x) fun C hsound => ?_).1
  have hm : (0 : ℝ) < C.1.card := Nat.cast_pos.mpr (card_pos.mpr C.2)
  have : Nonempty {U : Finset (NotEqual n q k) //
      IsHyperVertexCover (hostHyperedges n q k) U} :=
    ⟨⟨coverNE fun _ => ⟨0, hq⟩, isHyperVertexCover_coverNE _⟩⟩
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm]
  refine le_ciInf fun U => ?_
  obtain ⟨x, hx⟩ := exists_coverNE_subset U.2
  have h1 : ((coverNE x ∩ C.1).card : ℝ) ≤ ((U.1 ∩ C.1).card : ℝ) := by
    exact_mod_cast card_le_card (inter_subset_inter_right hx)
  have h3 := hsound x
  rw [neValue_eq_cover C.1 C.2 x] at h3
  have h4 : 1 / (C.1.card : ℝ) * ((coverNE x ∩ C.1).card : ℝ) =
      ((coverNE x ∩ C.1).card : ℝ) / C.1.card := by ring
  rw [h4] at h3
  have h5 : 1 - s ≤ ((coverNE x ∩ C.1).card : ℝ) / C.1.card := by linarith
  rw [le_div_iff₀ hm] at h5
  linarith

/-- **Vertex cover in `q`-uniform hypergraphs within `q - (q² + q) ε`.** -/
theorem fcNotEqual_le_fcHyperVertexCover_eps (n k : ℕ) {q : ℕ} (hq : 0 < q) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ((q : ℝ) ^ 2 + q) * ε < q) :
    fcNotEqual n q k (1 - 1 / q - ε) ε ≤
      fcHyperVertexCover (hostHyperedges n q k) (q - ((q : ℝ) ^ 2 + q) * ε) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hεlt : ε < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have h := fcNotEqual_le_fcHyperVertexCover n k hq (c := 1 - 1 / q - ε) (s := ε)
    (by
      have : 0 < 1 / (q : ℝ) := by positivity
      linarith) hεlt
  refine h.trans (fcHyperVertexCover_anti _ (by linarith) ?_)
  have e : 1 - (1 - 1 / (q : ℝ) - ε) = (1 + q * ε) / q := by
    field_simp
    ring
  have hpos : (0 : ℝ) < 1 + q * ε := by positivity
  rw [e, div_div_eq_mul_div, le_div_iff₀ hpos]
  have e2 : (q - ((q : ℝ) ^ 2 + q) * ε) * (1 + q * ε) =
      (1 - ε) * q - ((q : ℝ) ^ 3 + (q : ℝ) ^ 2) * ε ^ 2 := by ring
  have h2 : 0 ≤ ((q : ℝ) ^ 3 + (q : ℝ) ^ 2) * ε ^ 2 := by positivity
  rw [e2]
  linarith

end Lemmata.VertexCoverLP

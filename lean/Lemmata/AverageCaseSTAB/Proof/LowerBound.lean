module

public import Lemmata.AverageCaseSTAB.Proof.Independent

@[expose] public section

/-!
# The lower bound from a gadget

Let the graph `G` contain the gadget of `K_t` as an induced subgraph. For a nonempty set `a` of
vertices of `K_t`, add the rows of the slack matrix of the stable set problem of `G` for two
instances: the instance of `a` and the instance of the middle vertices of its paths. At the
column of the stable set `S(b)` the sum is `(1 - |a ∩ b|)²` for `|a ∩ b| ≤ 1`. So the two rows
of `a` contain the matrix of unique disjointness without the row of the empty set, and the
argument of Kaibel and Weltge bounds the number of terms of an LP factorization of the slack
matrix from below.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [DecidableEq V] {t q : ℕ} {G : SimpleGraph V}
  (φ : gadget t (2 * q) ↪g G)

/-- The vertices of the gadget whose image lies in `I`. -/
def pull (I : Finset V) : Finset (GadgetVertex t (2 * q)) :=
  univ.filter fun v => φ v ∈ I

/-- The image of the stable set `S(b)` in `G`. -/
def stabImg (b : Finset (Fin t)) : Finset V :=
  (univ.filter (InStab (q := q) b)).map φ.toEmbedding

/-- The image of the instance of `a` in `G`. -/
def instImg (a : Finset (Fin t)) : Finset V :=
  (univ.filter (InInst (q := q) a)).map φ.toEmbedding

/-- The image of the middle vertices of the paths between the vertices of `a` in `G`. -/
def midImg (a : Finset (Fin t)) : Finset V :=
  (univ.filter (InMid (q := q) a)).map φ.toEmbedding

theorem isIndependentSet_pull {I : Finset V} (hI : IsIndependentSet G I) :
    IsIndependentSet (gadget t (2 * q)) (pull φ I) := fun _ hx _ hy hadj =>
  hI _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 (φ.map_rel_iff.mpr hadj)

omit [DecidableEq V] in
theorem isIndependentSet_stabImg (b : Finset (Fin t)) : IsIndependentSet G (stabImg φ b) := by
  intro x hx y hy hadj
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  exact inStab_not_adj b (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hy').2
    (φ.map_rel_iff.mp hadj)

theorem mem_pull_stabImg (b : Finset (Fin t)) (v : GadgetVertex t (2 * q)) :
    v ∈ pull φ (stabImg φ b) ↔ InStab b v := by
  unfold pull stabImg
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨-, w, hw, e⟩
    rw [φ.injective e] at hw
    exact (Finset.mem_filter.mp hw).2
  · intro h
    exact ⟨Finset.mem_univ _, v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- The number of vertices of `I` in the image of a set of vertices of the gadget. -/
theorem card_inter_map (I : Finset V) (P : GadgetVertex t (2 * q) → Prop) [DecidablePred P] :
    (I ∩ (univ.filter P).map φ.toEmbedding).card =
      (univ.filter fun v => v ∈ pull φ I ∧ P v).card := by
  have e : I ∩ (univ.filter P).map φ.toEmbedding =
      (univ.filter fun v => v ∈ pull φ I ∧ P v).map φ.toEmbedding := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      pull]
    constructor
    · rintro ⟨hx, v, hv, rfl⟩
      exact ⟨v, ⟨hx, hv⟩, rfl⟩
    · rintro ⟨v, ⟨hx, hv⟩, rfl⟩
      exact ⟨hx, v, hv, rfl⟩
  rw [e, Finset.card_map]

/-! ### The values and the optima -/

theorem two_mul_card_stabImg_inst (a b : Finset (Fin t)) :
    2 * (stabImg φ b ∩ instImg φ a).card + (a ∩ b).card * ((a ∩ b).card - 1) =
      2 * (a ∩ b).card + (2 * q + 1) * (a.card * (a.card - 1)) := by
  unfold instImg
  rw [card_inter_map]
  simp only [mem_pull_stabImg]
  exact two_mul_card_stab_inst a b

theorem two_mul_card_stabImg_mid (a b : Finset (Fin t)) :
    2 * (stabImg φ b ∩ midImg φ a).card + (a ∩ b).card * ((a ∩ b).card - 1) =
      a.card * (a.card - 1) := by
  unfold midImg
  rw [card_inter_map]
  simp only [mem_pull_stabImg]
  exact two_mul_card_stab_mid a b

/-- The optimum of the instance of a nonempty set `a`, doubled. -/
theorem two_mul_opt_inst (a : Finset (Fin t)) (ha : a.Nonempty) :
    2 * independentSetOpt G (instImg φ a) =
      2 + (2 * (q : ℝ) + 1) * ((a.card * (a.card - 1) : ℕ) : ℝ) := by
  have : Nonempty {I : Finset V // IsIndependentSet G I} :=
    ⟨⟨∅, fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
    refine ciSup_le fun I => ?_
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
    have h := two_mul_card_inst_le (isIndependentSet_pull φ I.2) a
    have h' : (I.1 ∩ instImg φ a).card =
        (univ.filter fun v => v ∈ pull φ I.1 ∧ InInst (q := q) a v).card := card_inter_map φ I.1 _
    rw [h']
    exact_mod_cast h
  · obtain ⟨i, hi⟩ := ha
    have h1 := two_mul_card_stabImg_inst φ a {i}
    have hc : (a ∩ {i}).card = 1 := by
      rw [Finset.inter_singleton_of_mem hi, Finset.card_singleton]
    rw [hc] at h1
    have h2 := le_independentSetOpt G (instImg φ a) ⟨stabImg φ {i}, isIndependentSet_stabImg φ {i}⟩
    have h3 : (2 : ℝ) * ((stabImg φ {i} ∩ instImg φ a).card : ℝ) =
        2 + (2 * (q : ℝ) + 1) * ((a.card * (a.card - 1) : ℕ) : ℝ) := by
      have : 2 * (stabImg φ {i} ∩ instImg φ a).card =
          2 + (2 * q + 1) * (a.card * (a.card - 1)) := by omega
      exact_mod_cast this
    linarith

/-- The optimum of the instance of the middle vertices, doubled. -/
theorem two_mul_opt_mid (a : Finset (Fin t)) :
    2 * independentSetOpt G (midImg φ a) = ((a.card * (a.card - 1) : ℕ) : ℝ) := by
  have : Nonempty {I : Finset V // IsIndependentSet G I} :=
    ⟨⟨∅, fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
    refine ciSup_le fun I => ?_
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
    have h := two_mul_card_mid_le (isIndependentSet_pull φ I.2) a
    have h' : (I.1 ∩ midImg φ a).card =
        (univ.filter fun v => v ∈ pull φ I.1 ∧ InMid (q := q) a v).card := card_inter_map φ I.1 _
    rw [h']
    exact_mod_cast h
  · have h1 := two_mul_card_stabImg_mid φ a ∅
    rw [Finset.inter_empty, Finset.card_empty] at h1
    have h2 := le_independentSetOpt G (midImg φ a) ⟨stabImg φ ∅, isIndependentSet_stabImg φ ∅⟩
    have h3 : (2 : ℝ) * ((stabImg φ ∅ ∩ midImg φ a).card : ℝ) =
        ((a.card * (a.card - 1) : ℕ) : ℝ) := by
      have : 2 * (stabImg φ ∅ ∩ midImg φ a).card = a.card * (a.card - 1) := by omega
      exact_mod_cast this
    linarith

/-- The sum of the two slacks of the set `a` at the stable set `S(b)`. -/
noncomputable def gadgetSlack (a b : Finset (Fin t)) : ℝ :=
  (independentSetOpt G (instImg φ a) - ((stabImg φ b ∩ instImg φ a).card : ℝ)) +
    (independentSetOpt G (midImg φ a) - ((stabImg φ b ∩ midImg φ a).card : ℝ))

/-- The sum of the two slacks is one for disjoint sets. -/
theorem gadgetSlack_of_disjoint (a b : Finset (Fin t)) (ha : a.Nonempty) (hab : Disjoint a b) :
    gadgetSlack φ a b = 1 := by
  have hc : (a ∩ b).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp hab, Finset.card_empty]
  have h1 := two_mul_card_stabImg_inst φ a b
  have h2 := two_mul_card_stabImg_mid φ a b
  rw [hc] at h1 h2
  have h3 := two_mul_opt_inst φ a ha
  have h4 := two_mul_opt_mid φ (G := G) a
  have e1 : (2 : ℝ) * ((stabImg φ b ∩ instImg φ a).card : ℝ) =
      (2 * (q : ℝ) + 1) * ((a.card * (a.card - 1) : ℕ) : ℝ) := by
    have : 2 * (stabImg φ b ∩ instImg φ a).card = (2 * q + 1) * (a.card * (a.card - 1)) := by
      omega
    exact_mod_cast this
  have e2 : (2 : ℝ) * ((stabImg φ b ∩ midImg φ a).card : ℝ) =
      ((a.card * (a.card - 1) : ℕ) : ℝ) := by
    have : 2 * (stabImg φ b ∩ midImg φ a).card = a.card * (a.card - 1) := by omega
    exact_mod_cast this
  unfold gadgetSlack
  linarith

/-- The sum of the two slacks vanishes for sets with one common element. -/
theorem gadgetSlack_of_card_inter (a b : Finset (Fin t)) (hab : (a ∩ b).card = 1) :
    gadgetSlack φ a b = 0 := by
  have ha : a.Nonempty := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hab]; exact one_pos)
    exact ⟨i, (Finset.mem_inter.mp hi).1⟩
  have h1 := two_mul_card_stabImg_inst φ a b
  have h2 := two_mul_card_stabImg_mid φ a b
  rw [hab] at h1 h2
  have h3 := two_mul_opt_inst φ a ha
  have h4 := two_mul_opt_mid φ (G := G) a
  have e1 : (2 : ℝ) * ((stabImg φ b ∩ instImg φ a).card : ℝ) =
      2 + (2 * (q : ℝ) + 1) * ((a.card * (a.card - 1) : ℕ) : ℝ) := by
    have : 2 * (stabImg φ b ∩ instImg φ a).card = 2 + (2 * q + 1) * (a.card * (a.card - 1)) := by
      omega
    exact_mod_cast this
  have e2 : (2 : ℝ) * ((stabImg φ b ∩ midImg φ a).card : ℝ) =
      ((a.card * (a.card - 1) : ℕ) : ℝ) := by
    have : 2 * (stabImg φ b ∩ midImg φ a).card = a.card * (a.card - 1) := by omega
    exact_mod_cast this
  unfold gadgetSlack
  linarith

end Lemmata.AverageCaseSTAB

module

public import Lemmata.VertexCoverLP.Proof.VertexCover
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Greedy colourings

A greedy colouring of a graph repeatedly removes an independent set of maximum size from the
remaining vertices. By an observation of Feige and Jozeph, every independent set meets few of the
colour classes: if it meets `p` of them, the graph has at least `p (p + 1) / 2` vertices.
-/

namespace Lemmata.VertexCoverLP

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} (G : SimpleGraph V)

/-- Among the independent sets inside a set `R` of vertices there is one of maximum size. -/
theorem exists_max_independent (R : Finset V) :
    ∃ J : Finset V, J ⊆ R ∧ IsIndependentSet G J ∧
      ∀ J' : Finset V, J' ⊆ R → IsIndependentSet G J' → J'.card ≤ J.card := by
  classical
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    (R.powerset.filter fun J => IsIndependentSet G J) Finset.card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset R, fun a ha => absurd ha (notMem_empty a)⟩⟩
  rw [mem_filter, mem_powerset] at hJ
  exact ⟨J, hJ.1, hJ.2, fun J' h1 h2 => hmax J' (mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩)⟩

/-- An independent set of maximum size inside `R`. -/
noncomputable def maxIndep (R : Finset V) : Finset V :=
  Classical.choose (exists_max_independent G R)

theorem maxIndep_subset (R : Finset V) : maxIndep G R ⊆ R :=
  (Classical.choose_spec (exists_max_independent G R)).1

theorem isIndependentSet_maxIndep (R : Finset V) : IsIndependentSet G (maxIndep G R) :=
  (Classical.choose_spec (exists_max_independent G R)).2.1

theorem card_le_card_maxIndep {R J : Finset V} (h1 : J ⊆ R) (h2 : IsIndependentSet G J) :
    J.card ≤ (maxIndep G R).card :=
  (Classical.choose_spec (exists_max_independent G R)).2.2 J h1 h2

variable [Fintype V] [DecidableEq V]

/-- The vertices that remain after `j` steps of the greedy colouring. -/
noncomputable def remaining : ℕ → Finset V
  | 0 => univ
  | j + 1 => remaining j \ maxIndep G (remaining j)

/-- The colour class of the step `j` of the greedy colouring: an independent set of maximum size
among the remaining vertices. -/
noncomputable def colorClass (j : ℕ) : Finset V := maxIndep G (remaining G j)

theorem colorClass_subset (j : ℕ) : colorClass G j ⊆ remaining G j := maxIndep_subset G _

theorem isIndependentSet_colorClass (j : ℕ) : IsIndependentSet G (colorClass G j) :=
  isIndependentSet_maxIndep G _

theorem remaining_succ (j : ℕ) : remaining G (j + 1) = remaining G j \ colorClass G j := rfl

theorem remaining_anti {i j : ℕ} (h : i ≤ j) : remaining G j ⊆ remaining G i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact (remaining_succ G _ ▸ sdiff_subset).trans ih

/-- A colour class is nonempty as long as vertices remain. -/
theorem colorClass_nonempty {j : ℕ} (h : (remaining G j).Nonempty) :
    (colorClass G j).Nonempty := by
  obtain ⟨v, hv⟩ := h
  have h1 : IsIndependentSet G {v} := by
    intro a ha b hb hab
    rw [mem_singleton] at ha hb
    rw [ha, hb] at hab
    exact G.loopless.irrefl v hab
  have h2 := card_le_card_maxIndep G (singleton_subset_iff.mpr hv) h1
  rw [card_singleton] at h2
  exact card_pos.mp h2

theorem card_remaining_le (j : ℕ) : (remaining G j).card ≤ Fintype.card V - j := by
  induction j with
  | zero => simp [remaining]
  | succ j ih =>
    rw [remaining_succ, card_sdiff_of_subset (colorClass_subset G j)]
    rcases (remaining G j).eq_empty_or_nonempty with h | h
    · rw [h]
      simp
    · have := card_pos.mpr (colorClass_nonempty G h)
      omega

theorem remaining_card_eq_empty : remaining G (Fintype.card V) = ∅ := by
  have h := card_remaining_le G (Fintype.card V)
  rw [Nat.sub_self, Nat.le_zero, card_eq_zero] at h
  exact h

/-- Every vertex is coloured within `n` steps. -/
theorem exists_mem_colorClass (v : V) : ∃ j, j < Fintype.card V ∧ v ∈ colorClass G j := by
  have h : ∀ j, v ∈ remaining G j ∨ ∃ i, i < j ∧ v ∈ colorClass G i := by
    intro j
    induction j with
    | zero => exact Or.inl (mem_univ v)
    | succ j ih =>
      rcases ih with h | ⟨i, hi, hv⟩
      · by_cases hc : v ∈ colorClass G j
        · exact Or.inr ⟨j, Nat.lt_succ_self j, hc⟩
        · exact Or.inl (by rw [remaining_succ]; exact mem_sdiff.mpr ⟨h, hc⟩)
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hv⟩
  rcases h (Fintype.card V) with h | h
  · rw [remaining_card_eq_empty] at h
    exact absurd h (notMem_empty v)
  · exact h

theorem disjoint_colorClass {i j : ℕ} (h : i < j) :
    Disjoint (colorClass G i) (colorClass G j) := by
  rw [disjoint_left]
  intro v hi hj
  have h1 := remaining_anti G (Nat.succ_le_of_lt h) (colorClass_subset G j hj)
  rw [remaining_succ, mem_sdiff] at h1
  exact h1.2 hi

/-- A vertex has only one colour. -/
theorem colorClass_unique {i j : ℕ} {v : V} (hi : v ∈ colorClass G i) (hj : v ∈ colorClass G j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hj (disjoint_left.mp (disjoint_colorClass G h) hi)
  · exact h
  · exact absurd hi (disjoint_left.mp (disjoint_colorClass G h) hj)

/-- The colour of a vertex. -/
noncomputable def colorOf (v : V) : Fin (Fintype.card V) :=
  ⟨Classical.choose (exists_mem_colorClass G v),
    (Classical.choose_spec (exists_mem_colorClass G v)).1⟩

theorem mem_colorClass_colorOf (v : V) : v ∈ colorClass G (colorOf G v) :=
  (Classical.choose_spec (exists_mem_colorClass G v)).2

theorem mem_colorClass_iff (v : V) (j : Fin (Fintype.card V)) :
    v ∈ colorClass G j ↔ colorOf G v = j := by
  constructor
  · intro h
    exact Fin.ext (colorClass_unique G (mem_colorClass_colorOf G v) h)
  · rintro rfl
    exact mem_colorClass_colorOf G v

/-- **Independent sets meet few colour classes.** If an independent set meets `p` colour classes
of a greedy colouring, then `p² ≤ 2 n`. -/
theorem sq_card_meeting_le {I : Finset V} (hI : IsIndependentSet G I) :
    ((univ.filter fun j : Fin (Fintype.card V) => (I ∩ colorClass G j).Nonempty).card) ^ 2 ≤
      2 * Fintype.card V := by
  set J := univ.filter fun j : Fin (Fintype.card V) => (I ∩ colorClass G j).Nonempty with hJ
  -- a class that meets `I` is at least as large as the number of later classes that meet `I`
  have hcls : ∀ j ∈ J, (J.filter fun l => j ≤ l).card ≤ (colorClass G j).card := by
    intro j _
    have h1 : ((J.filter fun l => j ≤ l).biUnion fun l => I ∩ colorClass G l) ⊆
        remaining G j := by
      intro v hv
      rw [mem_biUnion] at hv
      obtain ⟨l, hl, hv⟩ := hv
      exact remaining_anti G (Fin.le_def.mp (mem_filter.mp hl).2)
        (colorClass_subset G l (mem_inter.mp hv).2)
    have h2 : IsIndependentSet G
        ((J.filter fun l => j ≤ l).biUnion fun l => I ∩ colorClass G l) := by
      intro a ha b hb
      rw [mem_biUnion] at ha hb
      obtain ⟨_, _, ha⟩ := ha
      obtain ⟨_, _, hb⟩ := hb
      exact hI a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
    have h3 := card_le_card_maxIndep G h1 h2
    refine le_trans ?_ h3
    rw [card_biUnion]
    · calc (J.filter fun l => j ≤ l).card = ∑ _l ∈ J.filter fun l => j ≤ l, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun l hl =>
          card_pos.mpr (mem_filter.mp (mem_filter.mp hl).1).2
    · intro l _ l' _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (disjoint_colorClass G (Fin.lt_def.mp h)).mono inter_subset_right inter_subset_right
      · exact ((disjoint_colorClass G (Fin.lt_def.mp h)).mono inter_subset_right
          inter_subset_right).symm
  -- the classes that meet `I` are disjoint
  have hsum : ∑ j ∈ J, (colorClass G j).card ≤ Fintype.card V := by
    rw [← card_biUnion]
    · exact card_le_univ _
    · intro l _ l' _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact disjoint_colorClass G (Fin.lt_def.mp h)
      · exact (disjoint_colorClass G (Fin.lt_def.mp h)).symm
  -- counting the pairs `j ≤ l` twice
  have hswap : ∑ j ∈ J, (J.filter fun l => l ≤ j).card =
      ∑ j ∈ J, (J.filter fun l => j ≤ l).card := by
    simp_rw [card_filter]
    exact Finset.sum_comm
  have hpair : ∀ j ∈ J,
      J.card ≤ (J.filter fun l => j ≤ l).card + (J.filter fun l => l ≤ j).card := by
    intro j _
    refine le_trans (card_le_card fun l hl => ?_) (card_union_le _ _)
    rcases le_total j l with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hl, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hl, h⟩)
  have h4 : J.card * J.card ≤ 2 * ∑ j ∈ J, (J.filter fun l => j ≤ l).card := by
    calc J.card * J.card = ∑ _j ∈ J, J.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, ((J.filter fun l => j ≤ l).card + (J.filter fun l => l ≤ j).card) :=
          Finset.sum_le_sum hpair
      _ = 2 * ∑ j ∈ J, (J.filter fun l => j ≤ l).card := by
          rw [Finset.sum_add_distrib, hswap]
          ring
  have h5 := Finset.sum_le_sum hcls
  rw [sq]
  omega

/-- **Independent sets meet few colour classes.** An independent set of a graph on `n` vertices
meets at most `2 √n` colour classes of a greedy colouring. -/
theorem card_meeting_le {I : Finset V} (hI : IsIndependentSet G I) :
    ((univ.filter fun j : Fin (Fintype.card V) => (I ∩ colorClass G j).Nonempty).card : ℝ) ≤
      2 * √(Fintype.card V) := by
  have h := sq_card_meeting_le G hI
  set p := (univ.filter fun j : Fin (Fintype.card V) => (I ∩ colorClass G j).Nonempty).card
  have h1 : (p : ℝ) ^ 2 ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast h
  have h2 : (2 * √(Fintype.card V : ℝ)) ^ 2 = 4 * (Fintype.card V : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  have h3 : (p : ℝ) ^ 2 ≤ (2 * √(Fintype.card V : ℝ)) ^ 2 := by
    rw [h2]
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    linarith
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp h3

end Lemmata.VertexCoverLP

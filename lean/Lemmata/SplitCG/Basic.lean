module

public import Lemmata.SplitCG.Statement

@[expose] public section

/-!
# The geometry of the product space

The parallel-axis identity `∑ ω_i ‖x^i - z‖² = ‖Ax - z‖² + ∑ ω_i ‖x^i - Ax‖²` gives the distance
to the diagonal, and with it Propositions 2.1 and 2.6, Fact 2.2, Corollary 2.7, Remark 2.8 and
Lemma 3.1.
-/

namespace Lemmata.SplitCG

open scoped InnerProductSpace

universe u v

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
theorem wnormSq_nonneg {ω : ι → ℝ} (hω : ∀ i, 0 ≤ ω i) (x : ι → H) : 0 ≤ wnormSq ω x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hω i) (sq_nonneg _)

theorem sum_smul_sub_avg {ω : ι → ℝ} (hω : IsWeights ω) (x : ι → H) :
    ∑ i, ω i • (x i - avg ω x) = 0 := by
  have h1 : ∑ i, ω i • (x i - avg ω x) = avg ω x - (∑ i, ω i) • avg ω x := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]; rfl
  rw [h1, hω.2, one_smul, sub_self]

/-- The parallel-axis identity. -/
theorem parallel_axis {ω : ι → ℝ} (hω : IsWeights ω) (x : ι → H) (z : H) :
    wnormSq ω (fun i => x i - z) = ‖avg ω x - z‖ ^ 2 + wnormSq ω (fun i => x i - avg ω x) := by
  unfold wnormSq
  have hsplit : ∀ i, ω i * ‖x i - z‖ ^ 2 = ω i * ‖x i - avg ω x‖ ^ 2 +
      2 * ⟪ω i • (x i - avg ω x), avg ω x - z⟫_ℝ + ω i * ‖avg ω x - z‖ ^ 2 := by
    intro i
    have : x i - z = (x i - avg ω x) + (avg ω x - z) := by abel
    rw [this, norm_add_sq_real, real_inner_smul_left]; ring
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← sum_inner, sum_smul_sub_avg hω, inner_zero_left, ← Finset.sum_mul, hω.2]
  ring

theorem diagDistSq_eq {ω : ι → ℝ} (hω : IsWeights ω) (x : ι → H) :
    diagDistSq ω x = wnormSq ω (fun i => x i - avg ω x) := by
  apply le_antisymm
  · exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact wnormSq_nonneg (fun i => (hω.1 i).le) _⟩
      (avg ω x)
  · apply le_ciInf
    intro z
    rw [parallel_axis hω x z]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem diagDistSq_nonneg {ω : ι → ℝ} (hω : IsWeights ω) (x : ι → H) : 0 ≤ diagDistSq ω x := by
  rw [diagDistSq_eq hω]; exact wnormSq_nonneg (fun i => (hω.1 i).le) _

theorem avg_const {ω : ι → ℝ} (hω : IsWeights ω) (y : H) : avg ω (fun _ => y) = y := by
  unfold avg; rw [← Finset.sum_smul, hω.2, one_smul]

theorem avg_of_diag {ω : ι → ℝ} (hω : IsWeights ω) {x : ι → H} (hx : x ∈ diagonal ι H) (i : ι) :
    avg ω x = x i := by
  have : x = fun _ => x i := funext fun j => hx j i
  rw [this, avg_const hω]

theorem diagDistSq_of_diag {ω : ι → ℝ} (hω : IsWeights ω) {x : ι → H} (hx : x ∈ diagonal ι H) :
    diagDistSq ω x = 0 := by
  rw [diagDistSq_eq hω]
  unfold wnormSq
  exact Finset.sum_eq_zero fun i _ => by simp [avg_of_diag hω hx i]

theorem diag_of_diagDistSq {ω : ι → ℝ} (hω : IsWeights ω) {x : ι → H}
    (hx : diagDistSq ω x = 0) : x ∈ diagonal ι H := by
  rw [diagDistSq_eq hω] at hx
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hω.1 i).le (sq_nonneg ‖x i - avg ω x‖)).1 hx
  have hi : ∀ i, x i = avg ω x := by
    intro i
    have := h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hω.1 i).ne'
    · exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
  intro i j
  rw [hi i, hi j]

theorem diagDistSq_pos {ω : ι → ℝ} (hω : IsWeights ω) {x : ι → H} (hx : x ∉ diagonal ι H) :
    0 < diagDistSq ω x :=
  lt_of_le_of_ne (diagDistSq_nonneg hω x) fun h => hx (diag_of_diagDistSq hω h.symm)

theorem continuous_avg (ω : ι → ℝ) : Continuous (fun x : ι → H => avg ω x) := by
  unfold avg
  exact continuous_finsetSum _ fun i _ => continuous_const.smul (continuous_apply i)

theorem continuous_diagDistSq {ω : ι → ℝ} (hω : IsWeights ω) :
    Continuous (fun x : ι → H => diagDistSq ω x) := by
  have : (fun x : ι → H => diagDistSq ω x) =
      fun x => ∑ i, ω i * ‖x i - avg ω x‖ ^ 2 := funext fun x => diagDistSq_eq hω x
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (((continuous_apply i).sub (continuous_avg ω)).norm.pow 2)

namespace Proof

theorem diagonal_decomposition : DiagonalDecomposition.{u, v} := by
  intro ι H _ C
  refine ⟨fun z => ?_, fun x => ?_⟩
  · simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter]
    exact ⟨fun h => h.2, fun h => ⟨fun _ _ => rfl, h⟩⟩
  · constructor
    · rintro ⟨hD, hC⟩
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · exact ⟨0, Set.mem_iInter.2 fun i => isEmptyElim i, funext fun i => isEmptyElim i⟩
      · refine ⟨x i₀, Set.mem_iInter.2 fun i => ?_, funext fun i => hD i i₀⟩
        rw [← hD i i₀]; exact hC i (Set.mem_univ i)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun _ _ => rfl, fun i _ => Set.mem_iInter.1 hz i⟩

theorem product_lmo : ProductLMO.{u, v} := by
  intro ι _ H _ _ ω C g v hω hv
  refine ⟨fun i _ => (hv i).1, fun w hw => ?_⟩
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((hv i).2 _ (hw i (Set.mem_univ i))) (hω i)

theorem diag_dist_formula : DiagDistFormula.{u, v} := by
  intro ι _ H _ _ ω x hω
  exact ⟨parallel_axis hω x, diagDistSq_eq hω x⟩

theorem penalty_zero : PenaltyZero.{u, v} := by
  intro ι _ H _ _ ω C x hω hcl hne
  refine ⟨?_, by simp⟩
  unfold setPenalty
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hω.1 i).le (sq_nonneg _),
    Set.mem_iInter]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have := h i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (hω.1 i).ne'
    · exact ((hcl i).mem_iff_infDist_zero (hne i)).2 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  · rw [((hcl i).mem_iff_infDist_zero (hne i)).1 (h i)]; ring

theorem penalty_bounds : PenaltyBounds.{u, v} := by
  intro ι _ H _ _ ω C x p hω hx hp
  have hdist : ∀ i, Metric.infDist (avg ω x) (C i) = ‖avg ω x - p i‖ := by
    intro i
    apply le_antisymm
    · rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hp i).1
    · refine (Metric.le_infDist ⟨p i, (hp i).1⟩).2 fun c hc => ?_
      rw [dist_eq_norm]
      have h1 : avg ω x - c = (avg ω x - p i) - (c - p i) := by abel
      have h2 := (hp i).2 c hc
      have h3 : ‖avg ω x - p i‖ ^ 2 ≤ ‖avg ω x - c‖ ^ 2 := by
        rw [h1, norm_sub_sq_real (avg ω x - p i) (c - p i)]; nlinarith [sq_nonneg ‖c - p i‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  have hcomp : ∀ i, ‖avg ω x - p i‖ ^ 2 = ‖x i - avg ω x‖ ^ 2 - ‖x i - p i‖ ^ 2 +
      2 * ⟪x i - p i, avg ω x - p i⟫_ℝ := by
    intro i
    have : x i - avg ω x = (x i - p i) - (avg ω x - p i) := by abel
    rw [this, norm_sub_sq_real (x i - p i) (avg ω x - p i), real_inner_comm]; ring
  have hneg : ∑ i, ω i * ⟪x i - p i, avg ω x - p i⟫_ℝ ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hω.1 i).le ?_
    rw [real_inner_comm]; exact (hp i).2 _ (hx i (Set.mem_univ i))
  have hid : setPenalty ω C x = diagDistSq ω x - wnormSq ω (fun i => x i - p i) +
      2 * ∑ i, ω i * ⟪x i - p i, avg ω x - p i⟫_ℝ := by
    unfold setPenalty
    rw [diagDistSq_eq hω]
    unfold wnormSq
    simp only [hdist, hcomp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hid, hneg, Finset.sum_nonneg fun i _ => mul_nonneg (hω.1 i).le (sq_nonneg _), ?_⟩
  rw [hid]
  have := wnormSq_nonneg (fun i => (hω.1 i).le) (fun i => x i - p i)
  linarith

theorem penalty_order : PenaltyOrder.{u, v} := by
  intro ι _ H _ _ ω C x hω hne
  unfold setPenalty
  calc ∑ i, ω i * Metric.infDist (avg ω x) (C i) ^ 2
      ≤ ∑ i, ω i * Metric.infDist (avg ω x) (⋂ i, C i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hω.1 i).le
        exact pow_le_pow_left₀ Metric.infDist_nonneg
          (Metric.infDist_le_infDist_of_subset (Set.iInter_subset C i) hne) 2
    _ = Metric.infDist (avg ω x) (⋂ i, C i) ^ 2 := by rw [← Finset.sum_mul, hω.2, one_mul]

theorem diameter_bounds : DiameterBounds.{u, v} := by
  intro ι _ H _ _ ω C R x y hω hne hR hx hy
  obtain ⟨p, hp⟩ := hne
  have hp' : ∀ i, p ∈ C i := Set.mem_iInter.1 hp
  have hsq : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, ω i * ‖a - b‖ ^ 2 ≤ ω i * R i ^ 2 := fun i a ha b hb =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR i a ha b hb) 2) (hω.1 i).le
  refine ⟨?_, Finset.sum_le_sum fun i _ =>
    hsq i _ (hx i (Set.mem_univ i)) _ (hy i (Set.mem_univ i))⟩
  rw [diagDistSq_eq hω]
  calc wnormSq ω (fun i => x i - avg ω x) ≤ wnormSq ω (fun i => x i - p) := by
        rw [parallel_axis hω x p]; exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ ∑ i, ω i * R i ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq i _ (hx i (Set.mem_univ i)) _ (hp' i)

end Proof

end Lemmata.SplitCG

module

public import Lemmata.BlockFW.Step

@[expose] public section

/-!
# The window of `K` iterations (Lemma 1.4 (ii))

Let `J_k = I_{t+k} ∪ ⋯ ∪ I_{t+K-1}` be the blocks that are still active in the window from step
`k` on. Step `t + k` pays, by Lemma 1.4 (i) with the inactive blocks `J_{k+1} \ I_{t+k}`, for the
gap `G_{J_k}(x_{t+k})` minus the error `e_k` made by evaluating the old oracle answers with the new
gradient. Since inactive blocks do not move, `e_k ≤ G_{J_{k+1} \ I_{t+k}}(x_{t+k+1})`, and the sum
telescopes to `G_{J_0}(x_t) + A_t`; under Assumption 1.1, `J_0` is every block.
-/

namespace Lemmata.BlockFW

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]

/-- The blocks active in the rest of the window: `J_k = I_{t+k} ∪ ⋯ ∪ I_{t+K-1}`. -/
def winSet (I : ℕ → Finset ι) (K t k : ℕ) : Finset ι :=
  (Finset.range (K - k)).biUnion fun j => I (t + k + j)

omit [Fintype ι] in
theorem mem_winSet {I : ℕ → Finset ι} {K t k : ℕ} {i : ι} :
    i ∈ winSet I K t k ↔ ∃ j, j < K - k ∧ i ∈ I (t + k + j) := by
  simp [winSet]

omit [Fintype ι] in
theorem winSet_K (I : ℕ → Finset ι) (K t : ℕ) : winSet I K t K = ∅ := by
  simp [winSet]

omit [Fintype ι] in
theorem winSet_succ (I : ℕ → Finset ι) {K t k : ℕ} (hk : k < K) :
    winSet I K t k = I (t + k) ∪ winSet I K t (k + 1) := by
  ext i
  rw [Finset.mem_union, mem_winSet, mem_winSet]
  constructor
  · rintro ⟨j, hj, hi⟩
    rcases j with _ | j
    · left; simpa using hi
    · right
      exact ⟨j, by omega, by rw [show t + (k + 1) + j = t + k + (j + 1) by ring]; exact hi⟩
  · rintro (hi | ⟨j, hj, hi⟩)
    · exact ⟨0, by omega, by simpa using hi⟩
    · exact ⟨j + 1, by omega, by rw [show t + k + (j + 1) = t + (k + 1) + j by ring]; exact hi⟩

theorem winSet_zero {I : ℕ → Finset ι} {K : ℕ} (hK : IsKActivated I K) (t : ℕ) :
    winSet I K t 0 = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true, mem_winSet]
  obtain ⟨k, hk, hi⟩ := hK t i
  exact ⟨k, by omega, by simpa using hi⟩

omit [Fintype ι] [DecidableEq ι] in
theorem partialGap_union (C : ∀ i, Set (E i)) (g x : PiLp 2 E) {A B : Finset ι}
    [DecidableEq ι] (h : Disjoint A B) :
    partialGap C g x (A ∪ B) = partialGap C g x A + partialGap C g x B :=
  Finset.sum_union h

omit [Fintype ι] in
theorem partialGap_split (C : ∀ i, Set (E i)) (g x : PiLp 2 E) (A B : Finset ι) :
    partialGap C g x A = partialGap C g x (A ∩ B) + partialGap C g x (A \ B) :=
  (Finset.sum_inter_add_sum_sdiff A B _).symm

/-- Lemma 1.4 (ii): over a window of `K` iterations,
`∑_{k<K} P_{t+k} ≥ ρ(G_I(x_t) + A_t, ∑_{k=1}^{K} M_{t+k} D²)`. -/
theorem window_bound {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {M : ℕ → ℝ} {x v : ℕ → PiLp 2 E} {D : ℝ} {K : ℕ} (hrun : IsShortRun C grad I M x v)
    (hC : ∀ i, Convex ℝ (C i)) (hcC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (hD : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) (hM : ∀ t, 0 < M t)
    (hK : IsKActivated I K) (t : ℕ) :
    huber (partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t)
        (∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2) ≤
      ∑ k ∈ Finset.range K, progress grad I M x (t + k) := by
  have hCb : ∀ i, Bornology.IsBounded (C i) := fun i => (hcC i).isBounded
  have hmem := run_mem hC hrun
  -- the degenerate case `K = 0`: no blocks at all
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    have : IsEmpty ι := ⟨fun i => by obtain ⟨k, hk, -⟩ := hK 0 i; omega⟩
    simp [partialGap, extraGap, huber_zero]
  -- linear minimizers for every block at every time
  have hw : ∀ s i, ∃ u ∈ C i, ∀ w ∈ C i, ⟪grad (x s) i, u⟫_ℝ ≤ ⟪grad (x s) i, w⟫_ℝ :=
    fun s i => exists_lmo (hcC i) (hne i) _
  choose w hwC hwmin using hw
  -- notation for the window
  set a : ℕ → ℝ := fun k => partialGap C (grad (x (t + k))) (x (t + k)) (winSet I K t k) with ha
  set c : ℕ → ℝ := fun k => partialGap C (grad (x (t + k))) (x (t + k))
    (winSet I K t k \ I (t + k - 1)) with hc
  set y : ℕ → ℝ := fun k => partialGap C (grad (x (t + k))) (x (t + k)) (I (t + k)) +
    ∑ i ∈ winSet I K t (k + 1) \ I (t + k),
      ⟪grad (x (t + k)) i - grad (x (t + k + 1)) i, x (t + k) i - w (t + k) i⟫_ℝ with hy
  -- step `t + k`
  have hstep : ∀ k ∈ Finset.range K,
      huber |y k| (M (t + k + 1) * D ^ 2) ≤ progress grad I M x (t + k) := by
    intro k _
    exact step_bound hrun hCb hD (hM _) (hmem _) _ Finset.sdiff_disjoint (w (t + k))
      fun i _ => hwC _ i
  -- `y_k ≥ a_k - c_{k+1}`
  have hyk : ∀ k ∈ Finset.range K, a k - c (k + 1) ≤ y k := by
    intro k hk
    have hkK : k < K := Finset.mem_range.mp hk
    set J := winSet I K t (k + 1) \ I (t + k) with hJ
    set s := t + k with hs
    have hsplit : winSet I K t k = I s ∪ J := by
      rw [winSet_succ I hkK, hJ, Finset.union_sdiff_self_eq_union]
    have hdisj : Disjoint (I s) J := Finset.disjoint_sdiff
    -- the gap part
    have hgap : ∑ i ∈ J, ⟪grad (x s) i, x s i - w s i⟫_ℝ =
        partialGap C (grad (x s)) (x s) J :=
      Finset.sum_congr rfl fun i _ => (blockGap_eq (hCb i) _ _ (hwC s i) (hwmin s i)).symm
    -- the error part
    have herr : ∑ i ∈ J, ⟪grad (x (s + 1)) i, x s i - w s i⟫_ℝ ≤
        partialGap C (grad (x (s + 1))) (x (s + 1)) J := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiI : i ∉ I s := (Finset.mem_sdiff.mp hi).2
      rw [← (hrun.2 s i).2 hiI]
      exact le_blockGap (hCb i) _ _ (hwC s i)
    have hc1 : c (k + 1) = partialGap C (grad (x (s + 1))) (x (s + 1)) J := by
      simp only [hc, hJ]
      rw [show t + (k + 1) - 1 = s by rw [hs]; omega, show t + (k + 1) = s + 1 by rw [hs]; ring]
    have hya : y k = partialGap C (grad (x s)) (x s) (I s) +
        ∑ i ∈ J, ⟪grad (x s) i, x s i - w s i⟫_ℝ -
          ∑ i ∈ J, ⟪grad (x (s + 1)) i, x s i - w s i⟫_ℝ := by
      simp only [hy, ← hs, ← hJ, inner_sub_left, Finset.sum_sub_distrib]
      ring
    have haa : a k = partialGap C (grad (x s)) (x s) (I s) +
        partialGap C (grad (x s)) (x s) J := by
      simp only [ha, ← hs]
      rw [hsplit, partialGap_union C _ _ hdisj]
    rw [hya, haa, hc1, hgap]
    linarith
  -- telescoping
  have htele : ∑ k ∈ Finset.range K, (a k - c (k + 1)) =
      partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.range K, a k = a 0 + ∑ k ∈ Finset.Ico 1 K, a k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hKpos]
    have h2 : ∑ k ∈ Finset.range K, c (k + 1) = ∑ k ∈ Finset.Ico 1 K, c k + c K := by
      rw [← Finset.sum_Ico_succ_top (show 1 ≤ K by omega), Finset.sum_Ico_eq_sum_range]
      simp only [add_tsub_cancel_right, add_comm 1]
    have hcK : c K = 0 := by
      simp only [hc, winSet_K, Finset.empty_sdiff]
      rfl
    have ha0 : a 0 = partialGap C (grad (x t)) (x t) Finset.univ := by
      simp only [ha, add_zero, winSet_zero hK]
    have hdiff : ∑ k ∈ Finset.Ico 1 K, a k - ∑ k ∈ Finset.Ico 1 K, c k =
        extraGap C grad I K x t := by
      rw [← Finset.sum_sub_distrib]
      unfold extraGap
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ha, hc]
      rw [partialGap_split C _ _ (winSet I K t k) (I (t + k - 1)), Finset.inter_comm]
      unfold winSet
      ring
    rw [h1, h2, hcK, ha0, ← hdiff]
    ring
  have hsum_y : partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t ≤
      ∑ k ∈ Finset.range K, y k := by
    rw [← htele]
    exact Finset.sum_le_sum hyk
  have hGA : 0 ≤ partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t :=
    add_nonneg (partialGap_nonneg hCb _ _ (hmem t) _)
      (Finset.sum_nonneg fun k _ => partialGap_nonneg hCb _ _ (hmem _) _)
  -- collect with subadditivity
  have hb : ∀ k ∈ Finset.range K, 0 ≤ M (t + k + 1) * D ^ 2 :=
    fun k _ => mul_nonneg (hM _).le (sq_nonneg _)
  calc huber (partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t)
        (∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2)
      ≤ huber (∑ k ∈ Finset.range K, |y k|) (∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2) := by
        apply huber_mono' (Finset.sum_nonneg hb)
        rw [abs_of_nonneg hGA, abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)]
        exact hsum_y.trans (Finset.sum_le_sum fun k _ => le_abs_self _)
    _ ≤ ∑ k ∈ Finset.range K, huber |y k| (M (t + k + 1) * D ^ 2) :=
        huber_subadd0 _ _ _ hb
    _ ≤ ∑ k ∈ Finset.range K, progress grad I M x (t + k) := Finset.sum_le_sum hstep

end Lemmata.BlockFW

module

public import Lemmata.AltLinMin.Statement
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Von Neumann's alternating projections (Proposition 2.1)

A nearest point `p` of a convex set `P` to `z` satisfies `⟪z - p, q - p⟫ ≤ 0` for all `q ∈ P`;
adding this for two points gives the firm nonexpansiveness (2.1) of projections. For a pair
`(z₁, z₂)` of minimal distance, `z₁` is a projection of `z₂` onto `P` and `z₂` one of `z₁` onto `Q`,
so (2.1) bounds every half-step of a run by a decrease of `‖x_t - z₁‖²` or `‖y_t - z₂‖²`, and the
sum telescopes. For compact sets a limit point of `y_t` gives a pair of minimal distance, and the
distances `‖y_t - y‖` to it decrease, so the whole run converges.
-/

namespace Lemmata.AltLinMin

open scoped InnerProductSpace
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The variational inequality of a projection onto a convex set. -/
theorem IsProj.inner_le {P : Set E} (hP : Convex ℝ P) {z p : E} (h : IsProj P z p) :
    ∀ q ∈ P, ⟪z - p, q - p⟫_ℝ ≤ 0 := by
  have : Nonempty P := ⟨⟨p, h.1⟩⟩
  have heq : ‖z - p‖ = ⨅ w : P, ‖z - w‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => h.2 w w.2
    · refine ciInf_le (f := fun w : P => ‖z - w‖) ⟨0, ?_⟩ ⟨p, h.1⟩
      rintro _ ⟨w, rfl⟩
      exact norm_nonneg _
  exact (norm_eq_iInf_iff_real_inner_le_zero hP h.1).mp heq

/-- The projection inequality (2.1). -/
theorem proj_ineq {P : Set E} (hP : Convex ℝ P) {x y p q : E} (hp : IsProj P x p)
    (hq : IsProj P y q) : ‖p - q‖ ^ 2 + ‖(x - p) - (y - q)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h1 := hp.inner_le hP q hq.1
  have h2 := hq.inner_le hP p hp.1
  have e : x - y = (p - q) + ((x - p) - (y - q)) := by abel
  have hi : ⟪p - q, (x - p) - (y - q)⟫_ℝ = -⟪x - p, q - p⟫_ℝ - ⟪y - q, p - q⟫_ℝ := by
    have e1 : ⟪x - p, q - p⟫_ℝ = -⟪p - q, x - p⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    have e2 : ⟪y - q, p - q⟫_ℝ = ⟪p - q, y - q⟫_ℝ := real_inner_comm _ _
    rw [e1, e2, inner_sub_right]
    ring
  rw [e, norm_add_sq_real, hi]
  linarith

omit [InnerProductSpace ℝ E] in
/-- In a pair of minimal distance, each point is a projection of the other. -/
theorem IsMinPair.proj_left {P Q : Set E} {z₁ z₂ : E} (h : IsMinPair P Q z₁ z₂) :
    IsProj P z₂ z₁ :=
  ⟨h.1, fun x hx => by
    rw [norm_sub_rev z₂ z₁, norm_sub_rev z₂ x]
    exact h.2.2 x hx z₂ h.2.1⟩

omit [InnerProductSpace ℝ E] in
theorem IsMinPair.proj_right {P Q : Set E} {z₁ z₂ : E} (h : IsMinPair P Q z₁ z₂) :
    IsProj Q z₁ z₂ :=
  ⟨h.2.1, fun y hy => h.2.2 z₁ h.1 y hy⟩

/-- The distance vector (2.2). -/
theorem distance_vector_aux {P Q : Set E} (hP : Convex ℝ P) (hQ : Convex ℝ Q) {z₁ z₂ : E}
    (h : IsMinPair P Q z₁ z₂) : ∀ x ∈ P, ∀ y ∈ Q, ‖z₁ - z₂‖ ^ 2 ≤ ⟪x - y, z₁ - z₂⟫_ℝ := by
  intro x hx y hy
  have h1 := h.proj_left.inner_le hP x hx
  have h2 := h.proj_right.inner_le hQ y hy
  have e : x - y = (x - z₁) + (z₁ - z₂) + (z₂ - y) := by abel
  rw [e, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq]
  have e1 : ⟪x - z₁, z₁ - z₂⟫_ℝ = -⟪z₂ - z₁, x - z₁⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  have e2 : ⟪z₂ - y, z₁ - z₂⟫_ℝ = -⟪z₁ - z₂, y - z₂⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [e1, e2]
  linarith

theorem min_pair_unique {P Q : Set E} (hP : Convex ℝ P) (hQ : Convex ℝ Q) {z₁ z₂ w₁ w₂ : E}
    (hz : IsMinPair P Q z₁ z₂) (hw : IsMinPair P Q w₁ w₂) : w₁ - w₂ = z₁ - z₂ := by
  have h1 := distance_vector_aux hP hQ hz w₁ hw.1 w₂ hw.2.1
  have h2 : ‖w₁ - w₂‖ = ‖z₁ - z₂‖ :=
    le_antisymm (hw.2.2 z₁ hz.1 z₂ hz.2.1) (hz.2.2 w₁ hw.1 w₂ hw.2.1)
  have h3 : ‖(w₁ - w₂) - (z₁ - z₂)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, h2]
    linarith
  have h4 : ‖(w₁ - w₂) - (z₁ - z₂)‖ = 0 := by
    have := norm_nonneg ((w₁ - w₂) - (z₁ - z₂))
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

section Run

variable {P Q : Set E} (hP : Convex ℝ P) (hQ : Convex ℝ Q) {x y : ℕ → E}
  (hrun : IsPOCSRun P Q x y)
include hP hQ hrun

/-- The two half-step estimates (2.5) for a pair of minimal distance. -/
theorem pocs_half_steps {z₁ z₂ : E} (hz : IsMinPair P Q z₁ z₂) (t : ℕ) :
    ‖y t - x (t + 1) - (z₂ - z₁)‖ ^ 2 ≤ ‖y t - z₂‖ ^ 2 - ‖x (t + 1) - z₁‖ ^ 2 ∧
    ‖x (t + 1) - y (t + 1) + (z₂ - z₁)‖ ^ 2 ≤ ‖x (t + 1) - z₁‖ ^ 2 - ‖y (t + 1) - z₂‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := hrun t
  have a := proj_ineq hP h1 hz.proj_left
  have b := proj_ineq hQ h2 hz.proj_right
  have ea : y t - x (t + 1) - (z₂ - z₁) = (y t - x (t + 1)) - (z₂ - z₁) := rfl
  have eb : x (t + 1) - y (t + 1) + (z₂ - z₁) = (x (t + 1) - y (t + 1)) - (z₁ - z₂) := by abel
  constructor
  · rw [ea]
    linarith
  · rw [eb]
    linarith

theorem pocs_rate_aux {z₁ z₂ : E} (hz : IsMinPair P Q z₁ z₂) (T : ℕ) :
    ∑ t ∈ Finset.range T, (‖y t - x (t + 1) - (z₂ - z₁)‖ ^ 2 +
      ‖x (t + 1) - y (t + 1) + (z₂ - z₁)‖ ^ 2) ≤ ‖y 0 - z₂‖ ^ 2 := by
  have key : ∀ T : ℕ, ∑ t ∈ Finset.range T, (‖y t - x (t + 1) - (z₂ - z₁)‖ ^ 2 +
      ‖x (t + 1) - y (t + 1) + (z₂ - z₁)‖ ^ 2) ≤ ‖y 0 - z₂‖ ^ 2 - ‖y T - z₂‖ ^ 2 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨a, b⟩ := pocs_half_steps hP hQ hrun hz T
      linarith
  have := key T
  have := sq_nonneg ‖y T - z₂‖
  linarith

theorem pocs_intersect_aux {z : E} (hzP : z ∈ P) (hzQ : z ∈ Q) (T : ℕ) (hT : 1 ≤ T) :
    ‖x T - y T‖ ^ 2 ≤ ‖y 0 - z‖ ^ 2 / T := by
  have hz : IsMinPair P Q z z := ⟨hzP, hzQ, fun _ _ _ _ => by simp⟩
  have hsum := pocs_rate_aux hP hQ hrun hz T
  simp only [sub_self, sub_zero, add_zero] at hsum
  -- the distances `‖x_s - y_s‖` decrease from `s = 1` on
  have hmono : ∀ s, 1 ≤ s → ‖x (s + 1) - y (s + 1)‖ ≤ ‖x s - y s‖ := by
    intro s hs
    obtain ⟨h1, h2⟩ := hrun s
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hxs : x (s' + 1) ∈ P := (hrun s').1.1
    have hys : y (s' + 1) ∈ Q := (hrun s').2.1
    calc ‖x (s' + 1 + 1) - y (s' + 1 + 1)‖ ≤ ‖x (s' + 1 + 1) - y (s' + 1)‖ := h2.2 _ hys
      _ = ‖y (s' + 1) - x (s' + 1 + 1)‖ := norm_sub_rev _ _
      _ ≤ ‖y (s' + 1) - x (s' + 1)‖ := h1.2 _ hxs
      _ = ‖x (s' + 1) - y (s' + 1)‖ := norm_sub_rev _ _
  have hmono'' : ∀ n s, 1 ≤ s → ‖x (s + n) - y (s + n)‖ ≤ ‖x s - y s‖ := by
    intro n
    induction n with
    | zero => intro s _; exact le_rfl
    | succ n ih =>
      intro s hs
      exact (hmono (s + n) (by omega)).trans (ih s hs)
  have hmono' : ∀ s, 1 ≤ s → s ≤ T → ‖x T - y T‖ ≤ ‖x s - y s‖ := by
    intro s hs hsT
    have := hmono'' (T - s) s hs
    rwa [show s + (T - s) = T by omega] at this
  have hterm : ∀ t ∈ Finset.range T, ‖x T - y T‖ ^ 2 ≤
      ‖y t - x (t + 1)‖ ^ 2 + ‖x (t + 1) - y (t + 1)‖ ^ 2 := by
    intro t ht
    have ht' : t + 1 ≤ T := Finset.mem_range.mp ht
    have h := hmono' (t + 1) (by omega) ht'
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    have := sq_nonneg ‖y t - x (t + 1)‖
    linarith
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have := Finset.card_nsmul_le_sum (Finset.range T) _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at this
  rw [le_div_iff₀ hT0]
  linarith

end Run

/-- Convergence of alternating projections for compact convex sets. -/
theorem pocs_convergence_aux {P Q : Set E} (hPc : IsCompact P) (hQc : IsCompact Q)
    (hP : Convex ℝ P) (hQ : Convex ℝ Q) {x y : ℕ → E} (hrun : IsPOCSRun P Q x y) :
    ∃ xl yl : E, IsMinPair P Q xl yl ∧ Tendsto x atTop (𝓝 xl) ∧ Tendsto y atTop (𝓝 yl) := by
  have hxP : ∀ t, x (t + 1) ∈ P := fun t => (hrun t).1.1
  have hyQ : ∀ t, y (t + 1) ∈ Q := fun t => (hrun t).2.1
  -- a pair of minimal distance
  obtain ⟨⟨z₁, z₂⟩, hzm, hmin⟩ := (hPc.prod hQc).exists_isMinOn
    ⟨(x 1, y 1), Set.mk_mem_prod (hxP 0) (hyQ 0)⟩
    ((continuous_fst.sub continuous_snd).norm.continuousOn)
  have hz : IsMinPair P Q z₁ z₂ := ⟨hzm.1, hzm.2, fun p hp q hq =>
    hmin (Set.mk_mem_prod hp hq)⟩
  set d := z₂ - z₁ with hd
  -- the summands tend to zero
  have hsum := pocs_rate_aux hP hQ hrun hz
  have hsm : Summable (fun t => ‖y t - x (t + 1) - d‖ ^ 2 + ‖x (t + 1) - y (t + 1) + d‖ ^ 2) :=
    summable_of_sum_range_le (fun t => by positivity) hsum
  have h0 := hsm.tendsto_atTop_zero
  have hA : Tendsto (fun t => y t - x (t + 1) - d) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun t => ‖y t - x (t + 1) - d‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun t => sq_nonneg _) (fun t => by
        have := sq_nonneg ‖x (t + 1) - y (t + 1) + d‖
        linarith) h0
    have h' := this.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h'
  -- a limit point of `y`
  obtain ⟨yl, hyl, φ, hφ, hlim⟩ := hQc.tendsto_subseq hyQ
  set xl := yl - d with hxl
  have hxlim : Tendsto (fun k => x (φ k + 1 + 1)) atTop (𝓝 xl) := by
    have h1 := (hlim.sub (hA.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))).sub_const d
    rw [sub_zero] at h1
    refine h1.congr (fun k => ?_)
    simp only [Function.comp_apply]
    abel
  have hxlP : xl ∈ P :=
    hPc.isClosed.mem_of_tendsto hxlim (Eventually.of_forall fun k => hxP _)
  have hpair : IsMinPair P Q xl yl := by
    refine ⟨hxlP, hyl, fun p hp q hq => ?_⟩
    have : xl - yl = -d := by rw [hxl]; abel
    rw [this, norm_neg, hd, norm_sub_rev]
    exact hz.2.2 p hp q hq
  have hd' : yl - xl = d := by rw [hxl]; abel
  -- Fejér monotonicity with respect to `(xl, yl)`
  have hfe : ∀ t, ‖x (t + 1) - xl‖ ≤ ‖y t - yl‖ ∧ ‖y (t + 1) - yl‖ ≤ ‖x (t + 1) - xl‖ := by
    intro t
    obtain ⟨a, b⟩ := pocs_half_steps hP hQ hrun hpair t
    constructor
    · have := sq_nonneg ‖y t - x (t + 1) - (yl - xl)‖
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    · have := sq_nonneg ‖x (t + 1) - y (t + 1) + (yl - xl)‖
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hanti : Antitone (fun t => ‖y t - yl‖) :=
    antitone_nat_of_succ_le fun t => (hfe t).2.trans (hfe t).1
  have hbdd : BddBelow (Set.range (fun t => ‖y t - yl‖)) :=
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg _⟩
  have hinf := tendsto_atTop_ciInf hanti hbdd
  have hsub : Tendsto (fun k => ‖y (φ k + 1) - yl‖) atTop (𝓝 0) := by
    have := (hlim.sub_const yl).norm
    simpa using this
  have hL : (⨅ t, ‖y t - yl‖) = 0 :=
    tendsto_nhds_unique (hinf.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)) hsub
  rw [hL] at hinf
  have hy : Tendsto y atTop (𝓝 yl) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hinf
  have hx : Tendsto x atTop (𝓝 xl) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun t => norm_nonneg _) (fun t => (hfe t).1) hinf
  exact ⟨xl, yl, hpair, hx, hy⟩

end Lemmata.AltLinMin

module

public import Lemmata.FWStrongConvexLB.Bounds

@[expose] public section

/-!
# The lower bound (Theorem 6 and Corollary 16)

Starting from `(ε, 1 - 4ε/3 + 2ε²)`, the backward iterates stay on the stable trajectory
`s = 1 - 4r/3 + c r²`, `c ∈ [1, 5/2]`, as long as `r ≤ 1/10` (Lemma 15). Along it
`1/r_k ≤ 1/r_{k+1} + 8/3`, the residuals grow at least by `ε²` per step, and the first iterate
above `1/10` has `s ≥ 5/9`, so the last one below has `r ≥ 1/18`. The forward dynamics retrace the
backward iterates (Lemma 12), and Frank–Wolfe from the reconstructed point (Lemma 9) follows them
(Proposition 4).
-/

namespace Lemmata.FWStrongConvexLB

open scoped InnerProductSpace
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe

/-- The points of the stable trajectory. -/
def OnTraj (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ ∃ c : ℝ, 1 ≤ c ∧ c ≤ 5 / 2 ∧ z.2 = 1 - 4 / 3 * z.1 + c * z.1 ^ 2

theorem ontraj_mem {z : ℝ × ℝ} (h : OnTraj z) (h1 : z.1 ≤ 1 / 10) : z ∈ domMt := by
  obtain ⟨hr, c, hc1, hc2, hs⟩ := h
  obtain ⟨r, s⟩ := z
  simp only at hr h1 hs
  rw [hs]
  exact stab_mem hr h1 hc1 hc2

theorem ontraj_s_ge {z : ℝ × ℝ} (h : OnTraj z) : 5 / 9 ≤ z.2 := by
  obtain ⟨-, c, hc1, -, hs⟩ := h
  rw [hs]
  nlinarith [sq_nonneg (z.1 - 2 / 3), mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg z.1)]

theorem ontraj_step {z : ℝ × ℝ} (h : OnTraj z) (h1 : z.1 ≤ 1 / 10) : OnTraj (bwdMap z) := by
  have hmem := ontraj_mem h h1
  obtain ⟨hr, c, hc1, hc2, hs⟩ := h
  obtain ⟨r, s⟩ := z
  simp only at hr h1 hs
  subst hs
  obtain ⟨c', hc1', hc2', heq⟩ := Proof.stable_invariant r c hr h1 hc1 hc2
  have hpos := xy_pos hmem
  refine ⟨div_pos hr (by linarith), c', hc1', hc2', heq⟩

/-- The product of the backward step is the old residual. -/
theorem bwd_prod {z : ℝ × ℝ} (h : z ∈ domMt) : (bwdMap z).1 * (bwdMap z).2 = z.1 := by
  obtain ⟨r, s⟩ := z
  have hpos := xy_pos h
  show r / (bwdX r s + bwdY r s) * (bwdX r s + bwdY r s) = r
  field_simp

theorem ontraj_recip {z : ℝ × ℝ} (h : OnTraj z) (h1 : z.1 ≤ 1 / 10) :
    1 / z.1 ≤ 1 / (bwdMap z).1 + 8 / 3 := by
  have hmem := ontraj_mem h h1
  have hnext := ontraj_step h h1
  have hprod := bwd_prod hmem
  obtain ⟨hr', c', hc1', -, hs'⟩ := hnext
  have hr'le : (bwdMap z).1 ≤ 3 / 10 := by
    obtain ⟨r, s⟩ := z
    have hxy := xy_pos hmem
    show r / (bwdX r s + bwdY r s) ≤ 3 / 10
    simp only at h1
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  set r' := (bwdMap z).1
  set s' := (bwdMap z).2
  have hs'ge : 1 - 4 / 3 * r' ≤ s' := by rw [hs']; nlinarith [sq_nonneg r']
  rw [← hprod]
  have h3 : 0 < 1 - 4 / 3 * r' := by linarith
  have hs'pos : 0 < s' := lt_of_lt_of_le h3 hs'ge
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ (1 / r' + 8 / 3) * (r' * (1 - 4 / 3 * r')) := by
    field_simp
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs'ge (by positivity : (0 : ℝ) ≤ (1 / r' + 8 / 3) * r')]

/-- The backward iterates from `(ε, 1 - 4ε/3 + 2ε²)`. -/
noncomputable def bseq (ε : ℝ) (k : ℕ) : ℝ × ℝ :=
  bwdMap^[k] (ε, 1 - 4 / 3 * ε + 2 * ε ^ 2)

theorem bseq_succ (ε : ℝ) (k : ℕ) : bseq ε (k + 1) = bwdMap (bseq ε k) := by
  unfold bseq; rw [Function.iterate_succ_apply']

theorem bseq_ontraj {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : ∀ j < k, (bseq ε j).1 ≤ 1 / 10) :
    OnTraj (bseq ε k) := by
  induction k with
  | zero => exact ⟨hε, 2, by norm_num, by norm_num, rfl⟩
  | succ k ih =>
    rw [bseq_succ]
    exact ontraj_step (ih fun j hj => hk j (by omega)) (hk k (by omega))

/-- The backward iterates eventually exceed `1/10`. -/
theorem bseq_exceeds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) : ∃ N, 1 / 10 < (bseq ε N).1 := by
  by_contra hcon
  push Not at hcon
  have hon : ∀ k, OnTraj (bseq ε k) := fun k => bseq_ontraj hε k fun j _ => hcon j
  -- growth by at least `ε²` per step
  have hgrow : ∀ k, ε + k * ε ^ 2 ≤ (bseq ε k).1 := by
    intro k
    induction k with
    | zero => simp [bseq]
    | succ k ih =>
      have hmem := ontraj_mem (hon k) (hcon k)
      have hprod := bwd_prod hmem
      rw [← bseq_succ] at hprod
      obtain ⟨hr', c', hc1', hc2', hs'⟩ := hon (k + 1)
      have hle := hcon (k + 1)
      set r' := (bseq ε (k + 1)).1
      have hs'le : (bseq ε (k + 1)).2 ≤ 1 - r' := by rw [hs']; nlinarith
      have hrk : (bseq ε k).1 ≤ r' * (1 - r') := by
        rw [← hprod]; exact mul_le_mul_of_nonneg_left hs'le hr'.le
      have hr'ε : ε ≤ r' := by
        have : (bseq ε k).1 ≤ r' := by nlinarith
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k) (sq_nonneg ε)]
      push_cast
      nlinarith [mul_le_mul hr'ε hr'ε hε.le hr'.le]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  have h1 := hgrow N
  have h2 := hcon N
  have : 1 ≤ N * ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hN; linarith
  linarith

open Classical in
/-- The backward orbit for horizon `T`: the iterates up to an index `K ≥ T` stay on the stable
trajectory below `1/10`, and the last one has `r_K ≥ 1/18`. -/
theorem orbit_exists (T : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ, T ≤ K ∧
    (∀ k ≤ K, OnTraj (bseq ε k) ∧ (bseq ε k).1 ≤ 1 / 10) ∧ 1 / 18 ≤ (bseq ε K).1 := by
  set ε : ℝ := 1 / (11 + 3 * T) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 10 := by
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hex := bseq_exceeds hε hε1
  set N := Nat.find hex with hNdef
  have hN : 1 / 10 < (bseq ε N).1 := Nat.find_spec hex
  have hbelow : ∀ j < N, (bseq ε j).1 ≤ 1 / 10 := fun j hj => not_lt.1 (Nat.find_min hex hj)
  have hon : ∀ k ≤ N, OnTraj (bseq ε k) := fun k hk =>
    bseq_ontraj hε k fun j hj => hbelow j (by omega)
  have hN0 : N ≠ 0 := by
    intro h0
    have : (bseq ε 0).1 = ε := rfl
    rw [h0, this] at hN
    linarith
  have hrec : ∀ k < N, 1 / (bseq ε k).1 ≤ 1 / (bseq ε (k + 1)).1 + 8 / 3 := by
    intro k hk
    rw [bseq_succ]
    exact ontraj_recip (hon k hk.le) (hbelow k hk)
  -- the horizon: `T < N`
  have hTN : T < N := by
    by_contra hcon
    push Not at hcon
    have hinv : ∀ k ≤ N, (11 + 3 * T : ℝ) - 3 * k ≤ 1 / (bseq ε k).1 := by
      intro k hk
      induction k with
      | zero => simp [bseq, hεdef]
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hrec k (by omega)
        push_cast
        linarith
    have hpos : 0 < (bseq ε N).1 := (hon N le_rfl).1
    have h3 := hinv N le_rfl
    rw [le_div_iff₀ hpos] at h3
    have hNT : (N : ℝ) ≤ T := by exact_mod_cast hcon
    nlinarith
  refine ⟨ε, hε, N - 1, by omega, fun k hk => ⟨hon k (by omega), hbelow k (by omega)⟩, ?_⟩
  have hKN : N - 1 + 1 = N := by omega
  have hprod := bwd_prod (ontraj_mem (hon (N - 1) (by omega)) (hbelow (N - 1) (by omega)))
  rw [← bseq_succ, hKN] at hprod
  have hs := ontraj_s_ge (hon N le_rfl)
  rw [← hprod]
  nlinarith

/-- One forward step undoes one backward step along the orbit. -/
theorem fwd_bseq {ε : ℝ} {k : ℕ} (hon : OnTraj (bseq ε k)) (hle : (bseq ε k).1 ≤ 1 / 10) :
    fwdMap (bseq ε (k + 1)) = bseq ε k := by
  rw [bseq_succ]
  exact (Proof.backward_inverse _ (ontraj_mem hon hle)).2

namespace Proof

theorem lower_bound : LowerBound := by
  intro E _ _ p q hp hq hpq T
  obtain ⟨ε, hε, K, hTK, hon, hr0⟩ := orbit_exists T
  have hrec : ∀ k < K, 1 / (bseq ε k).1 ≤ 1 / (bseq ε (k + 1)).1 + 8 / 3 := by
    intro k hk
    rw [bseq_succ]
    exact ontraj_recip (hon k hk.le).1 (hon k hk.le).2
  have hKon := (hon K le_rfl).1
  have hdomM : bseq ε K ∈ domM := by
    obtain ⟨h1, h2, h3, h4⟩ := ontraj_mem hKon (hon K le_rfl).2
    exact Or.inl ⟨h1, by linarith, h3, h4⟩
  obtain ⟨x0, hx0, hx0r, hx0s⟩ := reconstruction p q hp hq hpq _ hdomM
  refine ⟨x0, hx0, hx0r ▸ hr0, fun x v γ hrun h0 t ht => ?_⟩
  -- the run retraces the backward iterates
  have hretrace : ∀ t ≤ K, ‖x t - p‖ = (bseq ε (K - t)).1 ∧
      ‖x (t + 1) - p‖ = (bseq ε (K - t)).2 * (bseq ε (K - t)).1 := by
    intro t ht
    induction t with
    | zero =>
      rw [Nat.sub_zero, h0, hx0r]
      exact ⟨rfl, hx0s x v γ hrun h0⟩
    | succ t ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hk : K - t = (K - (t + 1)) + 1 := by omega
      set k := K - (t + 1)
      have honk := (hon k (by omega)).1
      have hinv := fwd_bseq honk (hon k (by omega)).2
      rw [← hk] at hinv
      have hon' := (hon (K - t) (by omega)).1
      have hrpos : 0 < (bseq ε (K - t)).1 := hon'.1
      have hspos : 0 < (bseq ε (K - t)).2 := by linarith [ontraj_s_ge hon']
      have hxt : x t ≠ p := by
        intro he; rw [he, sub_self, norm_zero] at h1; linarith
      have hxt1 : x (t + 1) ≠ p := by
        intro he; rw [he, sub_self, norm_zero] at h2; nlinarith
      have hfwd := Proof.forward_dynamics p x v γ t hp hrun hxt hxt1
      have hst : ‖x (t + 1) - p‖ / ‖x t - p‖ = (bseq ε (K - t)).2 := by
        rw [h2, h1]; field_simp
      rw [hst, h1, Prod.mk.eta, hinv] at hfwd
      have e1 := (Prod.ext_iff.1 hfwd).1
      have e2 := (Prod.ext_iff.1 hfwd).2
      simp only at e1 e2
      have hr1 : ‖x (t + 1) - p‖ = (bseq ε k).1 := e1.symm
      refine ⟨hr1, ?_⟩
      have hr1pos : 0 < ‖x (t + 1) - p‖ := hr1 ▸ honk.1
      rw [e2, ← e1]
      rw [div_mul_cancel₀ _ honk.1.ne']
  -- telescoping the reciprocals
  have htel : ∀ j ≤ K, 1 / (bseq ε (K - j)).1 ≤ 1 / (bseq ε K).1 + 8 / 3 * j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hrec (K - (j + 1)) (by omega)
      rw [show K - (j + 1) + 1 = K - j by omega] at h2
      push_cast
      linarith
  have htK : t ≤ K := by omega
  obtain ⟨hrt, -⟩ := hretrace t htK
  have hr0' : ‖x0 - p‖ = (bseq ε K).1 := hx0r
  have hupos : 0 < (bseq ε (K - t)).1 := (hon (K - t) (by omega)).1.1
  have hKpos : 0 < (bseq ε K).1 := hKon.1
  have hmain : ‖x0 - p‖ / (1 + 8 / 3 * ‖x0 - p‖ * t) ≤ ‖x t - p‖ := by
    rw [hr0', hrt, div_le_iff₀ (by positivity)]
    have h1 := htel t htK
    rw [div_add' _ _ _ hKpos.ne', div_le_div_iff₀ hupos hKpos] at h1
    nlinarith
  refine ⟨hmain, ?_⟩
  -- the primal gap
  unfold ballObj
  rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
  have hmono : 3 / (54 + 8 * (t : ℝ)) ≤ ‖x0 - p‖ / (1 + 8 / 3 * ‖x0 - p‖ * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 / 18 : ℝ) ≤ ‖x0 - p‖ := hr0' ▸ hr0
    nlinarith
  have h3 : 0 ≤ 3 / (54 + 8 * (t : ℝ)) := by positivity
  calc 9 / (54 + 8 * (t : ℝ)) ^ 2 = (3 / (54 + 8 * (t : ℝ))) ^ 2 := by rw [div_pow]; norm_num
    _ ≤ ‖x t - p‖ ^ 2 := pow_le_pow_left₀ h3 (hmono.trans hmain) 2

end Proof

/-! ### General constants -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fderiv_scaledObj (μ R : ℝ) (p x h : E) :
    fderiv ℝ (fun y : E => μ / 2 * ‖y - R • p‖ ^ 2) x h = μ * ⟪x - R • p, h⟫_ℝ := by
  have hd : HasFDerivAt (fun y : E => ‖y - R • p‖ ^ 2)
      (2 • (innerSL ℝ (x - R • p)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).sub_const (R • p)).norm_sq
  rw [(hd.const_mul (μ / 2)).fderiv]
  simp
  rw [inner_sub_left, real_inner_smul_left]
  ring

theorem inv_smul_sub {R : ℝ} (hR : R ≠ 0) (p y : E) : R⁻¹ • y - p = R⁻¹ • (y - R • p) := by
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hR, one_smul]

theorem ballObj_inv_smul {R : ℝ} (hR : 0 < R) (p y : E) :
    ballObj p (R⁻¹ • y) = R⁻¹ ^ 2 * ‖y - R • p‖ ^ 2 := by
  unfold ballObj
  rw [inv_smul_sub hR.ne', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), mul_pow]

/-- Rescaling a run on the ball of radius `R` for `μ/2 ‖y - R p‖²` gives a run on the unit ball
for `‖y - p‖²`. -/
theorem scaled_run {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) {p : E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (hrun : IsELSRun (Metric.closedBall (0 : E) R) (fun y => μ / 2 * ‖y - R • p‖ ^ 2) x v γ) :
    IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) (fun t => R⁻¹ • x t)
      (fun t => R⁻¹ • v t) γ := by
  have hmem : ∀ y ∈ Metric.closedBall (0 : E) R, R⁻¹ • y ∈ Metric.closedBall (0 : E) 1 := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    rw [inv_mul_le_iff₀ hR]; linarith
  obtain ⟨⟨hx0, hstep⟩, hls⟩ := hrun
  refine ⟨⟨hmem _ hx0, fun t => ?_⟩, fun t s hs => ?_⟩
  · obtain ⟨hv, hmin, hγ, hx⟩ := hstep t
    refine ⟨hmem _ hv, fun z hz => ?_, hγ, ?_⟩
    · have hRz : R • z ∈ Metric.closedBall (0 : E) R := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        nlinarith [norm_nonneg z]
      have h1 := hmin _ hRz
      rw [fderiv_scaledObj, fderiv_scaledObj] at h1
      rw [fderiv_ballObj, fderiv_ballObj, inv_smul_sub hR.ne']
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_smul_right] at h1
      have h2 : ⟪x t - R • p, v t⟫_ℝ ≤ R * ⟪x t - R • p, z⟫_ℝ := le_of_mul_le_mul_left h1 hμ
      have hRi : 0 < R⁻¹ := inv_pos.2 hR
      have h3 : R⁻¹ * (R⁻¹ * ⟪x t - R • p, v t⟫_ℝ) ≤ R⁻¹ * (R⁻¹ * (R * ⟪x t - R • p, z⟫_ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hRi.le) hRi.le
      rw [← mul_assoc R⁻¹ R, inv_mul_cancel₀ hR.ne', one_mul] at h3
      linarith
    · simp only
      rw [hx]
      module
  · have h1 := hls t s hs
    have e : ∀ a : ℝ, R⁻¹ • x t + a • (R⁻¹ • v t - R⁻¹ • x t) = R⁻¹ • (x t + a • (v t - x t)) := by
      intro a; module
    simp only
    rw [e, e, ballObj_inv_smul hR, ballObj_inv_smul hR]
    have hc : 0 < R⁻¹ ^ 2 * (2 / μ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have e2 : ∀ w : E, R⁻¹ ^ 2 * (2 / μ) * (μ / 2 * ‖w‖ ^ 2) = R⁻¹ ^ 2 * ‖w‖ ^ 2 := by
      intro w; field_simp
    rw [e2, e2] at h2
    exact h2

end Scaling

namespace Proof

theorem lower_bound_scaled : LowerBoundScaled := by
  intro E _ _ p q μ D hp hq hpq hμ hD T
  set R := D / 2 with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨y0, hy0, -, hy⟩ := lower_bound p q hp hq hpq T
  refine ⟨R • y0, ?_, fun x v γ hrun h0 t ht => ?_⟩
  · rw [mem_closedBall_zero_iff] at hy0 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith [norm_nonneg y0]
  have hrun' := scaled_run hμ hR hrun
  have h0' : (fun t => R⁻¹ • x t) 0 = y0 := by
    simp only [h0, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  obtain ⟨-, hgap⟩ := hy _ _ _ hrun' h0' t ht
  rw [ballObj_inv_smul hR, ballObj, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at hgap
  have hR2 : R ^ 2 * R⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
  have h2 := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ μ / 2 * R ^ 2)
  calc μ * D ^ 2 / 8 * (9 / (54 + 8 * (t : ℝ)) ^ 2)
      = μ / 2 * R ^ 2 * (9 / (54 + 8 * (t : ℝ)) ^ 2) := by rw [hRdef]; ring
    _ ≤ μ / 2 * R ^ 2 * (R⁻¹ ^ 2 * ‖x t - R • p‖ ^ 2) := h2
    _ = μ / 2 * ‖x t - (D / 2) • p‖ ^ 2 := by
      rw [← hRdef]
      calc μ / 2 * R ^ 2 * (R⁻¹ ^ 2 * ‖x t - R • p‖ ^ 2)
          = μ / 2 * (R ^ 2 * R⁻¹ ^ 2) * ‖x t - R • p‖ ^ 2 := by ring
        _ = μ / 2 * ‖x t - R • p‖ ^ 2 := by rw [hR2, mul_one]

theorem monotone_contraction : MonotoneContraction := by
  intro T
  obtain ⟨ε, hε, K, hTK, hon, -⟩ := orbit_exists T
  have hKon := (hon K le_rfl).1
  refine ⟨bseq ε K, ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ontraj_mem hKon (hon K le_rfl).2
    exact Or.inl ⟨h1, by linarith, h3, h4⟩
  -- the forward orbit retraces the backward iterates
  have horbit : ∀ j ≤ K, fwdMap^[j] (bseq ε K) = bseq ε (K - j) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hk : K - j = (K - (j + 1)) + 1 := by omega
      rw [hk]
      exact fwd_bseq (hon _ (by omega)).1 (hon _ (by omega)).2
  rw [horbit t (by omega), horbit (t + 1) (by omega)]
  have hk : K - t = (K - (t + 1)) + 1 := by omega
  rw [hk, bseq_succ]
  set z := bseq ε (K - (t + 1))
  have honz : OnTraj z := (hon _ (by omega)).1
  have hlez : z.1 ≤ 1 / 10 := (hon _ (by omega)).2
  have hmem := ontraj_mem honz hlez
  obtain ⟨hr, c, hc1, hc2, hs⟩ := honz
  have hs1 : z.2 < 1 := by rw [hs]; nlinarith
  have hcond := (monotone_condition z hmem hs1).2
  show bwdX z.1 z.2 + bwdY z.1 z.2 ≤ z.2
  apply hcond
  have hid : (1 + z.2) * z.1 * (2 * z.2 + z.1) - (1 - z.2) * (2 * z.2 + 1) =
      z.1 ^ 2 * ((3 * c - 22 / 9) + (20 / 9 + 2 * c / 3) * z.1 +
        (2 * c ^ 2 - 13 * c / 3) * z.1 ^ 2 + 2 * c ^ 2 * z.1 ^ 3) := by
    rw [hs]; ring
  have hq : -169 / 72 ≤ 2 * c ^ 2 - 13 * c / 3 := by nlinarith [sq_nonneg (c - 13 / 12)]
  have hr2 : z.1 ^ 2 ≤ 1 / 100 := by nlinarith
  have hpos : 0 ≤ (3 * c - 22 / 9) + (20 / 9 + 2 * c / 3) * z.1 +
      (2 * c ^ 2 - 13 * c / 3) * z.1 ^ 2 + 2 * c ^ 2 * z.1 ^ 3 := by
    have t1 : 0 ≤ (20 / 9 + 2 * c / 3) * z.1 := mul_nonneg (by linarith) hr.le
    have t2 := mul_le_mul_of_nonneg_left hq (sq_nonneg z.1)
    have t3 : 0 ≤ 2 * c ^ 2 * z.1 ^ 3 := by positivity
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg z.1) hpos]

end Proof

end Lemmata.FWStrongConvexLB

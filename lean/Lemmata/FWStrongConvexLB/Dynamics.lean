module

public import Lemmata.FWStrongConvexLB.Step

@[expose] public section

/-!
# The dynamics of Frank–Wolfe on the ball

From the closed form of one exact step: Cauchy–Schwarz on `⟪x_{t+1} - p, p⟫` gives
`r_{t+1} ≤ r_t/(1 + r_t)` (Proposition 3); combining two steps eliminates the angle and gives the
forward dynamics (Proposition 4), from which the jump characterization follows (Proposition 5).
The forward dynamics preserve `M` by a perfect square (Lemma 8), and every point of `M` is
realized by a point of the ball with cosine `θ = -s²(1+r) - √((1-s²)(1-s²(1+r)²))` (Lemma 9).
-/

namespace Lemmata.FWStrongConvexLB

open scoped InnerProductSpace
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of Proposition 3. -/
theorem residual_step {p : E} {x v : ℕ → E} {γ : ℕ → ℝ} (hp : ‖p‖ = 1)
    (hrun : IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ) (t : ℕ) :
    ‖x (t + 1) - p‖ ≤ ‖x t - p‖ / (1 + ‖x t - p‖) := by
  by_cases hxt : x t = p
  · have hnext : x (t + 1) = x t + γ t • (v t - x t) := (hrun.1.2 t).2.2.2
    have h1 := hrun.2 t 0 ⟨le_rfl, zero_le_one⟩
    have h0 : ‖x (t + 1) - p‖ = 0 := by
      have h2 : ballObj p (x (t + 1)) ≤ 0 := by
        rw [hnext]; simpa [ballObj, hxt] using h1
      unfold ballObj at h2
      nlinarith [norm_nonneg (x (t + 1) - p)]
    rw [h0, hxt, sub_self, norm_zero]; simp
  · obtain ⟨-, -, -, -, h4⟩ := exact_step_aux hp hrun hxt
    have hr : 0 < ‖x t - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxt)
    have hcs : |⟪x (t + 1) - p, p⟫_ℝ| ≤ ‖x (t + 1) - p‖ := by
      have := abs_real_inner_le_norm (x (t + 1) - p) p
      rwa [hp, mul_one] at this
    rw [h4, neg_mul, abs_neg, abs_of_nonneg (by positivity)] at hcs
    rw [le_div_iff₀ (by positivity)]
    rcases (norm_nonneg (x (t + 1) - p)).lt_or_eq with hpos | h0
    · have h5 : (1 + ‖x t - p‖) / ‖x t - p‖ * ‖x (t + 1) - p‖ ≤ 1 := by
        have := hcs
        rw [sq, ← mul_assoc] at this
        exact le_of_mul_le_mul_right (by linarith) hpos
      rw [div_mul_eq_mul_div, div_le_one hr] at h5
      linarith
    · rw [← h0, zero_mul]; exact hr.le

theorem frac_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

namespace Proof

theorem residual_rate : ResidualRate := by
  intro E _ _ p x v γ hp hrun t
  have hrate : ∀ t : ℕ, ‖x t - p‖ ≤ ‖x 0 - p‖ / (1 + t * ‖x 0 - p‖) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h0 := norm_nonneg (x 0 - p)
      have hb : 0 ≤ ‖x 0 - p‖ / (1 + t * ‖x 0 - p‖) := by positivity
      calc ‖x (t + 1) - p‖ ≤ ‖x t - p‖ / (1 + ‖x t - p‖) := residual_step hp hrun t
        _ ≤ ‖x 0 - p‖ / (1 + t * ‖x 0 - p‖) / (1 + ‖x 0 - p‖ / (1 + t * ‖x 0 - p‖)) :=
          frac_mono (norm_nonneg _) ih
        _ = ‖x 0 - p‖ / (1 + ((t + 1 : ℕ) : ℝ) * ‖x 0 - p‖) := by
          push_cast
          have : 0 < 1 + t * ‖x 0 - p‖ := by positivity
          field_simp
          ring
  refine ⟨residual_step hp hrun t, ?_⟩
  unfold ballObj
  rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (hrate t) 2

end Proof

/-- Proposition 4 in squared form. -/
theorem forward_sq {p : E} {x v : ℕ → E} {γ : ℕ → ℝ} (hp : ‖p‖ = 1)
    (hrun : IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ) {t : ℕ} (hxt : x t ≠ p)
    (hxt1 : x (t + 1) ≠ p) :
    (‖x (t + 2) - p‖ / ‖x (t + 1) - p‖) ^ 2 =
      (1 - (1 + ‖x t - p‖) ^ 2 * (‖x (t + 1) - p‖ / ‖x t - p‖) ^ 2) /
      (2 - 2 * (‖x (t + 1) - p‖ / ‖x t - p‖) -
        (2 + ‖x t - p‖) * ‖x t - p‖ * (‖x (t + 1) - p‖ / ‖x t - p‖) ^ 2) := by
  obtain ⟨-, -, -, -, h4⟩ := exact_step_aux hp hrun hxt
  obtain ⟨-, hD1, -, h3', -⟩ := exact_step_aux hp hrun hxt1
  set r := ‖x t - p‖ with hrdef
  set r' := ‖x (t + 1) - p‖ with hr'def
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxt)
  have hr' : 0 < r' := norm_pos_iff.2 (sub_ne_zero.2 hxt1)
  have hθ' : ⟪x (t + 1) - p, p⟫_ℝ / r' = -(1 + r) * (r' / r) := by
    rw [h4]; field_simp
  rw [hθ'] at h3' hD1
  have e : x (t + 1 + 1) = x (t + 2) := rfl
  rw [e] at h3'
  rw [div_pow, h3']
  have hden : 2 - 2 * (r' / r) - (2 + r) * r * (r' / r) ^ 2 =
      (1 + r') ^ 2 + 2 * (1 + r') * (-(1 + r) * (r' / r)) + 1 := by
    field_simp; ring
  rw [hden]
  field_simp

namespace Proof

theorem forward_dynamics : ForwardDynamics := by
  intro E _ _ p x v γ t hp hrun hxt hxt1
  have hr : 0 < ‖x t - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxt)
  unfold fwdMap
  refine Prod.ext ?_ ?_
  · simp only; field_simp
  · simp only
    rw [← forward_sq hp hrun hxt hxt1]
    exact Real.sqrt_sq (by positivity)

end Proof

/-- The denominator of the forward dynamics on `s ≤ 1/(1+r)`. -/
theorem den_pos {r s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs : s ≤ 1 / (1 + r)) :
    r ^ 2 / (1 + r) ^ 2 ≤ 2 - 2 * s - (2 + r) * r * s ^ 2 := by
  have h1r : 0 < 1 + r := by linarith
  have hs' : s * (1 + r) ≤ 1 := by rwa [le_div_iff₀ h1r] at hs
  rw [div_le_iff₀ (by positivity)]
  set k := 1 - s * (1 + r) with hk
  have hk0 : 0 ≤ k := by linarith
  have hk1 : k ≤ 1 := by nlinarith
  have hsk : s = (1 - k) / (1 + r) := by rw [hk]; field_simp; ring
  have key : (2 - 2 * s - (2 + r) * r * s ^ 2) * (1 + r) ^ 2 - r ^ 2 =
      k * (2 + 6 * r + 2 * r ^ 2 - 2 * r * k - r ^ 2 * k) := by
    rw [hsk]; field_simp; ring
  have : 0 ≤ k * (2 + 6 * r + 2 * r ^ 2 - 2 * r * k - r ^ 2 * k) :=
    mul_nonneg hk0 (by nlinarith [mul_nonneg hr.le hk0, mul_nonneg (sq_nonneg r) hk0])
  linarith

namespace Proof

theorem jump_characterization : JumpCharacterization := by
  intro E _ _ p x v γ t hp hrun hxt hxt1 hjump
  have hr : 0 < ‖x t - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxt)
  have hr' : 0 < ‖x (t + 1) - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxt1)
  set r := ‖x t - p‖
  set s := ‖x (t + 1) - p‖ / r with hsdef
  set s' := ‖x (t + 2) - p‖ / ‖x (t + 1) - p‖ with hs'def
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / (1 + r) := by
    have := residual_step hp hrun t
    rw [hsdef, div_le_iff₀ hr]
    rw [le_div_iff₀ (by linarith)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have h1r : 0 < 1 + r := by linarith
  have hslt : s < 1 := by
    have : 1 / (1 + r) < 1 := by rw [div_lt_one h1r]; linarith
    linarith
  have hden := den_pos hr hs0.le hs1
  have hdenpos : 0 < 2 - 2 * s - (2 + r) * r * s ^ 2 := lt_of_lt_of_le (by positivity) hden
  have hsq := forward_sq hp hrun hxt hxt1
  rw [← hs'def, ← hsdef] at hsq
  have hs'0 : 0 ≤ s' := by positivity
  have h4 : 4 * (1 - (1 + r) ^ 2 * s ^ 2) < 2 - 2 * s - (2 + r) * r * s ^ 2 := by
    have : s' ^ 2 < 1 / 4 := by nlinarith
    rw [hsq, div_lt_iff₀ hdenpos] at this
    linarith
  have hkey : 1 < (1 + r) ^ 2 * s := by
    nlinarith [mul_pos hs0 hs0, mul_pos hs0 hr]
  refine ⟨?_, fun hsmall => ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · have h2 : (1 + r) ^ 2 < 2 := by
      have h3 : 1 + r < Real.sqrt 2 := by linarith
      have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have : 1 / 2 < s := by nlinarith
    linarith

theorem invariant_subspace : InvariantSubspace := by
  intro E _ _ p x v γ hrun t
  induction t with
  | zero => intro _; exact Submodule.subset_span (by simp)
  | succ t ih =>
    intro hne
    have hxt : x t ≠ p := hne t (Nat.lt_succ_self t)
    have hmem := ih fun k hk => hne k (Nat.lt_succ_of_lt hk)
    have hv : v t = ballLMO p (x t) :=
      (ballLMO_spec hxt).2.2 _ (hrun.2 t).1 (lmo_of_run hrun t)
    have hpmem : p ∈ Submodule.span ℝ ({p, x 0} : Set E) := Submodule.subset_span (by simp)
    rw [(hrun.2 t).2.2.2, hv]
    unfold ballLMO
    refine Submodule.add_mem _ hmem (Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ hmem))
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hmem hpmem))

/-- The run of Proposition 2. -/
noncomputable def twoStepX (p x0 : E) : ℕ → E
  | 0 => x0
  | 1 => (‖x0 - p‖ + 1)⁻¹ • p
  | _ + 2 => p

/-- The oracle answers of the run of Proposition 2. -/
noncomputable def twoStepV (p x0 : E) : ℕ → E
  | 0 => ballLMO p x0
  | _ + 1 => p

/-- The step sizes of the run of Proposition 2. -/
noncomputable def twoStepG (p x0 : E) : ℕ → ℝ
  | 0 => ‖x0 - p‖ / (‖x0 - p‖ + 1)
  | 1 => 1
  | _ + 2 => 0

theorem two_step_termination : TwoStepTermination := by
  intro E _ _ p x0 hp hx0 hne
  have hr : 0 < ‖x0 - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hpball : p ∈ Metric.closedBall (0 : E) 1 := (mem_ball_iff p).2 hp.le
  have h1 : ‖x0 - p‖ + 1 ≠ 0 := by linarith
  refine ⟨twoStepX p x0, twoStepV p x0, twoStepG p x0, ⟨hx0, fun t => ?_⟩, rfl, rfl⟩
  match t with
  | 0 =>
    refine ⟨(ballLMO_spec hne).1, fun y hy => ?_, ⟨by simp only [twoStepG]; positivity, ?_⟩, ?_⟩
    · simp only [twoStepX, twoStepV]
      rw [fderiv_ballObj, fderiv_ballObj]
      have := (ballLMO_spec hne).2.1 y hy
      linarith
    · simp only [twoStepG]; rw [div_le_one (by linarith)]; linarith
    · show (‖x0 - p‖ + 1)⁻¹ • p = x0 + (‖x0 - p‖ / (‖x0 - p‖ + 1)) •
        (-(‖x0 - p‖⁻¹ • (x0 - p)) - x0)
      have h2 : ‖x0 - p‖ ≠ 0 := hr.ne'
      match_scalars
      · field_simp
      · field_simp; ring
  | 1 =>
    refine ⟨hpball, fun y hy => ?_, ⟨zero_le_one, le_rfl⟩, ?_⟩
    · show fderiv ℝ (ballObj p) ((‖x0 - p‖ + 1)⁻¹ • p) p ≤
        fderiv ℝ (ballObj p) ((‖x0 - p‖ + 1)⁻¹ • p) y
      rw [fderiv_ballObj, fderiv_ballObj]
      have hx1p : (‖x0 - p‖ + 1)⁻¹ • p - p = -(‖x0 - p‖ / (‖x0 - p‖ + 1)) • p := by
        match_scalars; field_simp; ring
      rw [hx1p, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
      have hpy : ⟪p, y⟫_ℝ ≤ 1 := by
        have := real_inner_le_norm p y
        rw [hp, one_mul] at this
        exact this.trans ((mem_ball_iff y).1 hy)
      have : 0 ≤ ‖x0 - p‖ / (‖x0 - p‖ + 1) := by positivity
      nlinarith
    · show p = (‖x0 - p‖ + 1)⁻¹ • p + (1 : ℝ) • (p - (‖x0 - p‖ + 1)⁻¹ • p)
      rw [one_smul]; abel
  | n + 2 =>
    refine ⟨hpball, fun y _ => ?_, ⟨le_rfl, zero_le_one⟩, ?_⟩
    · show fderiv ℝ (ballObj p) p p ≤ fderiv ℝ (ballObj p) p y
      rw [fderiv_ballObj, fderiv_ballObj]; simp
    · show p = p + (0 : ℝ) • (p - p)
      simp

theorem forward_well_defined : ForwardWellDefined := by
  intro z hz
  obtain ⟨r, s⟩ := z
  simp only [domM, Set.mem_ofPred_eq] at hz
  have hrpos : 0 < r := by rcases hz with h | h <;> linarith [h.1]
  have hs0 : 0 ≤ s := by rcases hz with h | h <;> exact h.2.2.1
  have h1r : 0 < 1 + r := by linarith
  have hs : s ≤ 1 / (1 + r) := by
    rcases hz with h | h
    · exact h.2.2.2
    · have hsq : s ^ 2 ≤ (2 - r) / 4 := by
        have := h.2.2.2
        have h2r : 0 ≤ (2 - r) / 4 := by linarith [h.2.1]
        calc s ^ 2 ≤ Real.sqrt ((2 - r) / 4) ^ 2 := pow_le_pow_left₀ hs0 this 2
          _ = (2 - r) / 4 := Real.sq_sqrt h2r
      rw [le_div_iff₀ h1r]
      have hpoly : (2 - r) * (1 + r) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (r - 1)]
      have : (s * (1 + r)) ^ 2 ≤ 1 := by
        rw [mul_pow]
        calc s ^ 2 * (1 + r) ^ 2 ≤ (2 - r) / 4 * (1 + r) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ ≤ 1 := by linarith
      nlinarith [mul_nonneg hs0 h1r.le]
  have hs' : s * (1 + r) ≤ 1 := by rwa [le_div_iff₀ h1r] at hs
  have hden := den_pos hrpos hs0 hs
  have hdenpos : 0 < 2 - 2 * s - (2 + r) * r * s ^ 2 := lt_of_lt_of_le (by positivity) hden
  have hnum : 0 ≤ 1 - (1 + r) ^ 2 * s ^ 2 := by nlinarith [mul_nonneg hs0 h1r.le]
  refine ⟨hdenpos, div_nonneg hnum hdenpos.le, fun hspos => ?_⟩
  simp only [fwdMap, domM, Set.mem_ofPred_eq]
  left
  have hrs : r * s ≤ 1 := by
    rcases hz with h | h
    · nlinarith [h.2.1]
    · have hsq : s ^ 2 ≤ (2 - r) / 4 := by
        have h2r : 0 ≤ (2 - r) / 4 := by linarith [h.2.1]
        calc s ^ 2 ≤ Real.sqrt ((2 - r) / 4) ^ 2 := pow_le_pow_left₀ hs0 h.2.2.2 2
          _ = (2 - r) / 4 := Real.sq_sqrt h2r
      have : (r * s) ^ 2 ≤ 1 := by
        rw [mul_pow]
        calc r ^ 2 * s ^ 2 ≤ r ^ 2 * ((2 - r) / 4) := mul_le_mul_of_nonneg_left hsq (sq_nonneg r)
          _ ≤ 1 := by nlinarith [h.1, h.2.1, sq_nonneg (r - 4 / 3)]
      nlinarith [mul_nonneg hrpos.le hs0]
  refine ⟨mul_pos hrpos hspos, hrs, Real.sqrt_nonneg _, ?_⟩
  -- the perfect square
  have hps : (1 + r * s) ^ 2 * (1 - (1 + r) ^ 2 * s ^ 2) ≤ 2 - 2 * s - (2 + r) * r * s ^ 2 := by
    nlinarith [sq_nonneg (1 - (1 + r) * s * (1 + r * s))]
  have h1rs : 0 < 1 + r * s := by positivity
  rw [Real.sqrt_le_left]
  · rw [div_le_iff₀ hdenpos, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)]
    linarith
  · positivity

theorem reconstruction : Reconstruction := by
  intro E _ _ p q hp hq hpq z hz
  obtain ⟨r, s⟩ := z
  simp only [domM, Set.mem_ofPred_eq] at hz
  have hrpos : 0 < r := by rcases hz with h | h <;> linarith [h.1]
  have hr2 : r ≤ 2 := by rcases hz with h | h <;> linarith [h.2.1]
  have hs0 : 0 ≤ s := by rcases hz with h | h <;> exact h.2.2.1
  have h1r : 0 < 1 + r := by linarith
  -- `s ≤ 1/(1+r)` and `s² ≤ (2-r)/4` whenever `s²(1+r) < r/2`
  have hwd := forward_well_defined (r, s) (by simpa [domM] using hz)
  have hs1 : s * (1 + r) ≤ 1 := by
    rcases hz with h | h
    · rw [← le_div_iff₀ h1r]; exact h.2.2.2
    · have hsq : s ^ 2 ≤ (2 - r) / 4 := by
        have h2r : 0 ≤ (2 - r) / 4 := by linarith [h.2.1]
        calc s ^ 2 ≤ Real.sqrt ((2 - r) / 4) ^ 2 := pow_le_pow_left₀ hs0 h.2.2.2 2
          _ = (2 - r) / 4 := Real.sq_sqrt h2r
      have hpoly : (2 - r) * (1 + r) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (r - 1)]
      have : (s * (1 + r)) ^ 2 ≤ 1 := by
        rw [mul_pow]
        calc s ^ 2 * (1 + r) ^ 2 ≤ (2 - r) / 4 * (1 + r) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ ≤ 1 := by linarith
      nlinarith [mul_nonneg hs0 h1r.le]
  have hsle1 : s ≤ 1 := by nlinarith
  set Δ := (1 - s ^ 2) * (1 - s ^ 2 * (1 + r) ^ 2) with hΔ
  have hΔ0 : 0 ≤ Δ := mul_nonneg (by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hsle1)])
    (by nlinarith [mul_nonneg (mul_nonneg hs0 h1r.le) (sub_nonneg.2 hs1)])
  set w := Real.sqrt Δ with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hww : w ^ 2 = Δ := Real.sq_sqrt hΔ0
  set θ := -(s ^ 2 * (1 + r)) - w with hθ
  -- `θ ≥ -1`
  have hpa : 0 ≤ 1 - s ^ 2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hsle1)]
  have hpb : 0 ≤ 1 - s ^ 2 * (1 + r) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hs0 h1r.le) (sub_nonneg.2 hs1)]
  have hθ1 : -1 ≤ θ := by
    have ha : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpa
    have hb : Real.sqrt (1 - s ^ 2 * (1 + r) ^ 2) ^ 2 = 1 - s ^ 2 * (1 + r) ^ 2 :=
      Real.sq_sqrt hpb
    have hwab : w = Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - s ^ 2 * (1 + r) ^ 2) := by
      rw [hw, hΔ, Real.sqrt_mul hpa]
    have e1 : Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - s ^ 2 * (1 + r) ^ 2) ≤
        ((1 - s ^ 2) + (1 - s ^ 2 * (1 + r) ^ 2)) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (1 - s ^ 2) - Real.sqrt (1 - s ^ 2 * (1 + r) ^ 2))]
    have e2 : s ^ 2 * (1 + r) ≤ (s ^ 2 + s ^ 2 * (1 + r) ^ 2) / 2 := by
      nlinarith [sq_nonneg (s - s * (1 + r))]
    rw [hθ, hwab]
    linarith
  -- `θ ≤ -r/2`
  have hθ2 : θ ≤ -(r / 2) := by
    by_cases hc : r / 2 ≤ s ^ 2 * (1 + r)
    · rw [hθ]; linarith
    · push Not at hc
      have hsq : s ^ 2 ≤ (2 - r) / 4 := by
        rcases hz with h | h
        · have : r / (2 * (1 + r)) ≤ (2 - r) / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [h.2.1]
          have : s ^ 2 < r / (2 * (1 + r)) := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          linarith
        · have h2r : 0 ≤ (2 - r) / 4 := by linarith [h.2.1]
          calc s ^ 2 ≤ Real.sqrt ((2 - r) / 4) ^ 2 := pow_le_pow_left₀ hs0 h.2.2.2 2
            _ = (2 - r) / 4 := Real.sq_sqrt h2r
      have hid : Δ - (r / 2 - s ^ 2 * (1 + r)) ^ 2 = 1 - r ^ 2 / 4 - s ^ 2 * (2 + r) := by
        rw [hΔ]; ring
      have hfeas : (r / 2 - s ^ 2 * (1 + r)) ^ 2 ≤ w ^ 2 := by
        have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 2 + r)
        rw [hww]
        nlinarith
      have hpos : 0 ≤ r / 2 - s ^ 2 * (1 + r) := by linarith
      have : r / 2 - s ^ 2 * (1 + r) ≤ w := (pow_le_pow_iff_left₀ hpos hw0 two_ne_zero).1 hfeas
      rw [hθ]; linarith
  -- the root identity
  have hroot : s ^ 2 * ((1 + r) ^ 2 + 2 * (1 + r) * θ + 1) = 1 - θ ^ 2 := by
    rw [hθ, hΔ] at *
    linear_combination hww
  -- the point
  have hθsq : θ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ θ + 1) (by linarith : 0 ≤ 1 - θ)]
  set u : E := θ • p + Real.sqrt (1 - θ ^ 2) • q with hu
  have hun : ‖u‖ = 1 := by
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - θ ^ 2 by linarith)
    have : ‖u‖ ^ 2 = 1 := by
      rw [hu, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hpq, hp, hq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_one, mul_one, mul_zero, mul_zero, sq_abs, hs2]
      ring
    exact (pow_left_inj₀ (norm_nonneg u) zero_le_one two_ne_zero).1 (by rw [this, one_pow])
  have hup : ⟪u, p⟫_ℝ = θ := by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hp, real_inner_comm, hpq]; ring
  refine ⟨p + r • u, ?_, ?_, fun xs v γ hrun h0 => ?_⟩
  · rw [mem_ball_iff]
    have : ‖p + r • u‖ ^ 2 ≤ 1 := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_right, hp, hun, real_inner_comm, hup,
        Real.norm_eq_abs, abs_of_pos hrpos]
      nlinarith [mul_le_mul_of_nonneg_left hθ2 hrpos.le]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · rw [add_sub_cancel_left, norm_smul, hun, Real.norm_eq_abs, abs_of_pos hrpos, mul_one]
  · have hx0 : xs 0 ≠ p := by
      rw [h0]; intro h
      have : r • u = 0 := by rw [← add_sub_cancel_left p (r • u), h, sub_self]
      rw [smul_eq_zero] at this
      rcases this with h1 | h1
      · linarith
      · rw [h1, norm_zero] at hun; exact zero_ne_one hun
    obtain ⟨-, hD, -, h3, -⟩ := exact_step_aux hp hrun hx0
    have hr0 : ‖xs 0 - p‖ = r := by
      rw [h0, add_sub_cancel_left, norm_smul, hun, Real.norm_eq_abs, abs_of_pos hrpos, mul_one]
    have hθ0 : ⟪xs 0 - p, p⟫_ℝ / ‖xs 0 - p‖ = θ := by
      rw [hr0, h0, add_sub_cancel_left, real_inner_smul_left, hup]; field_simp
    rw [hθ0, hr0] at h3 hD
    have : ‖xs (0 + 1) - p‖ ^ 2 = (s * r) ^ 2 := by
      have hD' := hD.ne'
      rw [h3, ← hroot, mul_div_assoc, mul_div_cancel_right₀ _ hD']
      ring
    have h01 : (0 + 1 : ℕ) = 1 := rfl
    rw [h01] at this
    have hsr : 0 ≤ s * r := mul_nonneg hs0 hrpos.le
    exact (pow_left_inj₀ (norm_nonneg _) hsr two_ne_zero).1 this

end Proof

end Lemmata.FWStrongConvexLB

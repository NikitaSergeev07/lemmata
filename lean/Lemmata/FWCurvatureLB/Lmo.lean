module

public import Lemmata.FWCurvatureLB.Statement
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# The linear minimization oracle of `B_p` (Lemma 6)

By Hölder's inequality `⟨g, w⟩ ≥ -‖g‖_q ‖w‖_p ≥ -‖g‖_q` on `B_p`, and the vertex of Lemma 6
attains this bound. It is the only minimizer: the midpoint of two minimizers is a minimizer, and if
they differed, strict convexity of `t ↦ |t|^p` would put the midpoint in the interior of `B_p`,
where scaling it up decreases `⟨g, ·⟩` further.
-/

namespace Lemmata.FWCurvatureLB

open Finset

variable {d : ℕ}

theorem holder_conj {p : ℝ} (hp : 1 < p) : p.HolderConjugate (conj p) :=
  Real.HolderConjugate.conjExponent hp

theorem inner_eq_sum (g w : EuclideanSpace ℝ (Fin d)) : inner ℝ g w = ∑ i, g i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem sign_mul_self_eq_abs (a : ℝ) : Real.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · subst h; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

theorem abs_sign_mul_rpow (a r : ℝ) (hr : 0 < r) :
    |Real.sign a * |a| ^ r| = |a| ^ r := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_mul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) r)]
  · subst h; simp [Real.zero_rpow hr.ne']
  · rw [Real.sign_of_pos h, abs_mul, abs_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) r)]

theorem abs_mul_rpow_sub_one (a q : ℝ) (hq : 1 < q) : |a| * |a| ^ (q - 1) = |a| ^ q := by
  rcases eq_or_lt_of_le (abs_nonneg a) with h | h
  · rw [← h, zero_mul, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_one_add' h.le (by linarith), add_sub_cancel]

/-- Strict convexity of `t ↦ |t|^p` at midpoints. -/
theorem abs_rpow_mid_lt {p : ℝ} (hp : 1 < p) {a b : ℝ} (hab : a ≠ b) :
    |(a + b) / 2| ^ p < (|a| ^ p + |b| ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  by_cases habs : |a| = |b|
  · -- then `b = -a ≠ 0` and the midpoint is `0`
    have hb : b = -a := by
      rcases abs_eq_abs.mp habs with h | h
      · exact absurd h hab
      · linarith
    have ha0 : a ≠ 0 := by
      intro h0
      apply hab
      rw [hb, h0, neg_zero]
    rw [hb, show (a + -a) / 2 = 0 by ring, abs_zero, Real.zero_rpow hp0.ne', abs_neg]
    have : 0 < |a| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr ha0) p
    linarith
  · have h1 : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
    have h2 := (strictConvexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg a))
      (Set.mem_Ici.mpr (abs_nonneg b)) habs (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h2
    have h3 : |(a + b) / 2| ^ p ≤ ((|a| + |b|) / 2) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
    have e : (|a| + |b|) / 2 = 1 / 2 * |a| + 1 / 2 * |b| := by ring
    rw [e] at h3
    linarith

namespace Proof

theorem lmo_closed_form : LmoClosedForm := by
  intro d p hp g hg
  have hpq := holder_conj hp
  set q := conj p with hqdef
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hqm : (q - 1) * p = q := hpq.symm.sub_one_mul_conj
  set N := ∑ j, |g j| ^ q with hN
  have hN0 : 0 < N := by
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (by ext i; simp [h i])
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi) q)
      (Finset.single_le_sum (f := fun j => |g j| ^ q)
        (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i))
  set D := N ^ ((q - 1) / q) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hN0 _
  have hv : ∀ i, lmoVertex p g i = -(Real.sign (g i) * |g i| ^ (q - 1)) / D := by
    intro i
    simp [lmoVertex, PiLp.toLp_apply, hqdef, hD, hN]
  -- the `p`-th powers of the coordinates of the vertex
  have hDp : D ^ p = N := by
    rw [hD, ← Real.rpow_mul hN0.le, show (q - 1) / q * p = 1 by field_simp; linarith,
      Real.rpow_one]
  have habs : ∀ i, |lmoVertex p g i| ^ p = |g i| ^ q / N := by
    intro i
    rw [hv i, abs_div, abs_neg, abs_sign_mul_rpow _ _ (by linarith), abs_of_pos hD0,
      Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hD0.le, ← Real.rpow_mul (abs_nonneg _),
      hqm, hDp]
  have hmem : lmoVertex p g ∈ lpBall p d := by
    show ∑ i, |lmoVertex p g i| ^ p ≤ 1
    rw [Finset.sum_congr rfl (fun i _ => habs i), ← Finset.sum_div, ← hN, div_self hN0.ne']
  -- the value at the vertex
  have hval : inner ℝ g (lmoVertex p g) = -N ^ (1 / q) := by
    rw [inner_eq_sum]
    have : ∀ i, g i * lmoVertex p g i = -(|g i| ^ q) / D := by
      intro i
      rw [hv i, mul_div_assoc', mul_neg, ← mul_assoc, mul_comm (g i), sign_mul_self_eq_abs,
        abs_mul_rpow_sub_one _ _ hq1]
    have hND : N / D = N ^ (1 / q) := by
      rw [hD, eq_comm, show 1 / q = 1 - (q - 1) / q by field_simp; ring, Real.rpow_sub hN0,
        Real.rpow_one]
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_div, Finset.sum_neg_distrib, ← hN,
      neg_div, hND]
  -- Hölder: the vertex is a minimizer
  have hlow : ∀ w ∈ lpBall p d, -N ^ (1 / q) ≤ inner ℝ g w := by
    intro w hw
    have hH := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => -g i) (fun i => w i) hpq.symm
    simp only [abs_neg] at hH
    have hw1 : (∑ i, |w i| ^ p) ^ (1 / p) ≤ 1 :=
      Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hw
        (by positivity)
    have hNq : 0 ≤ N ^ (1 / q) := Real.rpow_nonneg hN0.le _
    rw [inner_eq_sum]
    have : ∑ i, -g i * w i = -∑ i, g i * w i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this] at hH
    have := mul_le_mul_of_nonneg_left hw1 hNq
    linarith
  refine ⟨hmem, hval, fun w hw => hval ▸ hlow w hw, fun w hw hle => ?_⟩
  -- uniqueness
  by_contra hne
  set m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (lmoVertex p g + w) with hm
  have hmi : ∀ i, m i = (lmoVertex p g i + w i) / 2 := by
    intro i
    simp [hm]
    ring
  have hval_m : inner ℝ g m = -N ^ (1 / q) := by
    have h1 : inner ℝ g w = -N ^ (1 / q) := le_antisymm (hval ▸ hle) (hlow w hw)
    rw [hm, inner_smul_right, inner_add_right, hval, h1]
    ring
  obtain ⟨i₀, hi₀⟩ : ∃ i, lmoVertex p g i ≠ w i := by
    by_contra h
    push Not at h
    exact hne (by ext i; exact (h i).symm)
  have hlt : ∑ i, |m i| ^ p < 1 := by
    have hsum : ∑ i, |m i| ^ p < ∑ i, (|lmoVertex p g i| ^ p + |w i| ^ p) / 2 := by
      apply Finset.sum_lt_sum
      · intro i _
        rw [hmi i]
        rcases eq_or_ne (lmoVertex p g i) (w i) with h | h
        · rw [h, show (w i + w i) / 2 = w i by ring]
          linarith
        · exact (abs_rpow_mid_lt hp h).le
      · exact ⟨i₀, Finset.mem_univ _, by rw [hmi i₀]; exact abs_rpow_mid_lt hp hi₀⟩
    have hw' : ∑ i, |w i| ^ p ≤ 1 := hw
    have hv' : ∑ i, |lmoVertex p g i| ^ p ≤ 1 := hmem
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum
    linarith
  -- scaling the midpoint up stays in the ball and decreases the value
  set s := ∑ i, |m i| ^ p with hs
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Real.rpow_nonneg (abs_nonneg (m i)) p) with h | h
    · exfalso
      have hm0 : m = 0 := by
        ext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
          Real.rpow_nonneg (abs_nonneg (m j)) p)).mp h.symm i (Finset.mem_univ _)
        have := (Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp this
        simpa using this
      rw [hm0, inner_zero_right] at hval_m
      have : 0 < N ^ (1 / q) := Real.rpow_pos_of_pos hN0 _
      linarith
    · exact h
  set c := s ^ (-1 / p) with hc
  have hc1 : 1 < c := by
    rw [hc]
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hs0 hlt (by
      have : 0 < 1 / p := by positivity
      linarith [show -1 / p = -(1 / p) by ring])
  have hcm : c • m ∈ lpBall p d := by
    show ∑ i, |(c • m) i| ^ p ≤ 1
    have : ∀ i, |(c • m) i| ^ p = c ^ p * |m i| ^ p := by
      intro i
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < c),
        Real.mul_rpow (by linarith) (abs_nonneg _)]
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, ← hs, hc,
      ← Real.rpow_mul hs0.le, show -1 / p * p = -1 by field_simp, Real.rpow_neg_one,
      inv_mul_cancel₀ hs0.ne']
  have h1 := hlow _ hcm
  rw [inner_smul_right, hval_m] at h1
  have : 0 < N ^ (1 / q) := Real.rpow_pos_of_pos hN0 _
  nlinarith

end Proof

end Lemmata.FWCurvatureLB

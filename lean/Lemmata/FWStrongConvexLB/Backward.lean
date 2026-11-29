module

public import Lemmata.FWStrongConvexLB.Dynamics

@[expose] public section

/-!
# The backward dynamics (Lemmas 11–13)

With `K = 1/(1+r) - (1+r)s²` and `W = 1 - (1+r)s²`, the identities
`Y² - K² = (1 - (1+r)²s²)(1 - 1/(1+r)²)` and `W² - Y² = s²r²` give `K ≤ Y ≤ W` on `M̃`, hence
`1/(1+r) - r ≤ X + Y ≤ 1 - r`: the backward step stays in `M`. It is a root of the quadratic
`(s' - X)² = Y²`, which is the forward dynamics at `(r/s', s')`. The sign of
`(s - X)² - Y² = (1 - s)((1+s)r(2s+r) - (1-s)(2s+1))` decides monotonicity.
-/

namespace Lemmata.FWStrongConvexLB

/-- The basic facts on `M̃`. -/
theorem mt_facts {r s : ℝ} (hz : (r, s) ∈ domMt) :
    0 < r ∧ r ≤ 1 / 3 ∧ 0 ≤ s ∧ s * (1 + r) ≤ 1 ∧ s ≤ 1 ∧
      0 ≤ 1 - s ^ 2 ∧ 0 ≤ 1 - (1 + r) ^ 2 * s ^ 2 := by
  obtain ⟨hr, hr3, hs0, hs⟩ := hz
  have h1r : 0 < 1 + r := by linarith
  have hs1 : s * (1 + r) ≤ 1 := by rwa [le_div_iff₀ h1r] at hs
  have hsle : s ≤ 1 := by nlinarith
  refine ⟨hr, hr3, hs0, hs1, hsle, by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hsle)], ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hs0 h1r.le) (sub_nonneg.2 hs1)]

theorem rad_nonneg {r s : ℝ} (hz : (r, s) ∈ domMt) :
    0 ≤ (1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2) := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := mt_facts hz
  exact mul_nonneg h1 h2

theorem bwdY_sq {r s : ℝ} (hz : (r, s) ∈ domMt) :
    bwdY r s ^ 2 = (1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2) :=
  Real.sq_sqrt (rad_nonneg hz)

/-- `1/(1+r) - r ≤ X + Y`. -/
theorem xy_lower {r s : ℝ} (hz : (r, s) ∈ domMt) : 1 / (1 + r) - r ≤ bwdX r s + bwdY r s := by
  obtain ⟨hr, -, hs0, hs1, -, -, h2⟩ := mt_facts hz
  have h1r : 0 < 1 + r := by linarith
  set K := 1 / (1 + r) - (1 + r) * s ^ 2 with hK
  have hK0 : 0 ≤ K := by
    rw [hK, sub_nonneg, le_div_iff₀ h1r]
    nlinarith [mul_nonneg (mul_nonneg hs0 h1r.le) (sub_nonneg.2 hs1)]
  have hid : (1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2) - K ^ 2 =
      (1 - (1 + r) ^ 2 * s ^ 2) * (1 - 1 / (1 + r) ^ 2) := by
    rw [hK]; field_simp; ring
  have hfac : 0 ≤ 1 - 1 / (1 + r) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hYK : K ≤ bwdY r s :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg h2 hfac])
  unfold bwdX
  rw [hK] at hYK
  linarith

/-- `X + Y ≤ 1 - r`. -/
theorem xy_upper {r s : ℝ} (hz : (r, s) ∈ domMt) : bwdX r s + bwdY r s ≤ 1 - r := by
  obtain ⟨hr, -, hs0, hs1, hsle, -, -⟩ := mt_facts hz
  have h1r : 0 < 1 + r := by linarith
  have hW : 0 ≤ 1 - (1 + r) * s ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hs0 h1r.le) (sub_nonneg.2 hs1),
      mul_nonneg hs0 (sub_nonneg.2 hsle)]
  have hY : bwdY r s ≤ 1 - (1 + r) * s ^ 2 := by
    rw [bwdY, Real.sqrt_le_left hW]
    nlinarith [sq_nonneg (s * r)]
  unfold bwdX
  linarith

namespace Proof

theorem backward_bound : BackwardBound := by
  rintro ⟨r, s⟩ hz
  refine ⟨rad_nonneg hz, ?_⟩
  have := xy_lower hz
  obtain ⟨hr, hr3, -⟩ := mt_facts hz
  have h1 : 3 / 4 ≤ 1 / (1 + r) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  simp only
  linarith

end Proof

theorem xy_pos {r s : ℝ} (hz : (r, s) ∈ domMt) : 5 / 12 ≤ bwdX r s + bwdY r s :=
  (Proof.backward_bound (r, s) hz).2

namespace Proof

theorem backward_inverse : BackwardInverse := by
  rintro ⟨r, s⟩ hz
  obtain ⟨hr, hr3, hs0, hs1, hsle, h1, h2⟩ := mt_facts hz
  set sp := bwdX r s + bwdY r s with hsp
  have hsp0 : 5 / 12 ≤ sp := xy_pos hz
  have hspu : sp ≤ 1 - r := xy_upper hz
  have hsppos : 0 < sp := by linarith
  have hrp : 0 < r / sp := div_pos hr hsppos
  have hrp1 : r / sp ≤ 1 := by
    rw [div_le_one hsppos]; linarith
  have hspm : sp ≤ 1 / (1 + r / sp) := by
    rw [le_div_iff₀ (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hsppos.ne']
    linarith
  have hmem : (r / sp, sp) ∈ domM := Or.inl ⟨hrp, hrp1, hsppos.le, hspm⟩
  refine ⟨hmem, ?_⟩
  -- `(sp - X)² = Y²`
  have hYsq := bwdY_sq hz
  have hroot : (sp - bwdX r s) ^ 2 = (1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2) := by
    rw [hsp, add_sub_cancel_left, hYsq]
  have hden := den_pos hrp hsppos.le hspm
  have hdenpos : 0 < 2 - 2 * sp - (2 + r / sp) * (r / sp) * sp ^ 2 :=
    lt_of_lt_of_le (by positivity) hden
  have hG : bwdMap (r, s) = (r / sp, sp) := rfl
  rw [hG]
  unfold fwdMap
  refine Prod.ext ?_ ?_
  · simp only; field_simp
  · simp only
    have hN : 1 - (1 + r / sp) ^ 2 * sp ^ 2 =
        s ^ 2 * (2 - 2 * sp - (2 + r / sp) * (r / sp) * sp ^ 2) := by
      have e1 : 1 - (1 + r / sp) ^ 2 * sp ^ 2 = 1 - (sp + r) ^ 2 := by field_simp
      have e2 : 2 - 2 * sp - (2 + r / sp) * (r / sp) * sp ^ 2 =
          2 - 2 * sp - 2 * r * sp - r ^ 2 := by
        field_simp; ring
      rw [e1, e2]
      unfold bwdX at hroot
      nlinarith [hroot]
    rw [hN, mul_div_assoc, div_self hdenpos.ne', mul_one]
    exact Real.sqrt_sq hs0

theorem monotone_condition : MonotoneCondition := by
  rintro ⟨r, s⟩ hz hs1'
  obtain ⟨hr, -, hs0, hs1, -, -, -⟩ := mt_facts hz
  simp only at hs1' ⊢
  have hsX : 0 ≤ s - bwdX r s := by
    unfold bwdX; nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1)]
  have hid : (s - bwdX r s) ^ 2 - (1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2) =
      (1 - s) * ((1 + s) * r * (2 * s + r) - (1 - s) * (2 * s + 1)) := by
    unfold bwdX; ring
  have h1s : 0 < 1 - s := by linarith
  constructor
  · intro h
    have hY : bwdY r s ≤ s - bwdX r s := by linarith
    rw [bwdY, Real.sqrt_le_left hsX] at hY
    have hprod : 0 ≤ (1 - s) * ((1 + s) * r * (2 * s + r) - (1 - s) * (2 * s + 1)) := by
      linarith
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg h1s
      (by linarith : (1 + s) * r * (2 * s + r) - (1 - s) * (2 * s + 1) < 0)
    linarith
  · intro h
    have : (1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2) ≤ (s - bwdX r s) ^ 2 := by
      have := mul_nonneg h1s.le (by linarith : 0 ≤ (1 + s) * r * (2 * s + r) -
        (1 - s) * (2 * s + 1))
      linarith
    have hY : bwdY r s ≤ s - bwdX r s := by rw [bwdY, Real.sqrt_le_left hsX]; exact this
    linarith

end Proof

end Lemmata.FWStrongConvexLB

module

public import Lemmata.FWStrongConvexLB.Backward

@[expose] public section

/-!
# The stable trajectory (Lemmas 14 and 15)

On `s = 1 - 4r/3 + c r²` with `0 < r ≤ 1/10` and `1 ≤ c ≤ 5/2`, the radicand of `Y` is
`P² + r⁴ Q` with `P = 4r/3 + (19/9 - 5c/2) r²` and an explicit `Q ∈ [-8.4, 0)`, which gives
`P - 5r³ ≤ Y ≤ P`; with the expansion of `X` this is Lemma 14. For Lemma 15, `c' ∈ [1, 5/2]` means
`r² ≤ Z²(Z - 1) + 4rZ/3 ≤ 5r²/2` for `Z = X + Y`; since `Z - 1 < 0`, the bounds on `Z` reduce this
to two polynomial inequalities, proved by bounding their coefficients on `c ∈ [1, 5/2]`.
-/

namespace Lemmata.FWStrongConvexLB

/-- The quartic remainder `Q` in `Y² = P² + r⁴ Q`. -/
noncomputable def qPoly (r c : ℝ) : ℝ :=
  (-307 / 27 + 65 / 9 * c - 9 / 4 * c ^ 2) + r * (-256 / 81 + 536 / 27 * c - 6 * c ^ 2) +
    r ^ 2 * (256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3) +
    r ^ 3 * (-256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3) +
    r ^ 4 * (32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4) + r ^ 5 * (-16 / 3 * c ^ 3 + 2 * c ^ 4) +
    r ^ 6 * c ^ 4

/-! ### Coefficient bounds on `c = 1 + u ∈ [1, 5/2]` -/

section Coeff

variable {u : ℝ}

theorem cq0u : -307 / 27 + 65 / 9 * (1 + u) - 9 / 4 * (1 + u) ^ 2 ≤ -5 := by
  nlinarith [sq_nonneg (u - 49 / 81)]

theorem cq0l (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    -8 ≤ -307 / 27 + 65 / 9 * (1 + u) - 9 / 4 * (1 + u) ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 - u) hu]

theorem cq1u : -256 / 81 + 536 / 27 * (1 + u) - 6 * (1 + u) ^ 2 ≤ 14 := by
  nlinarith [sq_nonneg (u - 53 / 81)]

theorem cq1l (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    8 ≤ -256 / 81 + 536 / 27 * (1 + u) - 6 * (1 + u) ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 - u) hu]

theorem cq2u (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    256 / 81 + 64 / 27 * (1 + u) - 49 / 3 * (1 + u) ^ 2 + 4 * (1 + u) ^ 3 ≤ 0 := by
  nlinarith [mul_nonneg (mul_nonneg hu hu) (by linarith : (0 : ℝ) ≤ 3 / 2 - u),
    mul_nonneg hu (by linarith : (0 : ℝ) ≤ 3 / 2 - u)]

theorem cq2l (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    -32 ≤ 256 / 81 + 64 / 27 * (1 + u) - 49 / 3 * (1 + u) ^ 2 + 4 * (1 + u) ^ 3 := by
  have hw : 0 ≤ 3 / 2 - u := by linarith
  nlinarith [mul_nonneg (mul_nonneg hw hw) hu, mul_nonneg hw hu, mul_nonneg hw hw]

theorem cq3u (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    -256 / 27 * (1 + u) + 16 / 3 * (1 + u) ^ 2 + 8 / 3 * (1 + u) ^ 3 ≤ 55 := by
  have hw : 0 ≤ 3 / 2 - u := by linarith
  nlinarith [mul_nonneg hw hu, mul_nonneg (mul_nonneg hw hw) hw]

theorem cq3l (hu : 0 ≤ u) :
    -2 ≤ -256 / 27 * (1 + u) + 16 / 3 * (1 + u) ^ 2 + 8 / 3 * (1 + u) ^ 3 := by
  nlinarith [mul_nonneg (mul_nonneg hu hu) hu, mul_nonneg hu hu]

theorem cq4u (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    32 / 3 * (1 + u) ^ 2 - 20 / 3 * (1 + u) ^ 3 + (1 + u) ^ 4 ≤ 8 := by
  nlinarith [sq_nonneg (u - 4 / 5), mul_nonneg (mul_nonneg (mul_nonneg hu hu) hu)
    (by linarith : (0 : ℝ) ≤ 8 / 3 - u)]

theorem cq4l (hu' : u ≤ 3 / 2) :
    0 ≤ 32 / 3 * (1 + u) ^ 2 - 20 / 3 * (1 + u) ^ 3 + (1 + u) ^ 4 := by
  have : 32 / 3 * (1 + u) ^ 2 - 20 / 3 * (1 + u) ^ 3 + (1 + u) ^ 4 =
      (1 + u) ^ 2 * ((7 / 3 - u) ^ 2 - 4 / 9) := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) (by nlinarith)

theorem cq5u (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) : -16 / 3 * (1 + u) ^ 3 + 2 * (1 + u) ^ 4 ≤ 0 := by
  have : -16 / 3 * (1 + u) ^ 3 + 2 * (1 + u) ^ 4 = (1 + u) ^ 3 * (2 * u - 10 / 3) := by ring
  rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem cq5l (hu : 0 ≤ u) : -12 ≤ -16 / 3 * (1 + u) ^ 3 + 2 * (1 + u) ^ 4 := by
  nlinarith [sq_nonneg (u ^ 2 - 1), mul_nonneg (sq_nonneg (u - 1)) (by linarith : (0 : ℝ) ≤ u + 2)]

theorem cq6u (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) : (1 + u) ^ 4 ≤ 40 := by
  have h1 : (1 + u) ^ 2 ≤ 25 / 4 := by nlinarith
  calc (1 + u) ^ 4 = ((1 + u) ^ 2) ^ 2 := by ring
    _ ≤ (25 / 4) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ 40 := by norm_num

theorem ce2 (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    -16 ≤ -(1 + u) ^ 2 / 2 + 46 * (1 + u) / 9 - 1634 / 81 := by
  nlinarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ 3 / 2 - u)]

theorem ce3 (hu' : u ≤ 3 / 2) : 0 ≤ (1 + u) ^ 2 - 71 * (1 + u) / 9 + 2230 / 81 := by
  nlinarith [sq_nonneg (3 / 2 - u)]

theorem ce4 (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    0 ≤ (1 + u) ^ 3 / 8 - 11 * (1 + u) ^ 2 / 12 + 697 * (1 + u) / 54 - 5759 / 729 := by
  nlinarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ 3 / 2 - u), mul_nonneg (mul_nonneg hu hu) hu]

theorem ce5 : 0 ≤ 2 * (1 + u) ^ 2 - 88 * (1 + u) / 9 + 1508 / 81 := by
  nlinarith [sq_nonneg (u - 13 / 9)]

theorem cf2 (hu' : u ≤ 3 / 2) : 0 ≤ (1 + u) ^ 2 / 2 - 46 * (1 + u) / 9 + 878 / 81 := by
  nlinarith [sq_nonneg (3 / 2 - u)]

theorem cf3 (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) : -9 ≤ -(1 + u) ^ 2 + 71 * (1 + u) / 9 - 1222 / 81 := by
  nlinarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ 3 / 2 - u)]

theorem cf4 (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    -21 ≤ -(1 + u) ^ 3 / 8 + 11 * (1 + u) ^ 2 / 12 - 193 * (1 + u) / 54 - 10873 / 729 := by
  have hw : 0 ≤ 3 / 2 - u := by linarith
  nlinarith [mul_nonneg hw hu, mul_nonneg (mul_nonneg hw hw) hw]

theorem cf5 (hu : 0 ≤ u) (hu' : u ≤ 3 / 2) :
    0 ≤ -(1 + u) ^ 2 / 4 + 11 * (1 + u) / 9 + 1607 / 81 := by
  nlinarith

end Coeff

section Box

variable {r c : ℝ}

theorem stab_mem (hr : 0 < r) (hr1 : r ≤ 1 / 10) (hc1 : 1 ≤ c) (hc2 : c ≤ 5 / 2) :
    (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ domMt := by
  refine ⟨hr, by linarith, by nlinarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hr.le (sub_nonneg.2 hc2), mul_nonneg (mul_nonneg hr.le hr.le)
    (sub_nonneg.2 hc2), mul_nonneg hr.le (sub_nonneg.2 hr1)]

theorem bwdX_stab (hr : 0 < r) (hr1 : r ≤ 1 / 10) (hc1 : 1 ≤ c) (hc2 : c ≤ 5 / 2) :
    1 - 8 / 3 * r + (2 * c - 8 / 9) * r ^ 2 ≤ bwdX r (1 - 4 / 3 * r + c * r ^ 2) ∧
    bwdX r (1 - 4 / 3 * r + c * r ^ 2) ≤ 1 - 8 / 3 * r + (2 * c - 8 / 9) * r ^ 2 + 2 * r ^ 3 := by
  have hexp : bwdX r (1 - 4 / 3 * r + c * r ^ 2) = 1 - 8 / 3 * r + (2 * c - 8 / 9) * r ^ 2 +
      r ^ 3 * ((16 / 9 - 2 / 3 * c) + (c ^ 2 - 8 / 3 * c) * r + c ^ 2 * r ^ 2) := by
    unfold bwdX; ring
  have hr3 : 0 < r ^ 3 := by positivity
  have hcc : c ^ 2 - 8 / 3 * c ≤ 0 := by nlinarith
  rw [hexp]
  constructor
  · have : 0 ≤ (16 / 9 - 2 / 3 * c) + (c ^ 2 - 8 / 3 * c) * r + c ^ 2 * r ^ 2 := by
      have h1 : (c ^ 2 - 8 / 3 * c) / 10 ≤ (c ^ 2 - 8 / 3 * c) * r := by nlinarith
      nlinarith [sq_nonneg (c - 14 / 3), sq_nonneg (c * r)]
    nlinarith
  · have : (16 / 9 - 2 / 3 * c) + (c ^ 2 - 8 / 3 * c) * r + c ^ 2 * r ^ 2 ≤ 2 := by
      have h1 : (c ^ 2 - 8 / 3 * c) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcc hr.le
      have h2 : c ^ 2 * r ^ 2 ≤ 1 / 16 := by
        have : c * r ≤ 1 / 4 := by nlinarith
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) hr.le]
      nlinarith
    nlinarith

theorem rad_stab (r c : ℝ) :
    (1 - (1 - 4 / 3 * r + c * r ^ 2) ^ 2) * (1 - (1 + r) ^ 2 * (1 - 4 / 3 * r + c * r ^ 2) ^ 2) =
      (4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2) ^ 2 + r ^ 4 * qPoly r c := by
  unfold qPoly; ring

theorem qPoly_bounds (hr : 0 < r) (hr1 : r ≤ 1 / 10) (hc1 : 1 ≤ c) (hc2 : c ≤ 5 / 2) :
    qPoly r c < 0 ∧ -42 / 5 ≤ qPoly r c := by
  obtain ⟨u, rfl⟩ : ∃ u, c = 1 + u := ⟨c - 1, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hu' : u ≤ 3 / 2 := by linarith
  have hr2 : r ^ 2 ≤ 1 / 100 := by nlinarith
  have hr3 : r ^ 3 ≤ 1 / 1000 := by nlinarith
  have hr4 : r ^ 4 ≤ 1 / 10000 := by nlinarith
  have hr5 : r ^ 5 ≤ 1 / 100000 := by nlinarith
  have hr6 : r ^ 6 ≤ 1 / 1000000 := by nlinarith
  have hp2 : 0 ≤ r ^ 2 := by positivity
  have hp3 : 0 ≤ r ^ 3 := by positivity
  have hp4 : 0 ≤ r ^ 4 := by positivity
  have hp5 : 0 ≤ r ^ 5 := by positivity
  have hp6 : 0 ≤ r ^ 6 := by positivity
  have t1u := mul_le_mul_of_nonneg_left (cq1u (u := u)) hr.le
  have t2u := mul_le_mul_of_nonneg_left (cq2u hu hu') hp2
  have t3u := mul_le_mul_of_nonneg_left (cq3u hu hu') hp3
  have t4u := mul_le_mul_of_nonneg_left (cq4u hu hu') hp4
  have t5u := mul_le_mul_of_nonneg_left (cq5u hu hu') hp5
  have t6u := mul_le_mul_of_nonneg_left (cq6u hu hu') hp6
  have t1l := mul_le_mul_of_nonneg_left (cq1l hu hu') hr.le
  have t2l := mul_le_mul_of_nonneg_left (cq2l hu hu') hp2
  have t3l := mul_le_mul_of_nonneg_left (cq3l hu) hp3
  have t4l := mul_le_mul_of_nonneg_left (cq4l hu') hp4
  have t5l := mul_le_mul_of_nonneg_left (cq5l hu) hp5
  have t6l : 0 ≤ r ^ 6 * (1 + u) ^ 4 := by positivity
  have q0u := cq0u (u := u)
  have q0l := cq0l hu hu'
  unfold qPoly
  constructor <;> linarith

theorem bwdY_stab (hr : 0 < r) (hr1 : r ≤ 1 / 10) (hc1 : 1 ≤ c) (hc2 : c ≤ 5 / 2) :
    4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2 - 5 * r ^ 3 ≤ bwdY r (1 - 4 / 3 * r + c * r ^ 2) ∧
    bwdY r (1 - 4 / 3 * r + c * r ^ 2) ≤ 4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2 := by
  obtain ⟨hQ1, hQ2⟩ := qPoly_bounds hr hr1 hc1 hc2
  have hP : 9 / 10 ≤ 4 / 3 + (19 / 9 - 5 / 2 * c) * r := by nlinarith
  have hP0 : 0 ≤ 4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2 := by nlinarith
  have hP5 : 0 ≤ 4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2 - 5 * r ^ 3 := by nlinarith
  have hr4 : 0 < r ^ 4 := by positivity
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [rad_stab]
    have hid : (4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2) ^ 2 + r ^ 4 * qPoly r c -
        (4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2 - 5 * r ^ 3) ^ 2 =
        r ^ 4 * (qPoly r c + 10 * (4 / 3 + (19 / 9 - 5 / 2 * c) * r) - 25 * r ^ 2) := by ring
    have : 0 ≤ qPoly r c + 10 * (4 / 3 + (19 / 9 - 5 / 2 * c) * r) - 25 * r ^ 2 := by nlinarith
    nlinarith [mul_nonneg hr4.le this]
  · rw [bwdY, Real.sqrt_le_left hP0, rad_stab]
    nlinarith [mul_neg_of_pos_of_neg hr4 hQ1]

end Box

namespace Proof

theorem xy_bounds : XYBounds := by
  intro r c hr hr1 hc1 hc2
  obtain ⟨hX1, hX2⟩ := bwdX_stab hr hr1 hc1 hc2
  obtain ⟨hY1, hY2⟩ := bwdY_stab hr hr1 hc1 hc2
  refine ⟨stab_mem hr hr1 hc1 hc2, ?_, ?_⟩ <;> nlinarith

theorem stable_invariant : StableInvariant := by
  intro r c hr hr1 hc1 hc2
  obtain ⟨-, hZl, hZu⟩ := xy_bounds r c hr hr1 hc1 hc2
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = bwdX r (1 - 4 / 3 * r + c * r ^ 2) +
      bwdY r (1 - 4 / 3 * r + c * r ^ 2) := ⟨_, rfl⟩
  have hG : bwdMap (r, 1 - 4 / 3 * r + c * r ^ 2) = (r / Z, Z) := by rw [hZdef]; rfl
  rw [← hZdef] at hZl hZu
  obtain ⟨Lm, hLm⟩ : ∃ Lm, Lm = 1 - 4 / 3 * r + (11 / 9 - c / 2) * r ^ 2 - 5 * r ^ 3 := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ Lp, Lp = 1 - 4 / 3 * r + (11 / 9 - c / 2) * r ^ 2 + 2 * r ^ 3 := ⟨_, rfl⟩
  rw [← hLm] at hZl
  rw [← hLp] at hZu
  have hc0 : 0 ≤ c := by linarith
  have hLm0 : 0 < Lm := by rw [hLm]; nlinarith
  have hLp1 : Lp < 1 := by rw [hLp]; nlinarith
  have hZ0 : 0 < Z := lt_of_lt_of_le hLm0 hZl
  have hpow : ∀ k : ℕ, 0 ≤ r ^ k := fun k => by positivity
  obtain ⟨u, rfl⟩ : ∃ u, c = 1 + u := ⟨c - 1, by ring⟩
  have hu : 0 ≤ u := by linarith
  have hw : 0 ≤ 3 / 2 - u := by linarith
  -- the polynomial inequalities
  have hr2 : r ^ 2 ≤ r / 10 := by nlinarith
  have hr3 : r ^ 3 ≤ 1 / 1000 := by nlinarith [hpow 2]
  have hr4 : r ^ 4 ≤ 1 / 10000 := by nlinarith [hpow 3]
  have hr6 : r ^ 6 ≤ r / 100000 := by nlinarith [hpow 5, hpow 4, hpow 3]
  have hr7 : r ^ 7 ≤ r / 1000000 := by nlinarith [hpow 6, hpow 5, hpow 4]
  have hr6' : r ^ 6 ≤ 1 / 1000000 := by nlinarith [hpow 5, hpow 4]
  have hr7' : r ^ 7 ≤ 1 / 10000000 := by nlinarith [hpow 6, hpow 5]
  have e2 := ce2 hu (by linarith)
  have e3 := ce3 (u := u) (by linarith)
  have e4 := ce4 hu (by linarith)
  have e5 := ce5 (u := u)
  have e6 : -4 ≤ 5 * (1 + u) / 2 - 55 / 9 := by linarith
  have f2 := cf2 (u := u) (by linarith)
  have f3 := cf3 hu (by linarith)
  have f4 := cf4 hu (by linarith)
  have f5 := cf5 hu (by linarith)
  have f6 : -12 ≤ 8 * (1 + u) - 176 / 9 := by linarith
  set c := 1 + u with hc
  have hEup : 0 ≤ (c - 1) * (1 / 2 - 2 * r) + 88 / 27 * r +
      r ^ 2 * (-c ^ 2 / 2 + 46 * c / 9 - 1634 / 81) + r ^ 3 * (c ^ 2 - 71 * c / 9 + 2230 / 81) +
      r ^ 4 * (c ^ 3 / 8 - 11 * c ^ 2 / 12 + 697 * c / 54 - 5759 / 729) +
      r ^ 5 * (2 * c ^ 2 - 88 * c / 9 + 1508 / 81) + r ^ 6 * (5 * c / 2 - 55 / 9) - 50 * r ^ 7 := by
    have h0 : 0 ≤ (c - 1) * (1 / 2 - 2 * r) := mul_nonneg (by linarith) (by linarith)
    have t2 := mul_le_mul_of_nonneg_left e2 (hpow 2)
    have t3 := mul_nonneg (hpow 3) e3
    have t4 := mul_nonneg (hpow 4) e4
    have t5 := mul_nonneg (hpow 5) e5
    have t6 := mul_le_mul_of_nonneg_left e6 (hpow 6)
    linarith
  have hElo : 0 ≤ (5 / 2 - c) * (1 / 2 - 2 * r) + 3 / 4 - 196 / 27 * r +
      r ^ 2 * (c ^ 2 / 2 - 46 * c / 9 + 878 / 81) + r ^ 3 * (-c ^ 2 + 71 * c / 9 - 1222 / 81) +
      r ^ 4 * (-c ^ 3 / 8 + 11 * c ^ 2 / 12 - 193 * c / 54 - 10873 / 729) +
      r ^ 5 * (-c ^ 2 / 4 + 11 * c / 9 + 1607 / 81) + r ^ 6 * (8 * c - 176 / 9) - 20 * r ^ 7 := by
    have h0 : 0 ≤ (5 / 2 - c) * (1 / 2 - 2 * r) := mul_nonneg (by linarith) (by linarith)
    have t2 := mul_nonneg (hpow 2) f2
    have t3 := mul_le_mul_of_nonneg_left f3 (hpow 3)
    have t4 := mul_le_mul_of_nonneg_left f4 (hpow 4)
    have t5 := mul_nonneg (hpow 5) f5
    have t6 := mul_le_mul_of_nonneg_left f6 (hpow 6)
    linarith
  have hup : 5 / 2 * r ^ 2 - Lm ^ 2 * (Lp - 1) - 4 / 3 * r * Lp =
      r ^ 2 * ((c - 1) * (1 / 2 - 2 * r) + 88 / 27 * r +
      r ^ 2 * (-c ^ 2 / 2 + 46 * c / 9 - 1634 / 81) +
      r ^ 3 * (c ^ 2 - 71 * c / 9 + 2230 / 81) +
      r ^ 4 * (c ^ 3 / 8 - 11 * c ^ 2 / 12 + 697 * c / 54 - 5759 / 729) +
      r ^ 5 * (2 * c ^ 2 - 88 * c / 9 + 1508 / 81) + r ^ 6 * (5 * c / 2 - 55 / 9) -
      50 * r ^ 7) := by
    rw [hLm, hLp]; ring
  have hlo : Lp ^ 2 * (Lm - 1) + 4 / 3 * r * Lm - r ^ 2 = r ^ 2 * ((5 / 2 - c) * (1 / 2 - 2 * r) +
      3 / 4 - 196 / 27 * r + r ^ 2 * (c ^ 2 / 2 - 46 * c / 9 + 878 / 81) +
      r ^ 3 * (-c ^ 2 + 71 * c / 9 - 1222 / 81) +
      r ^ 4 * (-c ^ 3 / 8 + 11 * c ^ 2 / 12 - 193 * c / 54 - 10873 / 729) +
      r ^ 5 * (-c ^ 2 / 4 + 11 * c / 9 + 1607 / 81) + r ^ 6 * (8 * c - 176 / 9) - 20 * r ^ 7) := by
    rw [hLm, hLp]; ring
  -- the bounds on `Z²(Z - 1) + 4rZ/3`
  have hupper : Z ^ 2 * (Z - 1) + 4 / 3 * r * Z ≤ 5 / 2 * r ^ 2 := by
    have hsq : Lm ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hLm0.le hZl 2
    have h1 : Z ^ 2 * (Z - 1) ≤ Lm ^ 2 * (Z - 1) :=
      mul_le_mul_of_nonpos_right hsq (sub_nonpos.2 (hZu.trans hLp1.le))
    have h2 : Lm ^ 2 * (Z - 1) ≤ Lm ^ 2 * (Lp - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hZu 1) (sq_nonneg _)
    have h3 : 4 / 3 * r * Z ≤ 4 / 3 * r * Lp := mul_le_mul_of_nonneg_left hZu (by positivity)
    have h4 := mul_nonneg (hpow 2) hEup
    linarith only [h1, h2, h3, h4, hup]
  have hlower : r ^ 2 ≤ Z ^ 2 * (Z - 1) + 4 / 3 * r * Z := by
    have hsq : Z ^ 2 ≤ Lp ^ 2 := pow_le_pow_left₀ hZ0.le hZu 2
    have h1 : Lp ^ 2 * (Z - 1) ≤ Z ^ 2 * (Z - 1) :=
      mul_le_mul_of_nonpos_right hsq (sub_nonpos.2 (hZu.trans hLp1.le))
    have h2 : Lp ^ 2 * (Lm - 1) ≤ Lp ^ 2 * (Z - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hZl 1) (sq_nonneg _)
    have h3 : 4 / 3 * r * Lm ≤ 4 / 3 * r * Z := mul_le_mul_of_nonneg_left hZl (by positivity)
    have h4 := mul_nonneg (hpow 2) hElo
    linarith only [h1, h2, h3, h4, hlo]
  -- the new coefficient `c' = (Z³ - Z² + 4rZ/3)/r²`
  rw [hG]
  dsimp only
  have hr2pos : 0 < r ^ 2 := by positivity
  have e : (Z - 1 + 4 / 3 * (r / Z)) / (r / Z) ^ 2 = (Z ^ 2 * (Z - 1) + 4 / 3 * r * Z) / r ^ 2 := by
    field_simp
  refine ⟨(Z - 1 + 4 / 3 * (r / Z)) / (r / Z) ^ 2, ?_, ?_, ?_⟩
  · rw [e, le_div_iff₀ hr2pos]; linarith only [hlower]
  · rw [e, div_le_iff₀ hr2pos]; linarith only [hupper]
  · field_simp
    ring

end Proof

end Lemmata.FWStrongConvexLB

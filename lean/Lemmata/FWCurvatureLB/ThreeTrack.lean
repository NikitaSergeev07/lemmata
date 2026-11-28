module

public import Lemmata.FWCurvatureLB.ThreeStar

@[expose] public section

/-!
# The case `p = 3`: tracking the slow curve (Proposition 13)

With `θ = D₃/2`, the tube `|y - y*(u)| ≤ θ u` lies in `[C₃, (9/10)^{2/3}]` for small `u`, where
`Φ(u, ·)` contracts by `1 - u/8`. One step moves `u` by `u η ≤ K u^{7/3}`, so the fixed point
moves by at most `K² u^{7/3}` and the tube shrinks by at most `θ K u^{7/3}`, both together less
than the gain `θ u²/8` of the contraction. The slow start lies in the tube, so every iterate does;
then `u_t → 0` and `|y_t - C₃| ≤ 2 D₃ u_t → 0`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology Set

theorem dP3_pos : 0 < dP 3 := by
  unfold dP
  have := lt_trans ja_pos cP3_mem.1
  positivity

/-- The tube around the fixed point lies in `[C₃, (9/10)^{2/3}]`. -/
theorem tube_sub {u₅ u y : ℝ}
    (hnear : ∀ u ∈ Ioc (0 : ℝ) u₅, |yStar u - cP 3 - dP 3 * u| ≤ dP 3 / 2 * u)
    (hu : u ∈ Ioc (0 : ℝ) u₅) (hu6 : u ≤ (jb - cP 3) / (2 * dP 3))
    (hy : |y - yStar u| ≤ dP 3 / 2 * u) : y ∈ Icc (cP 3) jb ∧ yStar u ∈ Icc (cP 3) jb := by
  have h1 := hnear u hu
  have hD := dP3_pos
  have h6 : 2 * dP 3 * u ≤ jb - cP 3 := by
    rw [le_div_iff₀ (by positivity)] at hu6
    linarith
  have hu0 := hu.1
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp hy
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- The conditions on the slow start for `p = 3`. -/
structure Start3 (u₃ K u₅ u₀ : ℝ) : Prop where
  R : Regime3 u₃ K
  u₅le : u₅ ≤ u₃
  marg5 : (5 / 4 + 2 * K) * u₅ < marg
  near : ∀ u ∈ Ioc (0 : ℝ) u₅, |yStar u - cP 3 - dP 3 * u| ≤ dP 3 / 2 * u
  u₀pos : 0 < u₀
  u₀le : u₀ ≤ u₅
  u₀tube : u₀ ≤ (jb - cP 3) / (2 * dP 3)
  u₀drift : u₀ ≤ (dP 3 / 2 / (8 * (K ^ 2 + dP 3 / 2 * K))) ^ (3 : ℝ)

section Run3

variable {u₃ K u₅ u₀ : ℝ} (S : Start3 u₃ K u₅ u₀)
include S

theorem Start3.range {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₀) :
    u ∈ Ioc (0 : ℝ) u₅ ∧ u ∈ Ioc (0 : ℝ) u₃ ∧ (5 / 4 + 2 * K) * u < marg := by
  have hu5 : u ∈ Ioc (0 : ℝ) u₅ := ⟨hu.1, hu.2.trans S.u₀le⟩
  have hKc : 0 < 5 / 4 + 2 * K := by linarith [S.R.Kpos]
  exact ⟨hu5, ⟨hu.1, hu5.2.trans S.u₅le⟩,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu5.2 hKc.le) S.marg5⟩

/-- The drift condition `(K² + θK) u^{4/3} ≤ θ u/8`. -/
theorem Start3.drift {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₀) :
    (K ^ 2 + dP 3 / 2 * K) * u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ dP 3 / 2 * u / 8 := by
  have hD := dP3_pos
  have hK := S.R.Kpos
  have hKK : 0 < K ^ 2 + dP 3 / 2 * K := by positivity
  have hsplit : u ^ (2 * ((3 - 1) / 3) : ℝ) = u * u ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_one_add' hu.1.le (by norm_num)]
    norm_num
  have h3 : u ^ (1 / 3 : ℝ) ≤ dP 3 / 2 / (8 * (K ^ 2 + dP 3 / 2 * K)) := by
    calc u ^ (1 / 3 : ℝ) ≤ ((dP 3 / 2 / (8 * (K ^ 2 + dP 3 / 2 * K))) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hu.1.le (hu.2.trans S.u₀drift) (by norm_num)
      _ = dP 3 / 2 / (8 * (K ^ 2 + dP 3 / 2 * K)) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
  rw [hsplit]
  have := mul_le_mul_of_nonneg_left h3 hKK.le
  rw [show (K ^ 2 + dP 3 / 2 * K) * (dP 3 / 2 / (8 * (K ^ 2 + dP 3 / 2 * K))) = dP 3 / 2 / 8 by
    field_simp] at this
  calc (K ^ 2 + dP 3 / 2 * K) * (u * u ^ (1 / 3 : ℝ))
      = u * ((K ^ 2 + dP 3 / 2 * K) * u ^ (1 / 3 : ℝ)) := by ring
    _ ≤ u * (dP 3 / 2 / 8) := mul_le_mul_of_nonneg_left this hu.1.le
    _ = dP 3 / 2 * u / 8 := by ring

variable {n : ℕ} {x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {γ : ℕ → ℝ}
  (hrun : IsELSRun (lpBall 3 (n + 2)) (projObj n) x v γ) (hx0 : x 0 = slowStart 3 n u₀)
include hrun hx0

/-- The tube is invariant along the run. -/
theorem Start3.inv : ∀ t, x t = (1 - uOf (x t)) • e1 n + wOf (x t) • e2 n ∧ 0 < uOf (x t) ∧
    uOf (x t) ≤ u₀ ∧ wOf (x t) ≠ 0 ∧ |yOf 3 (x t) - yStar (uOf (x t))| ≤ dP 3 / 2 * uOf (x t) := by
  have hp1 : (1 : ℝ) < 3 := by norm_num
  intro t
  induction t with
  | zero =>
    have hc0 : 0 < cP 3 := lt_trans ja_pos cP3_mem.1
    have hW : 0 < (cP 3 + dP 3 * u₀) * u₀ ^ (1 + (3 - 1) / 3 : ℝ) := by
      have := dP3_pos
      have := S.u₀pos
      positivity
    have hx0' : x 0 = (1 - u₀) • e1 n + ((cP 3 + dP 3 * u₀) * u₀ ^ (1 + (3 - 1) / 3 : ℝ)) • e2 n :=
      hx0
    rw [hx0', uOf_pt, wOf_pt]
    refine ⟨rfl, S.u₀pos, le_rfl, hW.ne', ?_⟩
    have hy : yOf 3 ((1 - u₀) • e1 n + ((cP 3 + dP 3 * u₀) * u₀ ^ (1 + (3 - 1) / 3 : ℝ)) • e2 n) =
        cP 3 + dP 3 * u₀ := by
      unfold yOf
      rw [uOf_pt, wOf_pt, abs_of_pos hW]
      have : 0 < u₀ ^ (1 + (3 - 1) / 3 : ℝ) := Real.rpow_pos_of_pos S.u₀pos _
      exact mul_div_cancel_right₀ _ this.ne'
    rw [hy, abs_sub_comm, show yStar u₀ - (cP 3 + dP 3 * u₀) = yStar u₀ - cP 3 - dP 3 * u₀ by ring]
    exact S.near u₀ ⟨S.u₀pos, S.u₀le⟩
  | succ t ih =>
    obtain ⟨hxt, hut, hut0, hwt, htube⟩ := ih
    have hw : |wOf (x t)| = yOf 3 (x t) * uOf (x t) ^ (1 + (3 - 1) / 3 : ℝ) := by
      have : 0 < uOf (x t) ^ (1 + (3 - 1) / 3 : ℝ) := Real.rpow_pos_of_pos hut _
      unfold yOf
      field_simp
    set u := uOf (x t)
    set w := wOf (x t)
    set y := yOf 3 (x t)
    have hu' : u ∈ Ioc (0 : ℝ) u₀ := ⟨hut, hut0⟩
    obtain ⟨hu5, hu3, hm⟩ := S.range hu'
    obtain ⟨hyC, hsC⟩ := tube_sub S.near hu5 (hut0.trans S.u₀tube) htube
    have hyJ : y ∈ Icc ja jb := ⟨cP3_mem.1.le.trans hyC.1, hyC.2⟩
    have hy0 := J3_pos hyJ
    obtain ⟨hg, hD1, hη, -⟩ := S.R.general u hu3 y hyJ
    obtain ⟨hx1, hw', -, -⟩ := step_facts hp1 hrun hxt hut hy0 hw (by linarith) (by linarith)
      (by linarith)
    have hgam0 : 0 ≤ gam 3 u y := by
      unfold gam
      have := nN_ge_one hp1 hut hy0
      have := dDen_pos hp1 hut hy0
      positivity
    have hη0 : 0 ≤ eta 3 u y := mul_nonneg hgam0 (by linarith)
    have hηK := S.R.eta_bd u hu3 y hyJ
    have hupos : 0 < u * (1 - eta 3 u y) := mul_pos hut (by linarith)
    have hule : u * (1 - eta 3 u y) ≤ u := by nlinarith
    have hphipos : 0 < phiMap 3 u y := by
      unfold phiMap
      have : 0 < bB 3 u y := Real.rpow_pos_of_pos (by positivity) _
      have : 0 ≤ eE 3 u y := by unfold eE; positivity
      have : 0 < y ^ (conj 3 - 1) := Real.rpow_pos_of_pos hy0 _
      have : 0 < (1 - eta 3 u y) ^ ((3 - 1) / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      apply div_pos (by linarith)
      positivity
    rw [hx1, uOf_pt, wOf_pt]
    refine ⟨rfl, hupos, hule.trans hut0, ?_, ?_⟩
    · intro h0
      rw [h0, abs_zero] at hw'
      have : 0 < phiMap 3 u y * (u * (1 - eta 3 u y)) ^ (1 + (3 - 1) / 3 : ℝ) := by positivity
      linarith
    · have hy1 : yOf 3 ((1 - u * (1 - eta 3 u y)) • e1 n +
          (w + gammaStar 3 u w * dTwo 3 u w) • e2 n) = phiMap 3 u y := by
        unfold yOf
        rw [uOf_pt, wOf_pt, hw']
        have : 0 < (u * (1 - eta 3 u y)) ^ (1 + (3 - 1) / 3 : ℝ) := Real.rpow_pos_of_pos hupos _
        field_simp
      rw [hy1]
      set u' := u * (1 - eta 3 u y) with hu'def
      have hu'0 : u' ∈ Ioc (0 : ℝ) u₀ := ⟨hupos, hule.trans hut0⟩
      obtain ⟨-, hu'3, hm'⟩ := S.range hu'0
      obtain ⟨-, hfix⟩ := S.R.yStar_spec hu3 hm
      have hcon := S.R.contract hu3 hyC hsC
      rw [hfix] at hcon
      have hlipS := S.R.yStar_lip hu3 hm hu'3 hm'
      have hdu : |u - u'| = u * eta 3 u y := by
        rw [hu'def, show u - u * (1 - eta 3 u y) = u * eta 3 u y by ring, abs_of_nonneg
          (mul_nonneg hut.le hη0)]
      rw [hdu] at hlipS
      have hdr := S.drift hu'
      have hD := dP3_pos
      have hK := S.R.Kpos
      have hτ : 0 ≤ u ^ (2 * ((3 - 1) / 3) : ℝ) := Real.rpow_nonneg hut.le _
      calc |phiMap 3 u y - yStar u'|
          ≤ |phiMap 3 u y - yStar u| + |yStar u - yStar u'| := abs_sub_le _ _ _
        _ ≤ (1 - u / 8) * |y - yStar u| + K * (u * eta 3 u y) := add_le_add hcon hlipS
        _ ≤ (1 - u / 8) * (dP 3 / 2 * u) + K * (u * (K * u ^ (2 * ((3 - 1) / 3) : ℝ))) := by
            have h8 : 0 ≤ 1 - u / 8 := by linarith [hu3.2.trans S.R.u₃small]
            exact add_le_add (mul_le_mul_of_nonneg_left htube h8)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηK hut.le) hK.le)
        _ ≤ dP 3 / 2 * u' := by
            rw [hu'def]
            have : dP 3 / 2 * u * eta 3 u y ≤ dP 3 / 2 * u * (K * u ^ (2 * ((3 - 1) / 3) : ℝ)) :=
              mul_le_mul_of_nonneg_left hηK (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left hdr hut.le]

/-- The facts of every step along the run. -/
theorem Start3.facts (t : ℕ) :
    uOf (x (t + 1)) = uOf (x t) * (1 - eta 3 (uOf (x t)) (yOf 3 (x t))) ∧
    yOf 3 (x t) ∈ Icc (cP 3) jb ∧
    projObj n (x t) = uOf (x t) ^ 2 * (1 + yOf 3 (x t) ^ 2 * uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ)) ∧
    projObj n (x (t + 1)) = projObj n (x t) *
      (1 - uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) * ratio 3 (uOf (x t)) (yOf 3 (x t))) ∧
    uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) / 8 ≤ eta 3 (uOf (x t)) (yOf 3 (x t)) := by
  have hp1 : (1 : ℝ) < 3 := by norm_num
  obtain ⟨hxt, hut, hut0, hwt, htube⟩ := S.inv hrun hx0 t
  have hw : |wOf (x t)| = yOf 3 (x t) * uOf (x t) ^ (1 + (3 - 1) / 3 : ℝ) := by
    have : 0 < uOf (x t) ^ (1 + (3 - 1) / 3 : ℝ) := Real.rpow_pos_of_pos hut _
    unfold yOf
    field_simp
  have hu' : uOf (x t) ∈ Ioc (0 : ℝ) u₀ := ⟨hut, hut0⟩
  obtain ⟨hu5, hu3, hm⟩ := S.range hu'
  obtain ⟨hyC, -⟩ := tube_sub S.near hu5 (hut0.trans S.u₀tube) htube
  have hyJ : yOf 3 (x t) ∈ Icc ja jb := ⟨cP3_mem.1.le.trans hyC.1, hyC.2⟩
  have hy0 := J3_pos hyJ
  obtain ⟨hg, hD1, hη, hDen⟩ := S.R.general _ hu3 _ hyJ
  obtain ⟨hx1, -, hp0, hp1'⟩ := step_facts hp1 hrun hxt hut hy0 hw (by linarith) (by linarith)
    (by linarith)
  refine ⟨by rw [hx1, uOf_pt], hyC, hp0, hp1', ?_⟩
  -- `η ≥ u^{4/3}/8`
  have hN := nN_ge_one hp1 hut hy0
  have hDpos := dDen_pos hp1 hut hy0
  have hD2 : dDen 3 (uOf (x t)) (yOf 3 (x t)) ≤ 2 := by
    have : yOf 3 (x t) ^ (2 * conj 3 - 2) ≤ 1 := by
      rw [conj_three, show (2 * (3 / 2) - 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      exact hyC.2.trans (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))
    linarith
  have hτ : 0 ≤ uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) := Real.rpow_nonneg hut.le _
  have hgam : uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) / 2 ≤ gam 3 (uOf (x t)) (yOf 3 (x t)) := by
    unfold gam
    rw [div_le_div_iff₀ (by norm_num) hDpos]
    nlinarith
  unfold eta
  have h0 : 0 ≤ uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) / 2 := by positivity
  calc uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) / 8 =
        uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) / 2 * (1 / 4) := by ring
    _ ≤ gam 3 (uOf (x t)) (yOf 3 (x t)) * dD 3 (uOf (x t)) (yOf 3 (x t)) :=
        mul_le_mul hgam hD1 (by norm_num) (h0.trans hgam)

theorem Start3.u_lim : Tendsto (fun t => uOf (x t)) atTop (𝓝 0) := by
  have hinv := S.inv hrun hx0
  have hfacts := S.facts hrun hx0
  have hpos : ∀ t, 0 < uOf (x t) := fun t => (hinv t).2.1
  have hη : ∀ t, 0 ≤ eta 3 (uOf (x t)) (yOf 3 (x t)) := fun t =>
    le_trans (div_nonneg (Real.rpow_nonneg (hpos t).le _) (by norm_num)) (hfacts t).2.2.2.2
  have hanti : Antitone (fun t => uOf (x t)) := by
    refine antitone_nat_of_succ_le fun t => ?_
    show uOf (x (t + 1)) ≤ uOf (x t)
    rw [(hfacts t).1]
    nlinarith [hpos t, hη t]
  have hbdd : BddBelow (Set.range (fun t => uOf (x t))) :=
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ (hpos t).le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ t, uOf (x t) with hL
  have hL0 : 0 ≤ L := le_ciInf fun t => (hpos t).le
  rcases eq_or_lt_of_le hL0 with h | h
  · rw [← h] at hlim
    exact hlim
  exfalso
  have hLle : ∀ t, L ≤ uOf (x t) := fun t => ciInf_le hbdd t
  set c := L * (L ^ (2 * ((3 - 1) / 3) : ℝ) / 8) with hc
  have hc0 : 0 < c := mul_pos h (div_pos (Real.rpow_pos_of_pos h _) (by norm_num))
  have hdec : ∀ t, uOf (x (t + 1)) ≤ uOf (x t) - c := by
    intro t
    have hκ : L ^ (2 * ((3 - 1) / 3) : ℝ) ≤ uOf (x t) ^ (2 * ((3 - 1) / 3) : ℝ) :=
      Real.rpow_le_rpow hL0 (hLle t) (by norm_num)
    have hcle : c ≤ uOf (x t) * eta 3 (uOf (x t)) (yOf 3 (x t)) :=
      mul_le_mul (hLle t) (le_trans (by linarith) (hfacts t).2.2.2.2)
        (div_nonneg (Real.rpow_nonneg hL0 _) (by norm_num)) (hpos t).le
    rw [(hfacts t).1]
    nlinarith
  have hlin : ∀ t : ℕ, uOf (x t) ≤ uOf (x 0) - t * c := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := hdec t
      push_cast
      linarith
  obtain ⟨t, ht⟩ := exists_nat_gt (uOf (x 0) / c)
  have h1 := hlin t
  have h2 := hpos t
  have : uOf (x 0) < t * c := by rwa [div_lt_iff₀ hc0] at ht
  linarith

theorem Start3.y_lim : Tendsto (fun t => yOf 3 (x t)) atTop (𝓝 (cP 3)) := by
  have hinv := S.inv hrun hx0
  have hD := dP3_pos
  have hb : ∀ t, |yOf 3 (x t) - cP 3| ≤ 2 * dP 3 * uOf (x t) := by
    intro t
    obtain ⟨-, hut, hut0, -, htube⟩ := hinv t
    have hn := S.near _ (S.range ⟨hut, hut0⟩).1
    calc |yOf 3 (x t) - cP 3|
        ≤ |yOf 3 (x t) - yStar (uOf (x t))| + |yStar (uOf (x t)) - cP 3 - dP 3 * uOf (x t)| +
            |dP 3 * uOf (x t)| := by
          have := abs_sub_le (yOf 3 (x t)) (yStar (uOf (x t))) (cP 3)
          have := abs_add_le (yStar (uOf (x t)) - cP 3 - dP 3 * uOf (x t)) (dP 3 * uOf (x t))
          simp only [sub_add_cancel] at this
          linarith
      _ ≤ dP 3 / 2 * uOf (x t) + dP 3 / 2 * uOf (x t) + dP 3 * uOf (x t) := by
          rw [abs_of_pos (mul_pos hD hut)]
          linarith
      _ = 2 * dP 3 * uOf (x t) := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun t => 2 * dP 3 * uOf (x t)) (fun t => norm_nonneg _)
    (fun t => (Real.norm_eq_abs _).le.trans (hb t)) ?_
  simpa using (S.u_lim hrun hx0).const_mul (2 * dP 3)

end Run3

theorem start3_exists : ∃ u₁ > 0, ∀ u₀ ∈ Ioc (0 : ℝ) u₁, ∃ u₃ K u₅, Start3 u₃ K u₅ u₀ := by
  obtain ⟨u₃, K, R⟩ := regime3_exists
  obtain ⟨u₅, hu₅, hu₅3, hm₅, hnear⟩ := R.yStar_near
  have hD := dP3_pos
  have hK := R.Kpos
  have hjb : 0 < jb - cP 3 := by linarith [cP3_mem.2]
  refine ⟨min u₅ (min ((jb - cP 3) / (2 * dP 3))
    ((dP 3 / 2 / (8 * (K ^ 2 + dP 3 / 2 * K))) ^ (3 : ℝ))), ?_, fun u₀ hu₀ => ?_⟩
  · have : 0 < (dP 3 / 2 / (8 * (K ^ 2 + dP 3 / 2 * K))) ^ (3 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact lt_min hu₅ (lt_min (by positivity) this)
  exact ⟨u₃, K, u₅, R, hu₅3, hm₅, hnear, hu₀.1, hu₀.2.trans (min_le_left _ _),
    hu₀.2.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hu₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- **Proposition 13** for `p = 3`, in the form used for the rate. -/
theorem tracking3 (n : ℕ) : ∃ u₁ > 0, ∀ u₀ ∈ Ioc (0 : ℝ) u₁,
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
      IsELSRun (lpBall 3 (n + 2)) (projObj n) x v γ → x 0 = slowStart 3 n u₀ →
      ∃ uu yy : ℕ → ℝ, (∀ t, 0 < uu t) ∧ (∀ t, 0 < yy t) ∧
        (∀ t, projObj n (x t) = uu t ^ 2 * (1 + yy t ^ 2 * uu t ^ (2 * ((3 - 1) / 3) : ℝ))) ∧
        (∀ t, projObj n (x (t + 1)) =
          projObj n (x t) * (1 - uu t ^ (2 * ((3 - 1) / 3) : ℝ) * ratio 3 (uu t) (yy t))) ∧
        Tendsto uu atTop (𝓝 0) ∧ Tendsto yy atTop (𝓝 (cP 3)) := by
  obtain ⟨u₁, hu₁, hS⟩ := start3_exists
  refine ⟨u₁, hu₁, fun u₀ hu₀ x v γ hrun hx0 => ?_⟩
  obtain ⟨u₃, K, u₅, S⟩ := hS u₀ hu₀
  have hinv := S.inv hrun hx0
  have hfacts := S.facts hrun hx0
  refine ⟨fun t => uOf (x t), fun t => yOf 3 (x t), fun t => (hinv t).2.1, fun t => ?_,
    fun t => (hfacts t).2.2.1, fun t => (hfacts t).2.2.2.1, S.u_lim hrun hx0, S.y_lim hrun hx0⟩
  exact lt_of_lt_of_le (lt_trans ja_pos cP3_mem.1) (hfacts t).2.1.1

/-- Tracking for every `p ≥ 3`. -/
theorem tracking_ge {p : ℝ} (hp : 3 ≤ p) (n : ℕ) : ∃ u₁ > 0, ∀ u₀ ∈ Ioc (0 : ℝ) u₁,
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
      IsELSRun (lpBall p (n + 2)) (projObj n) x v γ → x 0 = slowStart p n u₀ →
      ∃ uu yy : ℕ → ℝ, (∀ t, 0 < uu t) ∧ (∀ t, 0 < yy t) ∧
        (∀ t, projObj n (x t) = uu t ^ 2 * (1 + yy t ^ 2 * uu t ^ (2 * ((p - 1) / p)))) ∧
        (∀ t, projObj n (x (t + 1)) =
          projObj n (x t) * (1 - uu t ^ (2 * ((p - 1) / p)) * ratio p (uu t) (yy t))) ∧
        Tendsto uu atTop (𝓝 0) ∧ Tendsto yy atTop (𝓝 (cP p)) := by
  rcases hp.lt_or_eq with hp | hp
  · exact tracking hp n
  · subst hp
    exact tracking3 n

end Lemmata.FWCurvatureLB

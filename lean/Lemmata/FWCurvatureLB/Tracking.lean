module

public import Lemmata.FWCurvatureLB.Track

@[expose] public section

/-!
# The slow regime is invariant for `p > 3`

See `Track.lean` for the outline.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology

variable {p : ℝ}

theorem continuousOn_rpow_J {J : Set ℝ} (hJpos : ∀ y ∈ J, 0 < y) (r : ℝ) :
    ContinuousOn (fun y : ℝ => y ^ r) J := fun y hy =>
  (Real.continuousAt_rpow_const _ _ (Or.inl (hJpos y hy).ne')).continuousWithinAt

/-- One step of a run in the slow regime, in the scaled variables. -/
theorem step_facts (hp1 : 1 < p) {n : ℕ} {x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))}
    {γ : ℕ → ℝ} (hrun : IsELSRun (lpBall p (n + 2)) (projObj n) x v γ) {t : ℕ} {u w y : ℝ}
    (hxt : x t = (1 - u) • e1 n + w • e2 n) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) (hD : 0 < dD p u y) (hη : eta p u y < 1)
    (hg : gam p u y ≤ 1) :
    x (t + 1) = (1 - u * (1 - eta p u y)) • e1 n + (w + gammaStar p u w * dTwo p u w) • e2 n ∧
    |w + gammaStar p u w * dTwo p u w| =
      phiMap p u y * (u * (1 - eta p u y)) ^ (1 + (p - 1) / p) ∧
    projObj n (x t) = u ^ 2 * (1 + y ^ 2 * u ^ (2 * ((p - 1) / p))) ∧
    projObj n (x (t + 1)) =
      projObj n (x t) * (1 - u ^ (2 * ((p - 1) / p)) * ratio p u y) := by
  have hγ : gammaStar p u w ≤ 1 := by rw [gammaStar_scaled hp1 hu hy hw]; exact hg
  obtain ⟨-, -, -, hstep⟩ := Proof.one_step n p hp1 u w hu
  obtain ⟨-, -, hx1⟩ := hstep x v γ t hrun hxt hγ
  obtain ⟨hu', hw'⟩ := next_scaled hp1 hu hy hw hD hη
  have hw2 : w ^ 2 = u ^ 2 * (y ^ 2 * u ^ (2 * ((p - 1) / p))) := by
    rw [← sq_abs, hw, mul_pow, ← Real.rpow_natCast (u ^ (1 + (p - 1) / p)),
      ← Real.rpow_mul hu.le]
    rw [show (1 + (p - 1) / p) * ((2 : ℕ) : ℝ) = 2 + 2 * ((p - 1) / p) by push_cast; ring,
      Real.rpow_add hu, Real.rpow_two]
    ring
  have hproj : ∀ a b : ℝ, projObj n ((1 - a) • e1 n + b • e2 n) = a ^ 2 + b ^ 2 := by
    intro a b
    unfold projObj
    rw [show (1 - a) • e1 n + b • e2 n - e1 n = (-a) • e1 n + b • e2 n by module, norm_sq_e]
    ring
  have hxt' : projObj n (x t) = u ^ 2 * (1 + y ^ 2 * u ^ (2 * ((p - 1) / p))) := by
    rw [hxt, hproj, hw2]
    ring
  refine ⟨by rw [← hu']; exact hx1, hw', hxt', ?_⟩
  rw [hx1, hproj, decrease_scaled hp1 hu hy hw, hxt, hproj]

/-- The slow regime: the invariant interval `J = [C_p - δ, C_p + δ]` and the bounds on it for
`u ≤ u₂`. -/
structure Regime (p δ u₂ : ℝ) : Prop where
  hp : 3 < p
  δpos : 0 < δ
  cδ : 0 < cP p - δ
  u₂pos : 0 < u₂
  zJ : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), y ^ conj p < p / 2
  lip : ∀ y₁ ∈ Set.Icc (cP p - δ) (cP p + δ), ∀ y₂ ∈ Set.Icc (cP p - δ) (cP p + δ),
    |fMap p y₁ - fMap p y₂| ≤ (p + 1) / (2 * (p - 1)) * |y₁ - y₂|
  bounds : ∀ u ∈ Set.Ioc (0 : ℝ) u₂, ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ),
    gam p u y ≤ 1 / 2 ∧ 1 / 4 ≤ dD p u y ∧ eta p u y ≤ 1 / 2 ∧
      |phiMap p u y - fMap p y| ≤ (1 - (p + 1) / (2 * (p - 1))) * δ ∧
      dDen p u y ≤ y ^ (2 * conj p - 2) + 1
  phiU : ∀ ε > 0, ∃ u₁ > 0, ∀ u ∈ Set.Ioc (0 : ℝ) u₁, ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ),
    |phiMap p u y - fMap p y| ≤ ε

theorem lam_lt_one (hp : 3 < p) : (p + 1) / (2 * (p - 1)) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

theorem lam_nonneg (hp : 3 < p) : 0 ≤ (p + 1) / (2 * (p - 1)) :=
  div_nonneg (by linarith) (by linarith)

theorem regime_exists (hp : 3 < p) : ∃ δ u₂, Regime p δ u₂ := by
  have hp1 : 1 < p := by linarith
  obtain ⟨δ, hδ, hcδ, hzJ, hlip⟩ := interval_exists hp
  have hl1 := lam_lt_one hp
  set J := Set.Icc (cP p - δ) (cP p + δ) with hJ
  have hJc : IsCompact J := isCompact_Icc
  have hJpos : ∀ y ∈ J, 0 < y := fun y hy => by linarith [hy.1]
  have hFcont : ContinuousOn (fMap p) J := fun y hy =>
    (hasDerivAt_fMap (hJpos y hy)).continuousAt.continuousWithinAt
  have hphiU := uniform_of_seq hJc hJpos (phiMap p) (fMap p) hFcont
    (fun u y y₀ hS _ _ => hS.phi_lim hp1)
  obtain ⟨u_a, hua, ha⟩ := hphiU ((1 - (p + 1) / (2 * (p - 1))) * δ) (by
    have : 0 < 1 - (p + 1) / (2 * (p - 1)) := by linarith
    positivity)
  obtain ⟨u_b, hub, hb⟩ := uniform_of_seq hJc hJpos (gam p) (fun _ => 0) continuousOn_const
    (fun u y y₀ hS _ _ => hS.gam_lim hp1) (1 / 2) (by norm_num)
  obtain ⟨u_c, huc, hc⟩ := uniform_of_seq hJc hJpos (dD p) (fun y => 1 - y ^ conj p / p)
    (continuousOn_const.sub ((continuousOn_rpow_J hJpos _).div_const p))
    (fun u y y₀ hS _ _ => hS.dD_lim (p := p)) (1 / 4) (by norm_num)
  obtain ⟨u_d, hud, hd⟩ := uniform_of_seq hJc hJpos (eta p) (fun _ => 0) continuousOn_const
    (fun u y y₀ hS _ _ => hS.eta_lim hp1) (1 / 2) (by norm_num)
  obtain ⟨u_e, hue, he⟩ := uniform_of_seq hJc hJpos (dDen p) (fun y => y ^ (2 * conj p - 2))
    (continuousOn_rpow_J hJpos _) (fun u y y₀ hS _ _ => hS.dDen_lim hp1) 1 one_pos
  refine ⟨δ, min (min u_a u_b) (min (min u_c u_d) u_e),
    ⟨hp, hδ, hcδ, by positivity, hzJ, hlip, fun u hu y hy => ?_, hphiU⟩⟩
  obtain ⟨hu0, hu1⟩ := hu
  have h1 := hb u ⟨hu0, hu1.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ y hy
  have h2 := hc u ⟨hu0, hu1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))⟩ y hy
  have h3 := hd u ⟨hu0, hu1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))⟩ y hy
  have h4 := ha u ⟨hu0, hu1.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ y hy
  have h5 := he u ⟨hu0, hu1.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ y hy
  have hz := hzJ y hy
  have hpz : y ^ conj p / p < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨by linarith [(le_abs_self _).trans h1], ?_, by linarith [(le_abs_self _).trans h3],
    h4, by linarith [(le_abs_self _).trans h5]⟩
  have := neg_abs_le (dD p u y - (1 - y ^ conj p / p))
  linarith

/-- `u = 1 - x₁`. -/
def uOf {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ := 1 - x 0

/-- `w = x₂`. -/
def wOf {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ := x 1

/-- The scaled variable `y = |w|/u^{1+α}`. -/
noncomputable def yOf (p : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  |wOf x| / uOf x ^ (1 + (p - 1) / p)

theorem uOf_pt {n : ℕ} (u w : ℝ) : uOf ((1 - u) • e1 n + w • e2 n) = u := by
  unfold uOf
  rw [pt_apply0]
  ring

theorem wOf_pt {n : ℕ} (u w : ℝ) : wOf ((1 - u) • e1 n + w • e2 n) = w := by
  unfold wOf
  rw [pt_apply1]

/-- The invariant of the slow regime along a run from the slow start. -/
theorem regime_inv {δ u₂ : ℝ} (R : Regime p δ u₂) {n : ℕ} {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hu₀2 : u₀ ≤ u₂) (hu₀s : u₀ ≤ δ / (|dP p| + 1))
    {x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {γ : ℕ → ℝ}
    (hrun : IsELSRun (lpBall p (n + 2)) (projObj n) x v γ) (hx0 : x 0 = slowStart p n u₀) :
    ∀ t, x t = (1 - uOf (x t)) • e1 n + wOf (x t) • e2 n ∧ 0 < uOf (x t) ∧
      uOf (x t) ≤ u₀ ∧ wOf (x t) ≠ 0 ∧ yOf p (x t) ∈ Set.Icc (cP p - δ) (cP p + δ) := by
  have hp1 : 1 < p := by linarith [R.hp]
  have hl0 := lam_nonneg R.hp
  have hJpos : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), 0 < y := fun y hy => by linarith [hy.1, R.cδ]
  intro t
  induction t with
  | zero =>
    have hy0 : cP p + dP p * u₀ ∈ Set.Icc (cP p - δ) (cP p + δ) := by
      have : |dP p * u₀| ≤ δ := by
        rw [abs_mul, abs_of_pos hu₀]
        calc |dP p| * u₀ ≤ |dP p| * (δ / (|dP p| + 1)) :=
              mul_le_mul_of_nonneg_left hu₀s (abs_nonneg _)
          _ ≤ δ := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [abs_nonneg (dP p), R.δpos]
      constructor <;> linarith [abs_le.mp this]
    have hy0pos := hJpos _ hy0
    have hW : 0 < (cP p + dP p * u₀) * u₀ ^ (1 + (p - 1) / p) := by positivity
    have hx0' : x 0 = (1 - u₀) • e1 n + ((cP p + dP p * u₀) * u₀ ^ (1 + (p - 1) / p)) • e2 n :=
      hx0
    rw [hx0', uOf_pt, wOf_pt]
    refine ⟨rfl, hu₀, le_rfl, hW.ne', ?_⟩
    have : yOf p ((1 - u₀) • e1 n + ((cP p + dP p * u₀) * u₀ ^ (1 + (p - 1) / p)) • e2 n) =
        cP p + dP p * u₀ := by
      unfold yOf
      rw [uOf_pt, wOf_pt, abs_of_pos hW]
      have : 0 < u₀ ^ (1 + (p - 1) / p) := Real.rpow_pos_of_pos hu₀ _
      field_simp
    rw [this]
    exact hy0
  | succ t ih =>
    obtain ⟨hxt, hut, hut0, hwt, hyt⟩ := ih
    have hw : |wOf (x t)| = yOf p (x t) * uOf (x t) ^ (1 + (p - 1) / p) := by
      have : 0 < uOf (x t) ^ (1 + (p - 1) / p) := Real.rpow_pos_of_pos hut _
      unfold yOf
      field_simp
    set u := uOf (x t)
    set w := wOf (x t)
    set y := yOf p (x t)
    have hy := hJpos y hyt
    obtain ⟨hg, hD1, hη, hφ, -⟩ := R.bounds u ⟨hut, hut0.trans hu₀2⟩ y hyt
    obtain ⟨hx1, hw', -, -⟩ := step_facts hp1 hrun hxt hut hy hw (by linarith) (by linarith)
      (by linarith)
    have hgam0 : 0 ≤ gam p u y := by
      unfold gam
      have := nN_ge_one hp1 hut hy
      have := dDen_pos hp1 hut hy
      positivity
    have hη0 : 0 ≤ eta p u y := mul_nonneg hgam0 (by linarith)
    have hupos : 0 < u * (1 - eta p u y) := mul_pos hut (by linarith)
    have hphipos : 0 < phiMap p u y := by
      unfold phiMap
      have : 0 < bB p u y := Real.rpow_pos_of_pos (by positivity) _
      have : 0 ≤ eE p u y := by unfold eE; positivity
      have : 0 < y ^ (conj p - 1) := Real.rpow_pos_of_pos hy _
      have : 0 < (1 - eta p u y) ^ ((p - 1) / p) := Real.rpow_pos_of_pos (by linarith) _
      apply div_pos (by linarith)
      positivity
    rw [hx1, uOf_pt, wOf_pt]
    refine ⟨rfl, hupos, by nlinarith, ?_, ?_⟩
    · intro h0
      rw [h0, abs_zero] at hw'
      have : 0 < phiMap p u y * (u * (1 - eta p u y)) ^ (1 + (p - 1) / p) := by positivity
      linarith
    · have hy1 : yOf p ((1 - u * (1 - eta p u y)) • e1 n +
          (w + gammaStar p u w * dTwo p u w) • e2 n) = phiMap p u y := by
        unfold yOf
        rw [uOf_pt, wOf_pt, hw']
        have : 0 < (u * (1 - eta p u y)) ^ (1 + (p - 1) / p) := Real.rpow_pos_of_pos hupos _
        field_simp
      rw [hy1]
      have hFy : |fMap p y - cP p| ≤ (p + 1) / (2 * (p - 1)) * δ := by
        have := R.lip y hyt (cP p) ⟨by linarith [R.δpos], by linarith [R.δpos]⟩
        rw [fMap_cP hp1] at this
        have hyd : |y - cP p| ≤ δ := abs_le.mpr ⟨by linarith [hyt.1], by linarith [hyt.2]⟩
        exact this.trans (mul_le_mul_of_nonneg_left hyd hl0)
      have : |phiMap p u y - cP p| ≤ δ := by
        calc |phiMap p u y - cP p| ≤ |phiMap p u y - fMap p y| + |fMap p y - cP p| :=
              abs_sub_le _ _ _
          _ ≤ (1 - (p + 1) / (2 * (p - 1))) * δ + (p + 1) / (2 * (p - 1)) * δ := add_le_add hφ hFy
          _ = δ := by ring
      constructor <;> linarith [abs_le.mp this]

section Run

variable {δ u₂ : ℝ} (R : Regime p δ u₂) {n : ℕ} {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₀2 : u₀ ≤ u₂)
  (hu₀s : u₀ ≤ δ / (|dP p| + 1)) {x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))} {γ : ℕ → ℝ}
  (hrun : IsELSRun (lpBall p (n + 2)) (projObj n) x v γ) (hx0 : x 0 = slowStart p n u₀)
include R hu₀ hu₀2 hu₀s hrun hx0

theorem regime_facts (t : ℕ) :
    uOf (x (t + 1)) = uOf (x t) * (1 - eta p (uOf (x t)) (yOf p (x t))) ∧
    yOf p (x (t + 1)) = phiMap p (uOf (x t)) (yOf p (x t)) ∧
    projObj n (x t) = uOf (x t) ^ 2 * (1 + yOf p (x t) ^ 2 * uOf (x t) ^ (2 * ((p - 1) / p))) ∧
    projObj n (x (t + 1)) = projObj n (x t) *
      (1 - uOf (x t) ^ (2 * ((p - 1) / p)) * ratio p (uOf (x t)) (yOf p (x t))) ∧
    0 ≤ eta p (uOf (x t)) (yOf p (x t)) ∧ eta p (uOf (x t)) (yOf p (x t)) ≤ 1 / 2 := by
  have hp1 : 1 < p := by linarith [R.hp]
  have hJpos : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), 0 < y := fun y hy => by linarith [hy.1, R.cδ]
  obtain ⟨hxt, hut, hut0, hwt, hyt⟩ := regime_inv R hu₀ hu₀2 hu₀s hrun hx0 t
  have hw : |wOf (x t)| = yOf p (x t) * uOf (x t) ^ (1 + (p - 1) / p) := by
    have : 0 < uOf (x t) ^ (1 + (p - 1) / p) := Real.rpow_pos_of_pos hut _
    unfold yOf
    field_simp
  have hy := hJpos _ hyt
  obtain ⟨hg, hD1, hη, -, -⟩ := R.bounds _ ⟨hut, hut0.trans hu₀2⟩ _ hyt
  obtain ⟨hx1, hw', hp0, hp1'⟩ := step_facts hp1 hrun hxt hut hy hw (by linarith) (by linarith)
    (by linarith)
  have hgam0 : 0 ≤ gam p (uOf (x t)) (yOf p (x t)) := by
    unfold gam
    have := nN_ge_one hp1 hut hy
    have := dDen_pos hp1 hut hy
    positivity
  have hupos : 0 < uOf (x t) * (1 - eta p (uOf (x t)) (yOf p (x t))) := mul_pos hut (by linarith)
  refine ⟨by rw [hx1, uOf_pt], ?_, hp0, hp1', mul_nonneg hgam0 (by linarith), hη⟩
  have hdef : yOf p (x (t + 1)) = |wOf (x (t + 1))| / uOf (x (t + 1)) ^ (1 + (p - 1) / p) := rfl
  rw [hdef, hx1, uOf_pt, wOf_pt, hw']
  have : 0 < (uOf (x t) * (1 - eta p (uOf (x t)) (yOf p (x t)))) ^ (1 + (p - 1) / p) :=
    Real.rpow_pos_of_pos hupos _
  field_simp

theorem regime_u_lim : Tendsto (fun t => uOf (x t)) atTop (𝓝 0) := by
  have hp1 : 1 < p := by linarith [R.hp]
  have hinv := regime_inv R hu₀ hu₀2 hu₀s hrun hx0
  have hfacts := regime_facts R hu₀ hu₀2 hu₀s hrun hx0
  have hpos : ∀ t, 0 < uOf (x t) := fun t => (hinv t).2.1
  have hJpos : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), 0 < y := fun y hy => by linarith [hy.1, R.cδ]
  have hypos : ∀ t, 0 < yOf p (x t) := fun t => hJpos _ (hinv t).2.2.2.2
  have hanti : Antitone (fun t => uOf (x t)) := by
    refine antitone_nat_of_succ_le fun t => ?_
    obtain ⟨h1, -, -, -, h5, -⟩ := hfacts t
    show uOf (x (t + 1)) ≤ uOf (x t)
    rw [h1]
    nlinarith [hpos t]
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
  have hcd : 0 < cP p + δ := by linarith [R.cδ, R.δpos]
  set Dm := (cP p + δ) ^ (2 * conj p - 2) + 1 with hDm
  have hDm0 : 0 < Dm := by
    have := Real.rpow_nonneg hcd.le (2 * conj p - 2)
    linarith
  have hκ0 : 0 < 2 * ((p - 1) / p) := kappa_pos hp1
  set c := L * L ^ (2 * ((p - 1) / p)) / (4 * Dm) with hc
  have hc0 : 0 < c := div_pos (mul_pos h (Real.rpow_pos_of_pos h _)) (by linarith)
  have hdec : ∀ t, uOf (x (t + 1)) ≤ uOf (x t) - c := by
    intro t
    have hyt := (hinv t).2.2.2.2
    obtain ⟨hg, hD1, hη, -, hDen⟩ := R.bounds _ ⟨hpos t, (hinv t).2.2.1.trans hu₀2⟩ _ hyt
    have hq := conj_gt_one hp1
    have hy2 : yOf p (x t) ^ (2 * conj p - 2) ≤ (cP p + δ) ^ (2 * conj p - 2) :=
      Real.rpow_le_rpow (hypos t).le hyt.2 (by linarith)
    have hDpos := dDen_pos hp1 (hpos t) (hypos t)
    have hN := nN_ge_one hp1 (hpos t) (hypos t)
    have hκ : L ^ (2 * ((p - 1) / p)) ≤ uOf (x t) ^ (2 * ((p - 1) / p)) :=
      Real.rpow_le_rpow hL0 (hLle t) hκ0.le
    have huκ : 0 ≤ uOf (x t) ^ (2 * ((p - 1) / p)) := Real.rpow_nonneg (hpos t).le _
    have hgam : uOf (x t) ^ (2 * ((p - 1) / p)) / Dm ≤ gam p (uOf (x t)) (yOf p (x t)) := by
      unfold gam
      rw [div_le_div_iff₀ hDm0 hDpos]
      have hle : dDen p (uOf (x t)) (yOf p (x t)) ≤ Dm := by linarith
      calc uOf (x t) ^ (2 * ((p - 1) / p)) * dDen p (uOf (x t)) (yOf p (x t))
          ≤ uOf (x t) ^ (2 * ((p - 1) / p)) * Dm := mul_le_mul_of_nonneg_left hle huκ
        _ ≤ uOf (x t) ^ (2 * ((p - 1) / p)) * nN p (uOf (x t)) (yOf p (x t)) * Dm := by
            have : Dm ≤ nN p (uOf (x t)) (yOf p (x t)) * Dm := le_mul_of_one_le_left hDm0.le hN
            nlinarith [mul_le_mul_of_nonneg_left this huκ]
    have heta : uOf (x t) ^ (2 * ((p - 1) / p)) / (4 * Dm) ≤ eta p (uOf (x t)) (yOf p (x t)) := by
      unfold eta
      have h0 : 0 ≤ uOf (x t) ^ (2 * ((p - 1) / p)) / Dm := div_nonneg huκ hDm0.le
      calc uOf (x t) ^ (2 * ((p - 1) / p)) / (4 * Dm) =
            uOf (x t) ^ (2 * ((p - 1) / p)) / Dm * (1 / 4) := by
            field_simp
        _ ≤ gam p (uOf (x t)) (yOf p (x t)) * dD p (uOf (x t)) (yOf p (x t)) :=
            mul_le_mul hgam hD1 (by norm_num) (le_trans h0 hgam)
    have hcle : c ≤ uOf (x t) * eta p (uOf (x t)) (yOf p (x t)) := by
      calc c = L * (L ^ (2 * ((p - 1) / p)) / (4 * Dm)) := by rw [hc]; ring
        _ ≤ uOf (x t) * (uOf (x t) ^ (2 * ((p - 1) / p)) / (4 * Dm)) :=
            mul_le_mul (hLle t) (div_le_div_of_nonneg_right hκ (by linarith))
              (div_nonneg (Real.rpow_nonneg hL0 _) (by linarith)) (hpos t).le
        _ ≤ uOf (x t) * eta p (uOf (x t)) (yOf p (x t)) :=
            mul_le_mul_of_nonneg_left heta (hpos t).le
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

theorem regime_y_lim : Tendsto (fun t => yOf p (x t)) atTop (𝓝 (cP p)) := by
  have hp1 : 1 < p := by linarith [R.hp]
  have hinv := regime_inv R hu₀ hu₀2 hu₀s hrun hx0
  have hfacts := regime_facts R hu₀ hu₀2 hu₀s hrun hx0
  have hulim := regime_u_lim R hu₀ hu₀2 hu₀s hrun hx0
  have hl0 := lam_nonneg R.hp
  have hl1 := lam_lt_one R.hp
  set e : ℕ → ℝ := fun t => |yOf p (x t) - cP p| with he
  set b : ℕ → ℝ := fun t => |phiMap p (uOf (x t)) (yOf p (x t)) - fMap p (yOf p (x t))| with hb
  have hcJ : cP p ∈ Set.Icc (cP p - δ) (cP p + δ) := ⟨by linarith [R.δpos], by linarith [R.δpos]⟩
  have hrec : ∀ t, e (t + 1) ≤ (p + 1) / (2 * (p - 1)) * e t + b t := by
    intro t
    have hyt := (hinv t).2.2.2.2
    have h1 := R.lip _ hyt _ hcJ
    rw [fMap_cP hp1] at h1
    simp only [he, hb]
    rw [(hfacts t).2.1]
    calc |phiMap p (uOf (x t)) (yOf p (x t)) - cP p| ≤
          |phiMap p (uOf (x t)) (yOf p (x t)) - fMap p (yOf p (x t))| +
            |fMap p (yOf p (x t)) - cP p| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have hb0 : Tendsto b atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u₁, hu₁, hφ⟩ := R.phiU (ε / 2) (by positivity)
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hulim) u₁ hu₁
    refine ⟨T, fun t ht => ?_⟩
    have hut := (hinv t).2.1
    have h1 := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_pos hut] at h1
    have := hφ _ ⟨hut, h1.le⟩ _ (hinv t).2.2.2.2
    rw [Real.dist_eq, sub_zero, abs_abs]
    linarith
  have := tendsto_zero_of_contract (e := e) (b := b) hl0 hl1
    (fun t => abs_nonneg (yOf p (x t) - cP p)) hb0 hrec
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [he, Real.norm_eq_abs] using this

end Run

theorem tracking (hp : 3 < p) (n : ℕ) : ∃ u₁ > 0, ∀ u₀ ∈ Set.Ioc (0 : ℝ) u₁,
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
      IsELSRun (lpBall p (n + 2)) (projObj n) x v γ → x 0 = slowStart p n u₀ →
      ∃ uu yy : ℕ → ℝ, (∀ t, 0 < uu t) ∧ (∀ t, 0 < yy t) ∧
        (∀ t, projObj n (x t) = uu t ^ 2 * (1 + yy t ^ 2 * uu t ^ (2 * ((p - 1) / p)))) ∧
        (∀ t, projObj n (x (t + 1)) =
          projObj n (x t) * (1 - uu t ^ (2 * ((p - 1) / p)) * ratio p (uu t) (yy t))) ∧
        Tendsto uu atTop (𝓝 0) ∧ Tendsto yy atTop (𝓝 (cP p)) := by
  obtain ⟨δ, u₂, R⟩ := regime_exists hp
  refine ⟨min u₂ (δ / (|dP p| + 1)), lt_min R.u₂pos (by have := R.δpos; positivity),
    fun u₀ hu₀ x v γ hrun hx0 => ?_⟩
  have hu₀2 : u₀ ≤ u₂ := hu₀.2.trans (min_le_left _ _)
  have hu₀s : u₀ ≤ δ / (|dP p| + 1) := hu₀.2.trans (min_le_right _ _)
  have hinv := regime_inv R hu₀.1 hu₀2 hu₀s hrun hx0
  have hfacts := regime_facts R hu₀.1 hu₀2 hu₀s hrun hx0
  have hJpos : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), 0 < y := fun y hy => by linarith [hy.1, R.cδ]
  exact ⟨fun t => uOf (x t), fun t => yOf p (x t), fun t => (hinv t).2.1,
    fun t => hJpos _ (hinv t).2.2.2.2, fun t => (hfacts t).2.2.1, fun t => (hfacts t).2.2.2.1,
    regime_u_lim R hu₀.1 hu₀2 hu₀s hrun hx0, regime_y_lim R hu₀.1 hu₀2 hu₀s hrun hx0⟩

end Lemmata.FWCurvatureLB

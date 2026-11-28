module

public import Lemmata.FWCurvatureLB.ThreeCurve

@[expose] public section

/-!
# The case `p = 3`: the fixed-point curve (Proposition 10)

For small `u`, `Φ(u, ·) - id` is continuous and strictly decreasing on `J₃`, positive at the left
end and negative at the right end, so it has a unique zero `y*(u)`. Since `Φ(u, ·) - id` has slope
at most `-3/2` and `Φ` is Lipschitz in `u`, the curve `y*` is Lipschitz. Writing
`F(y*) - F(C₃) = s(y*)(y* - C₃)` with the slope `s → F'(C₃) = -1`, the fixed-point equation gives
`(y* - C₃)(1 - s) = u Γᵥ R + F(y*)(R - 1)`, hence `(y*(u) - C₃)/u → Γᵥ(1, C₃^{1/2})/2 = D₃`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology Set

theorem fMap3_strictAnti : StrictAntiOn (fMap 3) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro y hy
    exact (hasDerivAt_fMap (p := 3) hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_fMap (p := 3) hy).deriv, conj_three]
    have : 0 ≤ y ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hy.le _
    nlinarith

theorem fMap3_cP : fMap 3 (cP 3) = cP 3 := fMap_cP (by norm_num)

theorem margin_a : ja < fMap 3 ja := by
  have hC := cP3_mem
  have := fMap3_strictAnti (show ja ∈ Ioi 0 from ja_pos) (show cP 3 ∈ Ioi 0 from
    lt_trans ja_pos hC.1) hC.1
  rw [fMap3_cP] at this
  linarith [hC.1]

theorem margin_b : fMap 3 jb < jb := by
  have hC := cP3_mem
  have hc0 : 0 < cP 3 := lt_trans ja_pos hC.1
  have := fMap3_strictAnti (show cP 3 ∈ Ioi 0 from hc0) (show jb ∈ Ioi 0 from hc0.trans hC.2) hC.2
  rw [fMap3_cP] at this
  linarith [hC.2]

/-- The margin `min(F(a) - a, b - F(b))` at the ends of `J₃`. -/
noncomputable def marg : ℝ := min (fMap 3 ja - ja) (jb - fMap 3 jb)

theorem marg_pos : 0 < marg := lt_min (by linarith [margin_a]) (by linarith [margin_b])

open Classical in
/-- The fixed point of `Φ(u, ·)` in `J₃` (Proposition 10), when it exists. -/
noncomputable def yStar (u : ℝ) : ℝ :=
  if h : ∃ y ∈ Icc ja jb, phiMap 3 u y = y then Classical.choose h else cP 3

theorem tendsto_div_gen {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun x => f x / g x) l (𝓝 (a / b)) := hf.div hg hb

open Classical in
/-- The slope of `F` at `C₃`, extended by `F'(C₃) = -1`. -/
noncomputable def sF (y : ℝ) : ℝ :=
  if y = cP 3 then -1 else (fMap 3 y - fMap 3 (cP 3)) / (y - cP 3)

theorem hasDerivAt_fMap3_cP : HasDerivAt (fMap 3) (-1) (cP 3) := by
  have hc0 : 0 < cP 3 := lt_trans ja_pos cP3_mem.1
  have h := hasDerivAt_fMap (p := 3) hc0
  convert h using 1
  rw [conj_three, Real.rpow_neg hc0.le, cP3_rpow]
  norm_num

theorem sF_tendsto : Tendsto sF (𝓝 (cP 3)) (𝓝 (-1)) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_fMap3_cP
  rw [← nhdsNE_sup_pure (cP 3)]
  apply Tendsto.sup
  · refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ cP 3 := hy
    simp only [sF, hy', ite_false, slope_def_field]
  · rw [tendsto_pure_left]
    intro t ht
    simp only [sF, ite_true]
    exact mem_of_mem_nhds ht

theorem sF_spec (y : ℝ) : fMap 3 y - cP 3 = sF y * (y - cP 3) := by
  unfold sF
  split_ifs with h
  · rw [h, fMap3_cP]
    ring
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h), fMap3_cP]

theorem gamV_cP_half : gamV 1 (cP 3 ^ (1 / 2 : ℝ)) / 2 = dP 3 := by
  have hc0 : 0 < cP 3 := lt_trans ja_pos cP3_mem.1
  have h5 : (cP 3 ^ (1 / 2 : ℝ)) ^ 5 = (cP 3 ^ (1 / 2 : ℝ)) ^ 2 * (cP 3 ^ (1 / 2 : ℝ)) ^ 3 := by
    ring
  unfold gamV dP
  rw [h5, sqrt_pow2 hc0, sqrt_pow3 hc0, cP3_rpow]
  norm_num
  ring

section Star

variable {u₃ K : ℝ} (R : Regime3 u₃ K)
include R

theorem Regime3.continuousOn {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) :
    ContinuousOn (fun y => phiMap 3 u y) (Icc ja jb) := by
  have hL : LipschitzOnWith (Real.toNNReal (2 + K ^ 2)) (fun y => phiMap 3 u y) (Icc ja jb) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy y' hy'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact R.lip hu hy hy'
  exact hL.continuousOn

theorem Regime3.exists_fixed {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hm : (5 / 4 + 2 * K) * u < marg) :
    ∃ y ∈ Icc ja jb, phiMap 3 u y = y := by
  have hab : ja ≤ jb := (cP3_mem.1.trans cP3_mem.2).le
  have hc : ContinuousOn (fun y => phiMap 3 u y - y) (Icc ja jb) :=
    (R.continuousOn hu).sub continuousOn_id
  have ha := R.close hu ⟨le_rfl, hab⟩
  have hb := R.close hu ⟨hab, le_rfl⟩
  have hma : marg ≤ fMap 3 ja - ja := min_le_left _ _
  have hmb : marg ≤ jb - fMap 3 jb := min_le_right _ _
  have h1 : 0 ≤ phiMap 3 u ja - ja := by
    have := neg_abs_le (phiMap 3 u ja - fMap 3 ja)
    linarith
  have h2 : phiMap 3 u jb - jb ≤ 0 := by
    have := le_abs_self (phiMap 3 u jb - fMap 3 jb)
    linarith
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hab hc ⟨h2, h1⟩
  exact ⟨y, hy, by simp only at hy0; linarith⟩

theorem Regime3.fixed_unique {u y y' : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hy : y ∈ Icc ja jb)
    (hy' : y' ∈ Icc ja jb) (hf : phiMap 3 u y = y) (hf' : phiMap 3 u y' = y') : y = y' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := R.decr hu hy' hy h
    linarith
  · have := R.decr hu hy hy' h
    linarith

theorem Regime3.yStar_spec {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hm : (5 / 4 + 2 * K) * u < marg) :
    yStar u ∈ Icc ja jb ∧ phiMap 3 u (yStar u) = yStar u := by
  have h := R.exists_fixed hu hm
  unfold yStar
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The fixed-point curve is Lipschitz. -/
theorem Regime3.yStar_lip {u u' : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hm : (5 / 4 + 2 * K) * u < marg)
    (hu' : u' ∈ Ioc (0 : ℝ) u₃) (hm' : (5 / 4 + 2 * K) * u' < marg) :
    |yStar u - yStar u'| ≤ K * |u - u'| := by
  obtain ⟨hY, hfY⟩ := R.yStar_spec hu hm
  obtain ⟨hY', hfY'⟩ := R.yStar_spec hu' hm'
  set Y := yStar u
  set Y' := yStar u'
  have hlip := R.phi_lip u hu u' hu' Y hY
  -- `G(y) = Φ(u', y) - y` has slope at most `-3/2`
  have key : |Y - Y'| ≤ |(phiMap 3 u' Y - Y) - (phiMap 3 u' Y' - Y')| := by
    rcases lt_trichotomy Y' Y with h | h | h
    · have := R.decr hu' hY hY' h
      rw [abs_of_pos (by linarith : 0 < Y - Y'), abs_of_neg (by linarith)]
      linarith
    · rw [h, sub_self, abs_zero]
      exact abs_nonneg _
    · have := R.decr hu' hY' hY h
      rw [abs_of_neg (by linarith : Y - Y' < 0), abs_of_pos (by linarith)]
      linarith
  rw [hfY', sub_self, sub_zero] at key
  calc |Y - Y'| ≤ |phiMap 3 u' Y - Y| := key
    _ = |phiMap 3 u Y - phiMap 3 u' Y| := by rw [hfY, abs_sub_comm]
    _ ≤ K * |u - u'| := hlip

theorem Regime3.yStar_tendsto : Tendsto yStar (𝓝[>] 0) (𝓝 (cP 3)) := by
  have hC := cP3_mem
  have hc0 : 0 < cP 3 := lt_trans ja_pos hC.1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' := min ε (min (cP 3 - ja) (jb - cP 3)) / 2 with hε'
  have hε'0 : 0 < ε' := by
    have : 0 < min ε (min (cP 3 - ja) (jb - cP 3)) :=
      lt_min hε (lt_min (by linarith [hC.1]) (by linarith [hC.2]))
    positivity
  have hε'1 : ε' < ε := by
    have := min_le_left ε (min (cP 3 - ja) (jb - cP 3))
    linarith
  have hε'2 : ε' < cP 3 - ja := by
    have := min_le_right ε (min (cP 3 - ja) (jb - cP 3))
    have := min_le_left (cP 3 - ja) (jb - cP 3)
    linarith
  have hε'3 : ε' < jb - cP 3 := by
    have := min_le_right ε (min (cP 3 - ja) (jb - cP 3))
    have := min_le_right (cP 3 - ja) (jb - cP 3)
    linarith
  have hlo : cP 3 - ε' ∈ Icc ja jb := ⟨by linarith, by linarith⟩
  have hhi : cP 3 + ε' ∈ Icc ja jb := ⟨by linarith, by linarith⟩
  have hFlo : cP 3 < fMap 3 (cP 3 - ε') := by
    have := fMap3_strictAnti (show cP 3 - ε' ∈ Ioi 0 by
      simp only [mem_Ioi]; linarith [ja_pos]) (show cP 3 ∈ Ioi 0 from hc0) (by linarith)
    rwa [fMap3_cP] at this
  have hFhi : fMap 3 (cP 3 + ε') < cP 3 := by
    have := fMap3_strictAnti (show cP 3 ∈ Ioi 0 from hc0) (show cP 3 + ε' ∈ Ioi 0 by
      simp only [mem_Ioi]; linarith) (by linarith)
    rwa [fMap3_cP] at this
  set m := min (fMap 3 (cP 3 - ε') - (cP 3 - ε')) ((cP 3 + ε') - fMap 3 (cP 3 + ε')) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hKc : 0 < 5 / 4 + 2 * K := by linarith [R.Kpos]
  refine ⟨min u₃ (min (marg / (5 / 4 + 2 * K)) (m / (5 / 4 + 2 * K))), by
    have := marg_pos; have := R.u₃pos; positivity, fun u hu hd => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu] at hd
  have hu3 : u ∈ Ioc (0 : ℝ) u₃ := ⟨hu, (lt_of_lt_of_le hd (min_le_left _ _)).le⟩
  have hmarg : (5 / 4 + 2 * K) * u < marg := by
    have := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))
    rwa [lt_div_iff₀ hKc, mul_comm] at this
  have hmu : (5 / 4 + 2 * K) * u < m := by
    have := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ hKc, mul_comm] at this
  obtain ⟨hY, hfY⟩ := R.yStar_spec hu3 hmarg
  -- the signs of `Φ(u, ·) - id` at `C₃ ∓ ε'`
  have h1 : 0 < phiMap 3 u (cP 3 - ε') - (cP 3 - ε') := by
    have := neg_abs_le (phiMap 3 u (cP 3 - ε') - fMap 3 (cP 3 - ε'))
    have := R.close hu3 hlo
    have := min_le_left (fMap 3 (cP 3 - ε') - (cP 3 - ε')) ((cP 3 + ε') - fMap 3 (cP 3 + ε'))
    linarith
  have h2 : phiMap 3 u (cP 3 + ε') - (cP 3 + ε') < 0 := by
    have := le_abs_self (phiMap 3 u (cP 3 + ε') - fMap 3 (cP 3 + ε'))
    have := R.close hu3 hhi
    have := min_le_right (fMap 3 (cP 3 - ε') - (cP 3 - ε')) ((cP 3 + ε') - fMap 3 (cP 3 + ε'))
    linarith
  have hlow : cP 3 - ε' < yStar u := by
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h | h
    · rw [h] at hfY
      linarith
    · have := R.decr hu3 hlo hY h
      linarith
  have hhigh : yStar u < cP 3 + ε' := by
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h | h
    · rw [← h] at hfY
      linarith
    · have := R.decr hu3 hY hhi h
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem Regime3.ratio_tendsto :
    Tendsto (fun u => (yStar u - cP 3) / u) (𝓝[>] 0) (𝓝 (dP 3)) := by
  have hc0 : 0 < cP 3 := lt_trans ja_pos cP3_mem.1
  have hY := R.yStar_tendsto
  have hu0 : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hKc : 0 < 5 / 4 + 2 * K := by linarith [R.Kpos]
  -- eventually in the admissible range
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioc (0 : ℝ) u₃ ∧ (5 / 4 + 2 * K) * u < marg := by
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < min u₃ (marg / (5 / 4 + 2 * K)) :=
      hu0.eventually (gt_mem_nhds (by have := marg_pos; have := R.u₃pos; positivity))
    filter_upwards [h1, self_mem_nhdsWithin] with u h1 h2
    refine ⟨⟨h2, (lt_of_lt_of_le h1 (min_le_left _ _)).le⟩, ?_⟩
    have := lt_of_lt_of_le h1 (min_le_right _ _)
    rwa [lt_div_iff₀ hKc, mul_comm] at this
  -- the factors
  have hcT : Tendsto (fun u => c3 u (yStar u)) (𝓝[>] 0) (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hY.rpow_const (p := 3 / 2)
      (Or.inl hc0.ne')).mul hu0)).rpow_const (p := 1 / 3) (Or.inl (by norm_num))
    simpa [c3] using this
  have hYh : Tendsto (fun u => yStar u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 (cP 3 ^ (1 / 2 : ℝ))) :=
    hY.rpow_const (Or.inl hc0.ne')
  have hA : Tendsto (fun u => gamV (c3 u (yStar u)) (yStar u ^ (1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (gamV 1 (cP 3 ^ (1 / 2 : ℝ)))) := by
    unfold gamV
    have hD : Tendsto (fun u => c3 u (yStar u) ^ 2 + c3 u (yStar u) + 1) (𝓝[>] 0)
        (𝓝 ((1 : ℝ) ^ 2 + 1 + 1)) := ((hcT.pow 2).add hcT).add tendsto_const_nhds
    exact (tendsto_div_gen (hYh.pow 2) hD (by norm_num)).add (tendsto_div_gen ((hYh.pow 5).mul
      (hcT.add (tendsto_const_nhds (x := (2 : ℝ))))) ((tendsto_const_nhds (x := (3 : ℝ))).mul
        (hD.pow 2)) (by norm_num))
  have hτ : Tendsto (fun u : ℝ => u ^ (2 * ((3 - 1) / 3) : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    hu0.rpow_const_nhds_zero (by norm_num)
  have hB1 : Tendsto (fun u => rr3 u (yStar u) - 1) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hτ.const_mul K)
    filter_upwards [hev] with u hu
    rw [Real.norm_eq_abs]
    exact R.rr_one u hu.1 _ (R.yStar_spec hu.1 hu.2).1
  have hB : Tendsto (fun u => rr3 u (yStar u)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hB1.add_const 1
  have hE : Tendsto (fun u => fMap 3 (yStar u) * (rr3 u (yStar u) - 1) / u) (𝓝[>] 0) (𝓝 0) := by
    have h13 : Tendsto (fun u : ℝ => 2 * K * u ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hu0.rpow_const_nhds_zero (p := 1 / 3) (by norm_num)).const_mul (2 * K)
    apply squeeze_zero_norm' _ h13
    filter_upwards [hev] with u hu
    have hyJ := (R.yStar_spec hu.1 hu.2).1
    have hF := fMap3_bound hyJ
    have hR := R.rr_one u hu.1 _ hyJ
    have hsplit : u ^ (2 * ((3 - 1) / 3) : ℝ) = u * u ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hu.1.1.le (by norm_num)]
      norm_num
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hu.1.1, div_le_iff₀ hu.1.1]
    calc |fMap 3 (yStar u)| * |rr3 u (yStar u) - 1| ≤ 2 * (K * u ^ (2 * ((3 - 1) / 3) : ℝ)) :=
          mul_le_mul hF hR (abs_nonneg _) (by norm_num)
      _ = 2 * K * u ^ (1 / 3 : ℝ) * u := by rw [hsplit]; ring
  have hS : Tendsto (fun u => sF (yStar u)) (𝓝[>] 0) (𝓝 (-1)) := sF_tendsto.comp hY
  have hlim := tendsto_div_gen ((hA.mul hB).add hE) ((tendsto_const_nhds (x := (1 : ℝ))).sub hS)
    (by norm_num)
  rw [show (gamV 1 (cP 3 ^ (1 / 2 : ℝ)) * 1 + 0) / (1 - -1) = dP 3 by
    rw [← gamV_cP_half]; ring] at hlim
  refine hlim.congr' ?_
  have hS' : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1 - sF (yStar u) ≠ 0 :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hS).eventually_ne (by norm_num)
  filter_upwards [hev, hS'] with u hu hne
  obtain ⟨hyJ, hfix⟩ := R.yStar_spec hu.1 hu.2
  have hy0 := J3_pos hyJ
  -- `(y* - C)(1 - s) = u Γᵥ R + F(y*)(R - 1)`
  have hid : phiMap 3 u (yStar u) - fMap 3 (yStar u) =
      u * gamV (c3 u (yStar u)) (yStar u ^ (1 / 2 : ℝ)) * rr3 u (yStar u) +
        fMap 3 (yStar u) * (rr3 u (yStar u) - 1) := by
    rw [phiMap_three hu.1.1 hy0]
    have := gamV_identity hu.1.1 hy0
    linear_combination rr3 u (yStar u) * this
  have hsF := sF_spec (yStar u)
  rw [hfix] at hid
  have key : (yStar u - cP 3) * (1 - sF (yStar u)) =
      u * gamV (c3 u (yStar u)) (yStar u ^ (1 / 2 : ℝ)) * rr3 u (yStar u) +
        fMap 3 (yStar u) * (rr3 u (yStar u) - 1) := by
    linear_combination hid + hsF
  have hu' : u ≠ 0 := hu.1.1.ne'
  rw [eq_comm, div_eq_div_iff hu' hne, key, add_mul, div_mul_cancel₀ _ hu']
  ring

theorem Regime3.yStar_near : ∃ u₅ > 0, u₅ ≤ u₃ ∧ (5 / 4 + 2 * K) * u₅ < marg ∧
    ∀ u ∈ Ioc (0 : ℝ) u₅, |yStar u - cP 3 - dP 3 * u| ≤ dP 3 / 2 * u := by
  have hD : 0 < dP 3 := by
    unfold dP
    have := lt_trans ja_pos cP3_mem.1
    positivity
  have hKc : 0 < 5 / 4 + 2 * K := by linarith [R.Kpos]
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp R.ratio_tendsto (dP 3 / 2) (by positivity)
  have hm := marg_pos
  set u₅ := min (δ / 2) (min u₃ (marg / (2 * (5 / 4 + 2 * K)))) with hu₅
  have hu₅0 : 0 < u₅ := by have := R.u₃pos; positivity
  refine ⟨u₅, hu₅0, (min_le_right _ _).trans (min_le_left _ _), ?_, fun u hu => ?_⟩
  · have h1 : u₅ ≤ marg / (2 * (5 / 4 + 2 * K)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  · have hdist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      have := hu.2.trans (min_le_left _ _)
      linarith
    have := h hu.1 hdist
    rw [Real.dist_eq] at this
    have hu0 := hu.1
    calc |yStar u - cP 3 - dP 3 * u| = u * |(yStar u - cP 3) / u - dP 3| := by
          rw [← abs_of_pos hu0, ← abs_mul, abs_of_pos hu0]
          congr 1
          field_simp
      _ ≤ u * (dP 3 / 2) := mul_le_mul_of_nonneg_left this.le hu0.le
      _ = dP 3 / 2 * u := by ring

end Star

end Lemmata.FWCurvatureLB

module

public import Lemmata.FWCurvatureLB.Three

@[expose] public section

/-!
# The case `p = 3`: the correction factor is smooth

At `τ = u^{4/3}` and `σ = u` the quantities `E`, `η` and `R` of the scaled step are smooth
functions of `x = (τ, σ, y)`: `E = τ h₁(x)` and `η = τ Q(x)`. On a compact box these functions are
Lipschitz, which gives `|R - 1| = O(u^{4/3})`, a Lipschitz constant `O(u^{4/3})` of `R` in `y`, and
a Lipschitz constant of the scaled one-step map in `u`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology Set

/-- `c` as a function of `x = (τ, σ, y)`. -/
noncomputable def cT (x : ℝ × ℝ × ℝ) : ℝ := (1 + x.2.2 ^ (3 / 2 : ℝ) * x.2.1) ^ (1 / 3 : ℝ)

/-- `h₁ = y^{1/2} c`, so that `E = τ h₁`. -/
noncomputable def h1T (x : ℝ × ℝ × ℝ) : ℝ := x.2.2 ^ (1 / 2 : ℝ) * cT x

/-- `N` as a function of `x`. -/
noncomputable def nT (x : ℝ × ℝ × ℝ) : ℝ :=
  x.2.2 ^ (3 / 2 : ℝ) * ((cT x + 1) / (cT x ^ 2 + cT x + 1)) + 1 + x.2.2 ^ 2 * x.1

/-- `D₁` as a function of `x`. -/
noncomputable def d1T (x : ℝ × ℝ × ℝ) : ℝ :=
  1 - x.2.2 ^ (3 / 2 : ℝ) / (cT x * (cT x ^ 2 + cT x + 1))

/-- `D` as a function of `x`. -/
noncomputable def denT (x : ℝ × ℝ × ℝ) : ℝ :=
  x.2.2 * (1 / cT x) ^ 2 * (1 + x.1 * h1T x) ^ 2 + x.1 * d1T x ^ 2

/-- `Q = N D₁/D`, so that `η = τ Q`. -/
noncomputable def qT (x : ℝ × ℝ × ℝ) : ℝ := nT x / denT x * d1T x

/-- `f(e, h) = 1/((1 + e)(1 - h)^{2/3})`, so that `R = f(E, η)`. -/
noncomputable def fR (z : ℝ × ℝ) : ℝ := 1 / ((1 + z.1) * (1 - z.2) ^ (2 / 3 : ℝ))

/-- `Φ₀` as a function of `x`. -/
noncomputable def phi0T (x : ℝ × ℝ × ℝ) : ℝ :=
  x.2.2 ^ (-(1 / 2) : ℝ) * cT x - x.2.2 / (cT x ^ 2 + cT x + 1)

/-- The scaled one-step map as a function of `x`. -/
noncomputable def phiT (x : ℝ × ℝ × ℝ) : ℝ := phi0T x * fR (x.1 * h1T x, x.1 * qT x)

/-- The point `(u^{4/3}, u, y)`. -/
noncomputable def ptT (u y : ℝ) : ℝ × ℝ × ℝ := (u ^ (2 * ((3 - 1) / 3) : ℝ), u, y)

section Identities

variable {u y : ℝ}

theorem cT_pt : cT (ptT u y) = c3 u y := rfl

theorem eE_three (hu : 0 < u) (hy : 0 < y) :
    eE 3 u y = (ptT u y).1 * h1T (ptT u y) := by
  unfold eE h1T ptT
  rw [bB_three hu.le hy, conj_three, show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num]
  have := c3_pos hu.le hy
  field_simp
  rfl

theorem nN_three (hu : 0 < u) (hy : 0 < y) : nN 3 u y = nT (ptT u y) := by
  unfold nN nT
  rw [gTwo_three hu hy, conj_three]
  rfl

theorem dD_three' (hu : 0 < u) (hy : 0 < y) : dD 3 u y = d1T (ptT u y) := by
  rw [dD_three hu hy]
  rfl

theorem dDen_three (hu : 0 < u) (hy : 0 < y) : dDen 3 u y = denT (ptT u y) := by
  unfold dDen denT
  rw [bB_three hu.le hy, ← eE_three hu hy, ← dD_three' hu hy, conj_three,
    show (2 * (3 / 2) - 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  rfl

theorem eta_three (hu : 0 < u) (hy : 0 < y) :
    eta 3 u y = (ptT u y).1 * qT (ptT u y) := by
  unfold eta gam qT
  rw [nN_three hu hy, dDen_three hu hy, dD_three' hu hy]
  unfold ptT
  ring

theorem rr3_eq (hu : 0 < u) (hy : 0 < y) :
    rr3 u y = fR ((ptT u y).1 * h1T (ptT u y), (ptT u y).1 * qT (ptT u y)) := by
  unfold rr3 fR
  rw [eE_three hu hy, eta_three hu hy, show ((3 - 1) / 3 : ℝ) = 2 / 3 by norm_num]

theorem phi0_pt : phi0 u y = phi0T (ptT u y) := rfl

theorem phiMap_pt (hu : 0 < u) (hy : 0 < y) : phiMap 3 u y = phiT (ptT u y) := by
  rw [phiMap_three hu hy, rr3_eq hu hy]
  rfl

end Identities

section Box

/-- The box `[0, τ₀] × [0, 1] × [y₁, y₂]` of `x = (τ, σ, y)`. -/
def boxT (τ₀ y₁ y₂ : ℝ) : Set (ℝ × ℝ × ℝ) := Icc 0 τ₀ ×ˢ (Icc 0 1 ×ˢ Icc y₁ y₂)

variable {τ₀ y₁ y₂ : ℝ}

theorem boxT_convex : Convex ℝ (boxT τ₀ y₁ y₂) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem boxT_compact : IsCompact (boxT τ₀ y₁ y₂) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem mem_boxT {x : ℝ × ℝ × ℝ} : x ∈ boxT τ₀ y₁ y₂ ↔
    (0 ≤ x.1 ∧ x.1 ≤ τ₀) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ 1) ∧ (y₁ ≤ x.2.2 ∧ x.2.2 ≤ y₂) := by
  simp only [boxT, Set.mem_prod, Set.mem_Icc]

theorem boxT_mono {τ₁ : ℝ} (h : τ₀ ≤ τ₁) : boxT τ₀ y₁ y₂ ⊆ boxT τ₁ y₁ y₂ := by
  intro x hx
  rw [mem_boxT] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

section Facts

variable (hy₁ : 0 < y₁) {x : ℝ × ℝ × ℝ} (hx : x ∈ boxT τ₀ y₁ y₂)
include hy₁ hx

theorem boxT_y_pos : 0 < x.2.2 := lt_of_lt_of_le hy₁ (mem_boxT.mp hx).2.2.1

theorem boxT_base_pos : 0 < 1 + x.2.2 ^ (3 / 2 : ℝ) * x.2.1 := by
  have := Real.rpow_nonneg (boxT_y_pos hy₁ hx).le (3 / 2 : ℝ)
  have := (mem_boxT.mp hx).2.1.1
  nlinarith

theorem one_le_cT : 1 ≤ cT x := by
  unfold cT
  apply Real.one_le_rpow _ (by norm_num)
  have := Real.rpow_nonneg (boxT_y_pos hy₁ hx).le (3 / 2 : ℝ)
  have := (mem_boxT.mp hx).2.1.1
  nlinarith

theorem h1T_nonneg : 0 ≤ h1T x := by
  unfold h1T
  have := one_le_cT hy₁ hx
  have := Real.rpow_nonneg (boxT_y_pos hy₁ hx).le (1 / 2 : ℝ)
  positivity

theorem denT_pos : 0 < denT x := by
  have hc := one_le_cT hy₁ hx
  have hy := boxT_y_pos hy₁ hx
  have hh := h1T_nonneg hy₁ hx
  have hτ := (mem_boxT.mp hx).1.1
  unfold denT
  have h1 : 0 < x.2.2 * (1 / cT x) ^ 2 * (1 + x.1 * h1T x) ^ 2 := by
    have : 0 < 1 + x.1 * h1T x := by nlinarith
    positivity
  have h2 : 0 ≤ x.1 * d1T x ^ 2 := by positivity
  linarith

end Facts

theorem contDiffOn_cT (hy₁ : 0 < y₁) : ContDiffOn ℝ 1 cT (boxT τ₀ y₁ y₂) := by
  unfold cT
  apply ContDiffOn.rpow_const_of_ne _ (fun x hx => (boxT_base_pos hy₁ hx).ne')
  apply ContDiffOn.add contDiffOn_const
  apply ContDiffOn.mul _ (contDiffOn_fst.comp contDiffOn_snd (fun _ _ => mem_univ _))
  exact (contDiffOn_snd.comp contDiffOn_snd (fun _ _ => mem_univ _)).rpow_const_of_ne
    (fun _ hx => (boxT_y_pos hy₁ hx).ne')

theorem contDiffOn_yy (r : ℝ) (hy₁ : 0 < y₁) :
    ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ => x.2.2 ^ r) (boxT τ₀ y₁ y₂) :=
  (contDiffOn_snd.comp contDiffOn_snd (fun _ _ => mem_univ _)).rpow_const_of_ne
    (fun _ hx => (boxT_y_pos hy₁ hx).ne')

theorem contDiffOn_y2 : ContDiffOn ℝ 1 (fun x : ℝ × ℝ × ℝ => x.2.2) (boxT τ₀ y₁ y₂) :=
  contDiffOn_snd.comp contDiffOn_snd (fun _ _ => mem_univ _)

theorem contDiffOn_h1T (hy₁ : 0 < y₁) : ContDiffOn ℝ 1 h1T (boxT τ₀ y₁ y₂) :=
  (contDiffOn_yy (1 / 2) hy₁).mul (contDiffOn_cT hy₁)

theorem cT_poly_pos (hy₁ : 0 < y₁) {x : ℝ × ℝ × ℝ} (hx : x ∈ boxT τ₀ y₁ y₂) :
    0 < cT x ^ 2 + cT x + 1 := by
  have := one_le_cT hy₁ hx
  positivity

theorem contDiffOn_d1T (hy₁ : 0 < y₁) : ContDiffOn ℝ 1 d1T (boxT τ₀ y₁ y₂) := by
  unfold d1T
  apply contDiffOn_const.sub
  apply (contDiffOn_yy (3 / 2) hy₁).div
  · exact (contDiffOn_cT hy₁).mul ((((contDiffOn_cT hy₁).pow 2).add (contDiffOn_cT hy₁)).add
      contDiffOn_const)
  · intro x hx
    have := one_le_cT hy₁ hx
    have := cT_poly_pos hy₁ hx
    positivity

theorem contDiffOn_nT (hy₁ : 0 < y₁) : ContDiffOn ℝ 1 nT (boxT τ₀ y₁ y₂) := by
  unfold nT
  apply ContDiffOn.add (ContDiffOn.add _ contDiffOn_const)
  · exact (contDiffOn_y2.pow 2).mul contDiffOn_fst
  · apply (contDiffOn_yy (3 / 2) hy₁).mul
    apply ((contDiffOn_cT hy₁).add contDiffOn_const).div
      ((((contDiffOn_cT hy₁).pow 2).add (contDiffOn_cT hy₁)).add contDiffOn_const)
    intro x hx
    exact (cT_poly_pos hy₁ hx).ne'

theorem contDiffOn_denT (hy₁ : 0 < y₁) : ContDiffOn ℝ 1 denT (boxT τ₀ y₁ y₂) := by
  unfold denT
  apply ContDiffOn.add
  · apply ContDiffOn.mul (contDiffOn_y2.mul ((contDiffOn_const.div (contDiffOn_cT hy₁) ?_).pow 2))
    · exact (contDiffOn_const.add (contDiffOn_fst.mul (contDiffOn_h1T hy₁))).pow 2
    · intro x hx
      have := one_le_cT hy₁ hx
      positivity
  · exact contDiffOn_fst.mul ((contDiffOn_d1T hy₁).pow 2)

theorem contDiffOn_qT (hy₁ : 0 < y₁) : ContDiffOn ℝ 1 qT (boxT τ₀ y₁ y₂) :=
  ((contDiffOn_nT hy₁).div (contDiffOn_denT hy₁) (fun _ hx => (denT_pos hy₁ hx).ne')).mul
    (contDiffOn_d1T hy₁)

theorem contDiffOn_phi0T (hy₁ : 0 < y₁) : ContDiffOn ℝ 1 phi0T (boxT τ₀ y₁ y₂) := by
  unfold phi0T
  apply ((contDiffOn_yy (-(1 / 2)) hy₁).mul (contDiffOn_cT hy₁)).sub
  apply contDiffOn_y2.div ((((contDiffOn_cT hy₁).pow 2).add (contDiffOn_cT hy₁)).add
    contDiffOn_const)
  intro x hx
  exact (cT_poly_pos hy₁ hx).ne'

/-- The box of `(e, h)` on which `f` is smooth. -/
def boxF : Set (ℝ × ℝ) := Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)

theorem contDiffOn_fR : ContDiffOn ℝ 1 fR boxF := by
  unfold fR
  apply contDiffOn_const.div
  · apply (contDiffOn_const.add contDiffOn_fst).mul
    apply (contDiffOn_const.sub contDiffOn_snd).rpow_const_of_ne
    intro z hz
    simp only [boxF, Set.mem_prod, Set.mem_Icc] at hz
    linarith [hz.2.2]
  · intro z hz
    simp only [boxF, Set.mem_prod, Set.mem_Icc] at hz
    have h1 : 0 < 1 + z.1 := by linarith [hz.1.1]
    have h2 : 0 < (1 - z.2) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith [hz.2.2]) _
    positivity

/-- `u ↦ u^{4/3}` is `4/3`-Lipschitz on `[0, 1]`. -/
theorem rpow43_lip {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) :
    |u ^ (2 * ((3 - 1) / 3) : ℝ) - u' ^ (2 * ((3 - 1) / 3) : ℝ)| ≤ 4 / 3 * |u - u'| := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => t ^ (2 * ((3 - 1) / 3) : ℝ))
      ((2 * ((3 - 1) / 3)) * t ^ (2 * ((3 - 1) / 3) - 1 : ℝ)) (Icc 0 1) t :=
    fun t _ => (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(2 * ((3 - 1) / 3) : ℝ) * t ^ (2 * ((3 - 1) / 3) - 1 : ℝ)‖ ≤ 4 / 3 := by
    intro t ht
    have h1 : t ^ (2 * ((3 - 1) / 3) - 1 : ℝ) ≤ 1 :=
      Real.rpow_le_one ht.1 ht.2 (by norm_num)
    have h0 : 0 ≤ t ^ (2 * ((3 - 1) / 3) - 1 : ℝ) := Real.rpow_nonneg ht.1 _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    norm_num at h1 ⊢
    nlinarith
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hu' hu
  simpa [Real.norm_eq_abs] using this

theorem dist_pt_y (u y y' : ℝ) : dist (ptT u y) (ptT u y') = |y - y'| := by
  simp [ptT, Prod.dist_eq, Real.dist_eq]

theorem dist_pt_u {u u' : ℝ} (y : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) :
    dist (ptT u y) (ptT u' y) ≤ 4 / 3 * |u - u'| := by
  simp only [ptT, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
  have h1 := rpow43_lip hu hu'
  have h2 : |u - u'| ≤ 4 / 3 * |u - u'| := by nlinarith [abs_nonneg (u - u')]
  exact max_le h1 (max_le h2 (by positivity))

/-- The bounds on the correction factor and the scaled one-step map for `p = 3`. -/
theorem smooth_bounds {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) : ∃ uS > 0, ∃ K > 0,
    (∀ u ∈ Ioc (0 : ℝ) uS, ∀ y ∈ Icc y₁ y₂,
      |rr3 u y - 1| ≤ K * u ^ (2 * ((3 - 1) / 3) : ℝ)) ∧
    (∀ u ∈ Ioc (0 : ℝ) uS, ∀ y ∈ Icc y₁ y₂, ∀ y' ∈ Icc y₁ y₂,
      |rr3 u y - rr3 u y'| ≤ K * u ^ (2 * ((3 - 1) / 3) : ℝ) * |y - y'|) ∧
    (∀ u ∈ Ioc (0 : ℝ) uS, ∀ u' ∈ Ioc (0 : ℝ) uS, ∀ y ∈ Icc y₁ y₂,
      |phiMap 3 u y - phiMap 3 u' y| ≤ K * |u - u'|) ∧
    (∀ u ∈ Ioc (0 : ℝ) uS, ∀ y ∈ Icc y₁ y₂, |phi0 u y| ≤ K) ∧
    (∀ u ∈ Ioc (0 : ℝ) uS, ∀ y ∈ Icc y₁ y₂, eta 3 u y ≤ K * u ^ (2 * ((3 - 1) / 3) : ℝ)) := by
  -- bounds on the big box
  obtain ⟨BQ, hBQ⟩ := (boxT_compact (τ₀ := 1) (y₁ := y₁) (y₂ := y₂)).exists_bound_of_continuousOn
    (contDiffOn_qT hy₁).continuousOn
  obtain ⟨B1, hB1⟩ := (boxT_compact (τ₀ := 1) (y₁ := y₁) (y₂ := y₂)).exists_bound_of_continuousOn
    (contDiffOn_h1T hy₁).continuousOn
  obtain ⟨M0, hM0⟩ := (boxT_compact (τ₀ := 1) (y₁ := y₁) (y₂ := y₂)).exists_bound_of_continuousOn
    (contDiffOn_phi0T hy₁).continuousOn
  set τ₀ := 1 / (2 * (|BQ| + |B1| + 1)) with hτ₀def
  have hτ₀ : 0 < τ₀ := by positivity
  have hτ₀1 : τ₀ ≤ 1 := by
    rw [hτ₀def, div_le_one (by positivity)]
    nlinarith [abs_nonneg BQ, abs_nonneg B1]
  have hsub : boxT τ₀ y₁ y₂ ⊆ boxT 1 y₁ y₂ := boxT_mono hτ₀1
  have hsmall : ∀ x ∈ boxT τ₀ y₁ y₂, |x.1 * h1T x| ≤ 1 / 2 ∧ |x.1 * qT x| ≤ 1 / 2 := by
    intro x hx
    have hτ := (mem_boxT.mp hx).1
    have h1 : ‖h1T x‖ ≤ B1 := hB1 x (hsub hx)
    have h2 : ‖qT x‖ ≤ BQ := hBQ x (hsub hx)
    rw [Real.norm_eq_abs] at h1 h2
    have hB : τ₀ * (|BQ| + |B1| + 1) = 1 / 2 := by
      rw [hτ₀def]
      field_simp
    constructor
    · rw [abs_mul, abs_of_nonneg hτ.1]
      have : x.1 * |h1T x| ≤ τ₀ * (|BQ| + |B1| + 1) :=
        mul_le_mul hτ.2 (by linarith [le_abs_self B1, abs_nonneg BQ]) (abs_nonneg _) hτ₀.le
      linarith
    · rw [abs_mul, abs_of_nonneg hτ.1]
      have : x.1 * |qT x| ≤ τ₀ * (|BQ| + |B1| + 1) :=
        mul_le_mul hτ.2 (by linarith [le_abs_self BQ, abs_nonneg B1]) (abs_nonneg _) hτ₀.le
      linarith
  have hmaps : MapsTo (fun x : ℝ × ℝ × ℝ => (x.1 * h1T x, x.1 * qT x)) (boxT τ₀ y₁ y₂) boxF := by
    intro x hx
    obtain ⟨h1, h2⟩ := hsmall x hx
    simp only [boxF, Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hphiT : ContDiffOn ℝ 1 phiT (boxT τ₀ y₁ y₂) :=
    (contDiffOn_phi0T hy₁).mul (contDiffOn_fR.comp ((contDiffOn_fst.mul
      (contDiffOn_h1T hy₁)).prodMk (contDiffOn_fst.mul (contDiffOn_qT hy₁))) hmaps)
  -- Lipschitz constants
  obtain ⟨L1, hL1⟩ := (contDiffOn_h1T hy₁ (τ₀ := τ₀) (y₂ := y₂)).exists_lipschitzOnWith
    one_ne_zero boxT_convex boxT_compact
  obtain ⟨LQ, hLQ⟩ := (contDiffOn_qT hy₁ (τ₀ := τ₀) (y₂ := y₂)).exists_lipschitzOnWith
    one_ne_zero boxT_convex boxT_compact
  obtain ⟨LP, hLP⟩ := hphiT.exists_lipschitzOnWith one_ne_zero boxT_convex boxT_compact
  obtain ⟨Lf, hLf⟩ := contDiffOn_fR.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  -- the threshold
  set uS := min 1 (τ₀ ^ (3 / 4 : ℝ)) with huS
  have huS0 : 0 < uS := lt_min one_pos (Real.rpow_pos_of_pos hτ₀ _)
  have hpt : ∀ u ∈ Ioc (0 : ℝ) uS, ∀ y ∈ Icc y₁ y₂, ptT u y ∈ boxT τ₀ y₁ y₂ := by
    intro u hu y hy
    rw [mem_boxT]
    have hu1 : u ≤ 1 := hu.2.trans (min_le_left _ _)
    have hu2 : u ≤ τ₀ ^ (3 / 4 : ℝ) := hu.2.trans (min_le_right _ _)
    refine ⟨⟨Real.rpow_nonneg hu.1.le _, ?_⟩, ⟨hu.1.le, hu1⟩, hy⟩
    calc u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ (τ₀ ^ (3 / 4 : ℝ)) ^ (2 * ((3 - 1) / 3) : ℝ) :=
          Real.rpow_le_rpow hu.1.le hu2 (by norm_num)
      _ = τ₀ := by rw [← Real.rpow_mul hτ₀.le]; norm_num
  set K := |M0| + |BQ| + (Lf : ℝ) * (|B1| + |BQ| + L1 + LQ) + (LP : ℝ) * (4 / 3) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hf0 : fR (0, 0) = 1 := by simp [fR]
  have h0F : ((0 : ℝ), (0 : ℝ)) ∈ boxF := by simp only [boxF, Set.mem_prod, Set.mem_Icc]; norm_num
  refine ⟨uS, huS0, K, hK0, fun u hu y hy => ?_, fun u hu y hy y' hy' => ?_,
    fun u hu u' hu' y hy => ?_, fun u hu y hy => ?_, fun u hu y hy => ?_⟩
  · -- `|R - 1| = O(u^{4/3})`
    have hx := hpt u hu y hy
    have hy0 : 0 < y := lt_of_lt_of_le hy₁ hy.1
    have hτ0 : 0 ≤ (ptT u y).1 := (mem_boxT.mp hx).1.1
    have hd := hLf.dist_le_mul _ (hmaps hx) _ h0F
    have h1 : |h1T (ptT u y)| ≤ |B1| :=
      (show ‖h1T (ptT u y)‖ ≤ B1 from hB1 _ (hsub hx)).trans (le_abs_self _)
    have h2 : |qT (ptT u y)| ≤ |BQ| :=
      (show ‖qT (ptT u y)‖ ≤ BQ from hBQ _ (hsub hx)).trans (le_abs_self _)
    have hdist : dist ((ptT u y).1 * h1T (ptT u y), (ptT u y).1 * qT (ptT u y)) ((0 : ℝ), (0 : ℝ))
        ≤ (ptT u y).1 * (|B1| + |BQ|) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul, abs_mul,
        abs_of_nonneg hτ0]
      exact max_le (by nlinarith [abs_nonneg BQ]) (by nlinarith [abs_nonneg B1])
    have hdd : |rr3 u y - 1| =
        dist (fR ((ptT u y).1 * h1T (ptT u y), (ptT u y).1 * qT (ptT u y))) (fR (0, 0)) := by
      rw [rr3_eq hu.1 hy0, hf0, Real.dist_eq]
    rw [hdd]
    calc dist (fR ((ptT u y).1 * h1T (ptT u y), (ptT u y).1 * qT (ptT u y))) (fR (0, 0))
        ≤ Lf * ((ptT u y).1 * (|B1| + |BQ|)) :=
          hd.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg _))
      _ ≤ K * (ptT u y).1 := by
          have : (Lf : ℝ) * (|B1| + |BQ|) ≤ K := by
            rw [hK]
            have := NNReal.coe_nonneg Lf
            have := NNReal.coe_nonneg L1
            have := NNReal.coe_nonneg LQ
            have := NNReal.coe_nonneg LP
            nlinarith [abs_nonneg M0, abs_nonneg BQ]
          nlinarith
      _ = K * u ^ (2 * ((3 - 1) / 3) : ℝ) := rfl
  · -- the Lipschitz constant of `R` in `y`
    have hx := hpt u hu y hy
    have hx' := hpt u hu y' hy'
    have hy0 : 0 < y := lt_of_lt_of_le hy₁ hy.1
    have hy0' : 0 < y' := lt_of_lt_of_le hy₁ hy'.1
    have hτ0 : 0 ≤ (ptT u y).1 := (mem_boxT.mp hx).1.1
    have hd := hLf.dist_le_mul _ (hmaps hx) _ (hmaps hx')
    have h1 := hL1.dist_le_mul _ hx _ hx'
    have h2 := hLQ.dist_le_mul _ hx _ hx'
    rw [dist_pt_y, Real.dist_eq] at h1 h2
    have hτ' : (ptT u y').1 = (ptT u y).1 := rfl
    have hdist : dist ((ptT u y).1 * h1T (ptT u y), (ptT u y).1 * qT (ptT u y))
        ((ptT u y').1 * h1T (ptT u y'), (ptT u y').1 * qT (ptT u y')) ≤
          (ptT u y).1 * ((L1 + LQ) * |y - y'|) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hτ', ← mul_sub, ← mul_sub, abs_mul, abs_mul,
        abs_of_nonneg hτ0]
      have := NNReal.coe_nonneg L1
      have := NNReal.coe_nonneg LQ
      apply max_le
      · exact mul_le_mul_of_nonneg_left (h1.trans (by nlinarith [abs_nonneg (y - y')])) hτ0
      · exact mul_le_mul_of_nonneg_left (h2.trans (by nlinarith [abs_nonneg (y - y')])) hτ0
    rw [rr3_eq hu.1 hy0, rr3_eq hu.1 hy0', ← Real.dist_eq]
    calc _ ≤ Lf * ((ptT u y).1 * ((L1 + LQ) * |y - y'|)) :=
          hd.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg _))
      _ ≤ K * (ptT u y).1 * |y - y'| := by
          have : (Lf : ℝ) * (L1 + LQ) ≤ K := by
            rw [hK]
            have := NNReal.coe_nonneg Lf
            have := NNReal.coe_nonneg L1
            have := NNReal.coe_nonneg LQ
            have := NNReal.coe_nonneg LP
            nlinarith [abs_nonneg M0, abs_nonneg BQ, abs_nonneg B1]
          calc (Lf : ℝ) * ((ptT u y).1 * ((L1 + LQ) * |y - y'|))
              = (Lf * (L1 + LQ)) * ((ptT u y).1 * |y - y'|) := by ring
            _ ≤ K * ((ptT u y).1 * |y - y'|) :=
                mul_le_mul_of_nonneg_right this (mul_nonneg hτ0 (abs_nonneg _))
            _ = K * (ptT u y).1 * |y - y'| := by ring
      _ = K * u ^ (2 * ((3 - 1) / 3) : ℝ) * |y - y'| := rfl
  · -- the Lipschitz constant of `Φ` in `u`
    have hy0 : 0 < y := lt_of_lt_of_le hy₁ hy.1
    have hx := hpt u hu y hy
    have hx' := hpt u' hu' y hy
    have hd := hLP.dist_le_mul _ hx _ hx'
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
    have hu1' : u' ∈ Icc (0 : ℝ) 1 := ⟨hu'.1.le, hu'.2.trans (min_le_left _ _)⟩
    have hdu := dist_pt_u y hu1 hu1'
    rw [phiMap_pt hu.1 hy0, phiMap_pt hu'.1 hy0, ← Real.dist_eq]
    calc _ ≤ LP * (4 / 3 * |u - u'|) :=
          hd.trans (mul_le_mul_of_nonneg_left hdu (NNReal.coe_nonneg _))
      _ ≤ K * |u - u'| := by
          have : (LP : ℝ) * (4 / 3) ≤ K := by
            rw [hK]
            have := NNReal.coe_nonneg Lf
            have := NNReal.coe_nonneg L1
            have := NNReal.coe_nonneg LQ
            nlinarith [abs_nonneg M0, abs_nonneg BQ, abs_nonneg B1]
          nlinarith [abs_nonneg (u - u')]
  · -- `Φ₀` is bounded
    have hx := hpt u hu y hy
    have := (show ‖phi0T (ptT u y)‖ ≤ M0 from hM0 _ (hsub hx))
    rw [Real.norm_eq_abs] at this
    rw [phi0_pt]
    have := NNReal.coe_nonneg Lf
    have := NNReal.coe_nonneg L1
    have := NNReal.coe_nonneg LQ
    have := NNReal.coe_nonneg LP
    rw [hK]
    nlinarith [le_abs_self M0, abs_nonneg BQ, abs_nonneg B1]
  · -- `η = O(u^{4/3})`
    have hx := hpt u hu y hy
    have hy0 : 0 < y := lt_of_lt_of_le hy₁ hy.1
    have hτ0 : 0 ≤ (ptT u y).1 := (mem_boxT.mp hx).1.1
    have h2 : qT (ptT u y) ≤ |BQ| :=
      (le_abs_self _).trans ((show ‖qT (ptT u y)‖ ≤ BQ from hBQ _ (hsub hx)).trans
        (le_abs_self _))
    rw [eta_three hu.1 hy0]
    calc (ptT u y).1 * qT (ptT u y) ≤ (ptT u y).1 * |BQ| := mul_le_mul_of_nonneg_left h2 hτ0
      _ ≤ K * (ptT u y).1 := by
          have : |BQ| ≤ K := by
            rw [hK]
            have := NNReal.coe_nonneg Lf
            have := NNReal.coe_nonneg L1
            have := NNReal.coe_nonneg LQ
            have := NNReal.coe_nonneg LP
            nlinarith [abs_nonneg M0, abs_nonneg B1]
          nlinarith
      _ = K * u ^ (2 * ((3 - 1) / 3) : ℝ) := rfl

end Box

end Lemmata.FWCurvatureLB

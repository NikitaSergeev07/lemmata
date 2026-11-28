module

public import Lemmata.FWCurvatureLB.Scaled
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Limits of the scaled step as `u → 0`

Along sequences `u_k → 0` with `u_k > 0` and `y_k → y₀ > 0`, the slopes of `a ↦ (1 + a)^r` at `0`
give `(1 - (1 + a)^{-1/p})/a → 1/p` and `((1 + a)^α - 1)/a → α`, so that `D₁ → 1 - y₀^q/p`,
`B → 1`, `E → 0`, `N → α y₀^q + 1`, `D → y₀^{2q-2}`, `γ⋆ → 0`, and the scaled one-step map tends to
`F(y₀) = y₀^{1-q} - y₀/p`. A compactness argument turns such limits into uniform bounds on a
compact interval for all small `u`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology

/-- The slope of `a ↦ (1 + a)^r` at `0`. -/
theorem tendsto_slope_rpow (r : ℝ) :
    Tendsto (fun a : ℝ => ((1 + a) ^ r - 1) / a) (𝓝[≠] 0) (𝓝 r) := by
  have h : HasDerivAt (fun a : ℝ => (1 + a) ^ r) r 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := r) (Or.inl (by norm_num))
    simpa using this
  refine h.tendsto_slope_zero.congr' (Eventually.of_forall fun a => ?_)
  simp [div_eq_inv_mul]

variable {p : ℝ}

theorem kappa_pos (hp : 1 < p) : 0 < 2 * ((p - 1) / p) := by
  have : 0 < (p - 1) / p := div_pos (by linarith) (by linarith)
  linarith

theorem fMap_eq (y₀ : ℝ) (hy : 0 < y₀) :
    (1 - y₀ ^ conj p / p) / y₀ ^ (conj p - 1) = fMap p y₀ := by
  unfold fMap
  have h1 : y₀ ^ (1 - conj p) = 1 / y₀ ^ (conj p - 1) := by
    rw [show 1 - conj p = -(conj p - 1) by ring, Real.rpow_neg hy.le, one_div]
  have h2 : y₀ ^ conj p = y₀ * y₀ ^ (conj p - 1) := by
    conv_lhs => rw [show conj p = 1 + (conj p - 1) by ring]
    rw [Real.rpow_add hy, Real.rpow_one]
  have : 0 < y₀ ^ (conj p - 1) := Real.rpow_pos_of_pos hy _
  rw [h1, h2]
  field_simp

theorem tendsto_div' {f g : ℕ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun k => f k / g k) atTop (𝓝 (a / b)) := hf.div hg hb

/-- Hypotheses on the sequences: `u_k → 0` with `u_k > 0`, and `y_k → y₀ > 0` with `y_k > 0`. -/
structure SeqHyp (u y : ℕ → ℝ) (y₀ : ℝ) : Prop where
  upos : ∀ k, 0 < u k
  ulim : Tendsto u atTop (𝓝 0)
  ypos : ∀ k, 0 < y k
  ylim : Tendsto y atTop (𝓝 y₀)
  y0pos : 0 < y₀

namespace SeqHyp

variable {u y : ℕ → ℝ} {y₀ : ℝ} (h : SeqHyp u y y₀)
include h

theorem yr (r : ℝ) : Tendsto (fun k => y k ^ r) atTop (𝓝 (y₀ ^ r)) :=
  h.ylim.rpow_const (Or.inl h.y0pos.ne')

theorem ur {r : ℝ} (hr : 0 < r) : Tendsto (fun k => u k ^ r) atTop (𝓝 0) :=
  h.ulim.rpow_const_nhds_zero hr

theorem a_lim : Tendsto (fun k => y k ^ conj p * u k) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun k => ?_⟩
  · simpa using (h.yr (conj p)).mul h.ulim
  · exact (mul_pos (Real.rpow_pos_of_pos (h.ypos k) _) (h.upos k)).ne'

theorem a_lim' : Tendsto (fun k => y k ^ conj p * u k) atTop (𝓝 0) :=
  tendsto_nhdsWithin_iff.mp (h.a_lim (p := p)) |>.1

theorem gOne_lim : Tendsto (fun k => gOne p (y k ^ conj p * u k)) atTop (𝓝 (1 / p)) := by
  have := (tendsto_slope_rpow (-(1 / p))).comp (h.a_lim (p := p))
  have h2 := this.neg
  simp only [neg_neg] at h2
  refine h2.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp, gOne]
  ring

theorem gTwo_lim :
    Tendsto (fun k => gTwo p (y k ^ conj p * u k)) atTop (𝓝 ((p - 1) / p)) :=
  (tendsto_slope_rpow ((p - 1) / p)).comp (h.a_lim (p := p))

theorem bB_lim : Tendsto (fun k => bB p (u k) (y k)) atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1 : ℝ)).add (h.a_lim' (p := p))).rpow_const (p := -(1 / p))
    (Or.inl (by norm_num))
  simpa [bB] using this

theorem dD_lim : Tendsto (fun k => dD p (u k) (y k)) atTop (𝓝 (1 - y₀ ^ conj p / p)) := by
  have := tendsto_const_nhds (x := (1 : ℝ)).sub ((h.yr (conj p)).mul (h.gOne_lim (p := p)))
  simpa [dD, div_eq_mul_inv] using this

theorem eE_lim (hp : 1 < p) : Tendsto (fun k => eE p (u k) (y k)) atTop (𝓝 0) := by
  have hκ : 0 < 2 * ((p - 1) / p) := by
    have : 0 < (p - 1) / p := div_pos (by linarith) (by linarith)
    linarith
  have := tendsto_div' ((h.yr (2 - conj p)).mul (h.ur hκ)) (h.bB_lim (p := p)) one_ne_zero
  simpa [eE] using this

theorem nN_lim (hp : 1 < p) : Tendsto (fun k => nN p (u k) (y k)) atTop
    (𝓝 (y₀ ^ conj p * ((p - 1) / p) + 1)) := by
  have := (((h.yr (conj p)).mul (h.gTwo_lim (p := p))).add (tendsto_const_nhds (x := (1 : ℝ)))).add
    ((h.ylim.pow 2).mul (h.ur (kappa_pos hp)))
  simpa [nN] using this

theorem dDen_lim (hp : 1 < p) : Tendsto (fun k => dDen p (u k) (y k)) atTop
    (𝓝 (y₀ ^ (2 * conj p - 2))) := by
  have := (((h.yr (2 * conj p - 2)).mul ((h.bB_lim (p := p)).pow 2)).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).add (h.eE_lim hp)).pow 2)).add
      ((h.ur (kappa_pos hp)).mul ((h.dD_lim (p := p)).pow 2))
  simpa [dDen] using this

theorem gam_lim (hp : 1 < p) : Tendsto (fun k => gam p (u k) (y k)) atTop (𝓝 0) := by
  have hD : y₀ ^ (2 * conj p - 2) ≠ 0 := (Real.rpow_pos_of_pos h.y0pos _).ne'
  have := tendsto_div' ((h.ur (kappa_pos hp)).mul (h.nN_lim hp)) (h.dDen_lim hp) hD
  simpa [gam] using this

theorem eta_lim (hp : 1 < p) : Tendsto (fun k => eta p (u k) (y k)) atTop (𝓝 0) := by
  have := (h.gam_lim hp).mul (h.dD_lim (p := p))
  simpa [eta] using this

theorem phi_lim (hp : 1 < p) : Tendsto (fun k => phiMap p (u k) (y k)) atTop
    (𝓝 (fMap p y₀)) := by
  have hden : Tendsto (fun k => y k ^ (conj p - 1) * bB p (u k) (y k) * (1 + eE p (u k) (y k)) *
      (1 - eta p (u k) (y k)) ^ ((p - 1) / p)) atTop (𝓝 (y₀ ^ (conj p - 1))) := by
    have := (((h.yr (conj p - 1)).mul (h.bB_lim (p := p))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (h.eE_lim hp))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (h.eta_lim hp)).rpow_const (p := (p - 1) / p)
        (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0)))
    simpa using this
  have := tendsto_div' (h.dD_lim (p := p)) hden (Real.rpow_pos_of_pos h.y0pos _).ne'
  rw [← fMap_eq y₀ h.y0pos]
  simpa [phiMap] using this

theorem ratio_lim (hp : 1 < p) : Tendsto (fun k => ratio p (u k) (y k)) atTop
    (𝓝 ((y₀ ^ conj p * ((p - 1) / p) + 1) ^ 2 / y₀ ^ (2 * conj p - 2))) := by
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((h.ylim.pow 2).mul (h.ur (kappa_pos hp)))).mul
    (h.dDen_lim hp)
  have := tendsto_div' ((h.nN_lim hp).pow 2) hden (by
    simpa using (Real.rpow_pos_of_pos h.y0pos (2 * conj p - 2)).ne')
  simpa [ratio] using this

end SeqHyp

/-- Uniform closeness on a compact set from sequential limits. -/
theorem uniform_of_seq {J : Set ℝ} (hJ : IsCompact J) (hJpos : ∀ y ∈ J, 0 < y)
    (G : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (hL : ContinuousOn L J)
    (hseq : ∀ (u y : ℕ → ℝ) (y₀ : ℝ), SeqHyp u y y₀ → (∀ k, y k ∈ J) → y₀ ∈ J →
      Tendsto (fun k => G (u k) (y k)) atTop (𝓝 (L y₀))) :
    ∀ ε > 0, ∃ u₁ > 0, ∀ u ∈ Set.Ioc (0 : ℝ) u₁, ∀ y ∈ J, |G u y - L y| ≤ ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hk : ∀ k : ℕ, ∃ u ∈ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)), ∃ y ∈ J, ε < |G u y - L y| :=
    fun k => hcon _ (by positivity)
  choose u hu y hy hbad using hk
  obtain ⟨y₀, hy₀, φ, hφ, hlim⟩ := hJ.tendsto_subseq hy
  have hu0 : Tendsto (u ∘ φ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    refine squeeze_zero (fun k => (hu (φ k)).1.le) (fun k => (hu (φ k)).2) h1
  have hS : SeqHyp (u ∘ φ) (y ∘ φ) y₀ :=
    ⟨fun k => (hu (φ k)).1, hu0, fun k => hJpos _ (hy (φ k)), hlim, hJpos _ hy₀⟩
  have h1 := hseq _ _ _ hS (fun k => hy (φ k)) hy₀
  have h2 : Tendsto (fun k => L ((y ∘ φ) k)) atTop (𝓝 (L y₀)) :=
    (hL y₀ hy₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall
      fun k => hy (φ k)⟩)
  have h3 := (h1.sub h2)
  rw [sub_self] at h3
  have h4 := (h3.abs).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨k, hk⟩ := h4.exists
  have := hbad (φ k)
  simp only [Function.comp] at hk
  linarith

end Lemmata.FWCurvatureLB

module

public import Lemmata.AltLinMin.Proj
public import Lemmata.FrankWolfe.Proof.Rate
public import Lemmata.FrankWolfeIntro.GapRate

@[expose] public section

/-!
# Alternating linear minimizations (Proposition 4.1, Corollaries 4.3 and 4.4)

With `a = x_t - y_t`, `du = u_t - x_t` and `dv = v_t - y_t`, one round of ALM gives
`a' = a + γ(du - dv)`. The oracle of `P` gives `⟪a, du⟫ ≤ ⟪a, p - x_t⟫`; the oracle of `Q` is asked
at `-(a + γ du)` and gives `⟪a, dv⟫ ≥ ⟪a, q - y_t⟫ + γ⟪du, q - y_t⟫ - γ⟪du, dv⟫`. The cross terms
cancel against `‖du - dv‖²`, which leaves
`‖a'‖² ≤ ‖a‖² - 2γ⟪a, a - (p - q)⟫ + γ²(D_P + D_Q)²`. This is the recursion of Frank–Wolfe for
`‖x - y‖²`, so the standard rate and gap arguments apply.
-/

namespace Lemmata.AltLinMin

open scoped InnerProductSpace
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem agnostic_mem (t : ℕ) : agnostic t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold agnostic
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    linarith

theorem agnostic_zero : agnostic 0 = 1 := by
  unfold agnostic
  norm_num

section Run

variable {P Q : Set E} (hP : Convex ℝ P) (hQ : Convex ℝ Q) {γ : ℕ → ℝ} {x y u v : ℕ → E}
  (hrun : IsALMRun P Q γ x y u v) (hγ : ∀ t, γ t ∈ Set.Icc (0 : ℝ) 1)
include hP hQ hrun hγ

theorem alm_mem : ∀ t, x t ∈ P ∧ y t ∈ Q := by
  intro t
  induction t with
  | zero => exact ⟨hrun.1, hrun.2.1⟩
  | succ t ih =>
    obtain ⟨hu, hx, hv, hy⟩ := hrun.2.2 t
    rw [hx, hy]
    exact ⟨hP.add_smul_sub_mem ih.1 hu.1 (hγ t), hQ.add_smul_sub_mem ih.2 hv.1 (hγ t)⟩

variable (hPb : Bornology.IsBounded P) (hQb : Bornology.IsBounded Q)
include hPb hQb

/-- One round of ALM. -/
theorem one_round_aux (t : ℕ) {p q : E} (hp : p ∈ P) (hq : q ∈ Q) :
    ‖x (t + 1) - y (t + 1)‖ ^ 2 ≤ ‖x t - y t‖ ^ 2 -
      2 * γ t * ⟪x t - y t, (x t - y t) - (p - q)⟫_ℝ +
        γ t ^ 2 * (Metric.diam P + Metric.diam Q) ^ 2 := by
  obtain ⟨hxt, hyt⟩ := alm_mem hP hQ hrun hγ t
  obtain ⟨hu, hx, hv, hy⟩ := hrun.2.2 t
  obtain ⟨hγ0, -⟩ := hγ t
  set g := γ t
  set a := x t - y t with ha
  set du := u t - x t with hdu
  set dv := v t - y t with hdv
  set e₁ := p - x t with he₁
  set e₂ := q - y t with he₂
  have ea : x (t + 1) - y (t + 1) = a + g • (du - dv) := by
    rw [hx, hy]
    simp only [ha, smul_sub]
    abel
  have eb : a - (p - q) = e₂ - e₁ := by
    rw [ha, he₁, he₂]
    abel
  -- the oracle of `P`
  have hA : ⟪a, du⟫_ℝ ≤ ⟪a, e₁⟫_ℝ := by
    have := hu.2 p hp
    rw [hdu, he₁, inner_sub_right, inner_sub_right]
    linarith
  -- the oracle of `Q`, asked at `y_t - x_{t+1} = -(a + γ du)`
  have hB : ⟪a, e₂⟫_ℝ + g * ⟪du, e₂⟫_ℝ ≤ ⟪a, dv⟫_ℝ + g * ⟪du, dv⟫_ℝ := by
    have h := hv.2 q hq
    have ec : y t - x (t + 1) = -(a + g • du) := by
      rw [hx, ha, hdu]
      abel
    rw [ec] at h
    have h' : ⟪-(a + g • du), dv⟫_ℝ ≤ ⟪-(a + g • du), e₂⟫_ℝ := by
      rw [hdv, he₂, inner_sub_right, inner_sub_right]
      linarith
    simp only [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h'
    linarith
  -- the diameters
  have hdP : ‖du‖ ≤ Metric.diam P := by
    rw [hdu, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hPb hu.1 hxt
  have hdQ : ‖dv‖ ≤ Metric.diam Q := by
    rw [hdv, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hQb hv.1 hyt
  have he₂Q : ‖e₂‖ ≤ Metric.diam Q := by
    rw [he₂, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hQb hq hyt
  have hcross : -⟪du, e₂⟫_ℝ ≤ Metric.diam P * Metric.diam Q := by
    have h1 := abs_real_inner_le_norm du e₂
    have h2 := neg_abs_le ⟪du, e₂⟫_ℝ
    have h3 : ‖du‖ * ‖e₂‖ ≤ Metric.diam P * Metric.diam Q :=
      mul_le_mul hdP he₂Q (norm_nonneg _) (Metric.diam_nonneg)
    linarith
  have hsq : ‖du‖ ^ 2 + ‖dv‖ ^ 2 - 2 * ⟪du, e₂⟫_ℝ ≤ (Metric.diam P + Metric.diam Q) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdP 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hdQ 2
    nlinarith
  -- the expansion
  have hexp : ‖x (t + 1) - y (t + 1)‖ ^ 2 = ‖a‖ ^ 2 + 2 * g * (⟪a, du⟫_ℝ - ⟪a, dv⟫_ℝ) +
      g ^ 2 * (‖du‖ ^ 2 - 2 * ⟪du, dv⟫_ℝ + ‖dv‖ ^ 2) := by
    rw [ea, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_sub_right, norm_sub_sq_real du dv]
    ring
  have hrhs : ⟪a, a - (p - q)⟫_ℝ = ⟪a, e₂⟫_ℝ - ⟪a, e₁⟫_ℝ := by
    rw [eb, inner_sub_right]
  rw [hexp, hrhs]
  have k1 : 2 * g * ⟪a, du⟫_ℝ ≤ 2 * g * ⟪a, e₁⟫_ℝ := mul_le_mul_of_nonneg_left hA (by positivity)
  have k2 : 2 * g * (⟪a, e₂⟫_ℝ + g * ⟪du, e₂⟫_ℝ) ≤ 2 * g * (⟪a, dv⟫_ℝ + g * ⟪du, dv⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have k3 : g ^ 2 * (‖du‖ ^ 2 + ‖dv‖ ^ 2 - 2 * ⟪du, e₂⟫_ℝ) ≤
      g ^ 2 * (Metric.diam P + Metric.diam Q) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith [k1, k2, k3]

end Run

section Agnostic

variable {P Q : Set E} (hP : Convex ℝ P) (hQ : Convex ℝ Q) {x y u v : ℕ → E}
  (hrun : IsALMRun P Q agnostic x y u v) (hPb : Bornology.IsBounded P)
  (hQb : Bornology.IsBounded Q)
include hP hQ hrun hPb hQb

/-- The primal bound of Proposition 4.1. -/
theorem alm_rate_aux (t : ℕ) (ht : 1 ≤ t) {p q : E} (hp : p ∈ P) (hq : q ∈ Q) :
    ‖x t - y t‖ ^ 2 ≤ ‖p - q‖ ^ 2 + 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (t + 2) := by
  set C := (Metric.diam P + Metric.diam Q) ^ 2 with hC
  have hC0 : 0 ≤ C := sq_nonneg _
  have hrec : ∀ s : ℕ, ‖x (s + 1) - y (s + 1)‖ ^ 2 - ‖p - q‖ ^ 2 ≤
      (1 - 2 / ((s : ℝ) + 2)) * (‖x s - y s‖ ^ 2 - ‖p - q‖ ^ 2) +
        (2 / ((s : ℝ) + 2)) ^ 2 * (2 * C) / 2 := by
    intro s
    have h1 := one_round_aux hP hQ hrun agnostic_mem hPb hQb s hp hq
    have h2 : (‖x s - y s‖ ^ 2 - ‖p - q‖ ^ 2) / 2 ≤ ⟪x s - y s, (x s - y s) - (p - q)⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have := norm_sub_sq_real (x s - y s) (p - q)
      have := sq_nonneg ‖(x s - y s) - (p - q)‖
      linarith
    have hg : 0 ≤ agnostic s := (agnostic_mem s).1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * agnostic s)
    rw [show agnostic s = 2 / ((s : ℝ) + 2) from rfl] at h1 h3
    linarith
  have := Lemmata.FrankWolfe.rate_of_recursion
    (h := fun s => ‖x s - y s‖ ^ 2 - ‖p - q‖ ^ 2) (by positivity) hrec t ht
  have e : 2 * (2 * C) / ((t : ℝ) + 2) = 4 * C / (t + 2) := by ring
  linarith

omit hPb hQb in
theorem alm_midpoint (t : ℕ) :
    Metric.infDist ((1 / 2 : ℝ) • (x t + y t)) P ≤ ‖x t - y t‖ / 2 ∧
      Metric.infDist ((1 / 2 : ℝ) • (x t + y t)) Q ≤ ‖x t - y t‖ / 2 := by
  obtain ⟨hxt, hyt⟩ := alm_mem hP hQ hrun agnostic_mem t
  constructor
  · calc Metric.infDist ((1 / 2 : ℝ) • (x t + y t)) P ≤ dist ((1 / 2 : ℝ) • (x t + y t)) (x t) :=
          Metric.infDist_le_dist_of_mem hxt
      _ = ‖x t - y t‖ / 2 := by
          rw [dist_eq_norm, show (1 / 2 : ℝ) • (x t + y t) - x t = (1 / 2 : ℝ) • (y t - x t) by
            module, norm_smul, norm_sub_rev]
          norm_num
          ring
  · calc Metric.infDist ((1 / 2 : ℝ) • (x t + y t)) Q ≤ dist ((1 / 2 : ℝ) • (x t + y t)) (y t) :=
          Metric.infDist_le_dist_of_mem hyt
      _ = ‖x t - y t‖ / 2 := by
          rw [dist_eq_norm, show (1 / 2 : ℝ) • (x t + y t) - y t = (1 / 2 : ℝ) • (x t - y t) by
            module, norm_smul]
          norm_num
          ring

/-- The dual gap bound of Proposition 4.1. -/
theorem alm_gap (T : ℕ) (hT : 1 ≤ T) : ∃ τ, 1 ≤ τ ∧ τ ≤ T ∧ ∀ p ∈ P, ∀ q ∈ Q,
    ‖x τ - y τ‖ ^ 2 - ⟪x τ - y τ, p - q⟫_ℝ ≤
      27 / 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (T + 2) := by
  set C := (Metric.diam P + Metric.diam Q) ^ 2 with hC
  have hC0 : 0 ≤ C := sq_nonneg _
  have hmem := alm_mem hP hQ hrun agnostic_mem
  set S : Set (E × E) := P ×ˢ Q with hS
  have hSne : S.Nonempty := ⟨(x 0, y 0), (hmem 0).1, (hmem 0).2⟩
  -- a bound on `‖p - q‖`
  obtain ⟨R, hR⟩ : ∃ R, ∀ p ∈ P, ∀ q ∈ Q, ‖p - q‖ ≤ R := by
    refine ⟨Metric.diam P + ‖x 0 - y 0‖ + Metric.diam Q, fun p hp q hq => ?_⟩
    have h1 : ‖p - x 0‖ ≤ Metric.diam P := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hPb hp (hmem 0).1
    have h2 : ‖y 0 - q‖ ≤ Metric.diam Q := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hQb (hmem 0).2 hq
    calc ‖p - q‖ = ‖(p - x 0) + (x 0 - y 0) + (y 0 - q)‖ := by congr 1; abel
      _ ≤ ‖p - x 0‖ + ‖x 0 - y 0‖ + ‖y 0 - q‖ := norm_add₃_le
      _ ≤ _ := by linarith
  -- the gaps
  set F : ℕ → E × E → ℝ := fun k z => ⟪x k - y k, (x k - y k) - (z.1 - z.2)⟫_ℝ with hF
  have hbdd : ∀ k, BddAbove (F k '' S) := by
    intro k
    refine ⟨‖x k - y k‖ * (‖x k - y k‖ + R), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 := real_inner_le_norm (x k - y k) ((x k - y k) - (z.1 - z.2))
    have h2 : ‖(x k - y k) - (z.1 - z.2)‖ ≤ ‖x k - y k‖ + R :=
      (norm_sub_le _ _).trans (by linarith [hR z.1 hz.1 z.2 hz.2])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  set G : ℕ → ℝ := fun k => sSup (F k '' S) with hG
  have hGle : ∀ k, ∀ p ∈ P, ∀ q ∈ Q, ⟪x k - y k, (x k - y k) - (p - q)⟫_ℝ ≤ G k :=
    fun k p hp q hq => le_csSup (hbdd k) ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  -- the minimal value
  set m : ℝ := sInf ((fun z : E × E => ‖z.1 - z.2‖ ^ 2) '' S) with hm
  have hmbdd : BddBelow ((fun z : E × E => ‖z.1 - z.2‖ ^ 2) '' S) :=
    ⟨0, by rintro _ ⟨z, -, rfl⟩; positivity⟩
  have hm_le : ∀ k, m ≤ ‖x k - y k‖ ^ 2 := fun k =>
    csInf_le hmbdd ⟨(x k, y k), ⟨(hmem k).1, (hmem k).2⟩, rfl⟩
  have hm_ge : ∀ k : ℕ, 1 ≤ k → ‖x k - y k‖ ^ 2 - 4 * C / (k + 2) ≤ m := by
    intro k hk
    apply le_csInf (hSne.image _)
    rintro _ ⟨z, hz, rfl⟩
    have := alm_rate_aux hP hQ hrun hPb hQb k hk hz.1 hz.2
    simp only
    linarith
  have hA : ∀ k : ℕ, 2 / ((k : ℝ) + 2) * (2 * G k) ≤ (‖x k - y k‖ ^ 2 - m) -
      (‖x (k + 1) - y (k + 1)‖ ^ 2 - m) + (2 / ((k : ℝ) + 2)) ^ 2 * (2 * C) / 2 := by
    intro k
    have hγ : 0 < agnostic k := by unfold agnostic; positivity
    have hall : ∀ z ∈ S, F k z ≤ (‖x k - y k‖ ^ 2 - ‖x (k + 1) - y (k + 1)‖ ^ 2 +
        agnostic k ^ 2 * C) / (2 * agnostic k) := by
      rintro z ⟨hz1, hz2⟩
      have := one_round_aux hP hQ hrun agnostic_mem hPb hQb k hz1 hz2
      rw [le_div_iff₀ (by positivity)]
      simp only [hF]
      linarith
    have hGk : G k ≤ (‖x k - y k‖ ^ 2 - ‖x (k + 1) - y (k + 1)‖ ^ 2 +
        agnostic k ^ 2 * C) / (2 * agnostic k) :=
      csSup_le (hSne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hall z hz)
    rw [le_div_iff₀ (by positivity)] at hGk
    rw [show (2 : ℝ) / ((k : ℝ) + 2) = agnostic k from rfl]
    linarith
  obtain ⟨τ, h1, h2, h3⟩ := Lemmata.FrankWolfeIntro.Proof.gap_rate_abstract_pos
    (g := fun k => 2 * G k) (h := fun k => ‖x k - y k‖ ^ 2 - m) (K := 2 * C) (by positivity) hA
    (fun k hk => by
      have := hm_ge k hk
      have e : 2 * (2 * C) / ((k : ℝ) + 2) = 4 * C / (k + 2) := by ring
      linarith)
    (fun k => by linarith [hm_le k]) T hT
  refine ⟨τ, h1, h2, fun p hp q hq => ?_⟩
  have := hGle τ p hp q hq
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at this
  have e : 27 / 4 * (2 * C) / ((T : ℝ) + 2) = 2 * (27 / 4 * C / (T + 2)) := by ring
  linarith

/-- Corollary 4.3. -/
theorem certify_disjoint_aux :
    (∀ t : ℕ, 1 ≤ t → 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (t + 2) < ‖x t - y t‖ ^ 2 →
      Disjoint P Q) ∧
    ∀ δ : ℝ, 0 < δ → (∀ p ∈ P, ∀ q ∈ Q, δ ≤ ‖p - q‖) → ∀ t : ℕ, 1 ≤ t →
      4 * (Metric.diam P + Metric.diam Q) ^ 2 < (t + 2) * δ ^ 2 →
      4 * (Metric.diam P + Metric.diam Q) ^ 2 / (t + 2) < ‖x t - y t‖ ^ 2 := by
  constructor
  · intro t ht h
    rw [Set.disjoint_left]
    intro z hzP hzQ
    have := alm_rate_aux hP hQ hrun hPb hQb t ht hzP hzQ
    simp only [sub_self, norm_zero] at this
    norm_num at this
    linarith
  · intro δ hδ hsep t ht hlt
    obtain ⟨hxt, hyt⟩ := alm_mem hP hQ hrun agnostic_mem t
    have h1 := hsep _ hxt _ hyt
    have h2 : δ ^ 2 ≤ ‖x t - y t‖ ^ 2 := pow_le_pow_left₀ hδ.le h1 2
    have h3 : 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (t + 2) < δ ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith

/-- Corollary 4.4. -/
theorem certify_separation_aux :
    (∀ δ : ℝ, 0 < δ → (∀ p ∈ P, ∀ q ∈ Q, δ ≤ ‖p - q‖) → ∀ T : ℕ, 1 ≤ T →
      27 * (Metric.diam P + Metric.diam Q) ^ 2 < 4 * (T + 2) * δ ^ 2 →
      ∃ τ, 1 ≤ τ ∧ τ ≤ T ∧ ∃ m > 0, ∀ p ∈ P, ∀ q ∈ Q, m ≤ ⟪x τ - y τ, p - q⟫_ℝ) ∧
    ∀ z₁ z₂ : E, IsMinPair P Q z₁ z₂ → z₁ ≠ z₂ → ∀ t : ℕ, 1 ≤ t →
      4 * (Metric.diam P + Metric.diam Q) ^ 4 < (t + 2) * ‖z₁ - z₂‖ ^ 4 →
      ∃ m > 0, ∀ p ∈ P, ∀ q ∈ Q, m ≤ ⟪x t - y t, p - q⟫_ℝ := by
  constructor
  · intro δ hδ hsep T hT hlt
    obtain ⟨τ, h1, h2, h3⟩ := alm_gap hP hQ hrun hPb hQb T hT
    obtain ⟨hxt, hyt⟩ := alm_mem hP hQ hrun agnostic_mem τ
    have hd := hsep _ hxt _ hyt
    have hd2 : δ ^ 2 ≤ ‖x τ - y τ‖ ^ 2 := pow_le_pow_left₀ hδ.le hd 2
    have hc : 27 / 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (T + 2) < δ ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨τ, h1, h2, ‖x τ - y τ‖ ^ 2 - 27 / 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (T + 2),
      by linarith, fun p hp q hq => ?_⟩
    have := h3 p hp q hq
    linarith
  · intro z₁ z₂ hz hne t ht hlt
    set S := Metric.diam P + Metric.diam Q with hS
    have hS0 : 0 ≤ S := add_nonneg Metric.diam_nonneg Metric.diam_nonneg
    set d := z₁ - z₂ with hd
    set δ := ‖d‖ with hδ
    have hδ0 : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨hxt, hyt⟩ := alm_mem hP hQ hrun agnostic_mem t
    have hdv := distance_vector_aux hP hQ hz
    set a := x t - y t with ha
    have had : δ ^ 2 ≤ ⟪a, d⟫_ℝ := hdv _ hxt _ hyt
    have hrate := alm_rate_aux hP hQ hrun hPb hQb t ht hz.1 hz.2.1
    set r := ‖a - d‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr2 : r ^ 2 ≤ 4 * S ^ 2 / (t + 2) := by
      rw [hr, norm_sub_sq_real]
      linarith
    -- `r S < δ²`
    have hrS : r * S < δ ^ 2 := by
      have h1 : (r * S) ^ 2 ≤ 4 * S ^ 4 / (t + 2) := by
        rw [mul_pow, show 4 * S ^ 4 / ((t : ℝ) + 2) = 4 * S ^ 2 / (t + 2) * S ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
      have h2 : 4 * S ^ 4 / ((t : ℝ) + 2) < (δ ^ 2) ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      by_contra hc
      push Not at hc
      have := pow_le_pow_left₀ (by positivity) hc 2
      linarith
    refine ⟨δ ^ 2 - r * S, by linarith, fun p hp q hq => ?_⟩
    have h1 : δ ^ 2 ≤ ⟪p - q, d⟫_ℝ := hdv _ hp _ hq
    have h2 : ‖(p - q) - d‖ ≤ S := by
      calc ‖(p - q) - d‖ = ‖(p - z₁) - (q - z₂)‖ := by rw [hd]; congr 1; abel
        _ ≤ ‖p - z₁‖ + ‖q - z₂‖ := norm_sub_le _ _
        _ ≤ Metric.diam P + Metric.diam Q := by
            apply add_le_add
            · rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hPb hp hz.1
            · rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hQb hq hz.2.1
    have h3 : -(r * S) ≤ ⟪a - d, (p - q) - d⟫_ℝ := by
      have := neg_abs_le ⟪a - d, (p - q) - d⟫_ℝ
      have := abs_real_inner_le_norm (a - d) ((p - q) - d)
      have := mul_le_mul_of_nonneg_left h2 hr0
      linarith
    have e : ⟪a, p - q⟫_ℝ = ⟪p - q, d⟫_ℝ + ⟪a - d, (p - q) - d⟫_ℝ + (⟪a, d⟫_ℝ - δ ^ 2) := by
      rw [hδ, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    rw [e]
    linarith

end Agnostic

end Lemmata.AltLinMin

module

public import Lemmata.FrankWolfe.Proof.Sequences
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Dual-bound accounting for lazy methods

A lazy method keeps an estimate `φ` of the Frank–Wolfe gap and only asks for a point whose gap is
a constant fraction of `φ`. Each step then has one of three outcomes:

* a *negative* answer: no such point exists, which certifies `h t ≤ φ t`; the iterate stays and
  `φ` is halved;
* a *drop* step: the primal gap does not increase and the active set loses a vertex;
* a *good* step: the primal gap decreases by `4 φ t² / Q` and the active set grows by at most `a`
  vertices.

Here `h` is the primal gap and `c` the size of the active set. This file turns the outcomes into
rates. Throughout `h t ≤ 2 φ t`, so a good step decreases `h` by `h t² / Q`, which gives
`h ≤ Q / (k + 2)` after `k` good steps; and after `⌈log₂ (φ₀/ε)⌉₊ + 1` negative answers `h ≤ ε`.
If every negative answer also certifies `m h t ≤ 2 φ t²`, as strong convexity over a polytope
does, a good step after the first negative answer contracts `h` by `1 - m / (2 Q)`.
-/

namespace Lemmata.FrankWolfe

/-- If `ε < 2 (Φ₀ / 2 ^ n)`, then `n ≤ ⌈log₂ (Φ₀/ε)⌉₊`: a bound `2 Φ₀ / 2 ^ n` on the primal gap
drops to `ε` after `⌈log₂ (Φ₀/ε)⌉₊ + 1` halvings. -/
theorem halvings_le {Φ₀ ε : ℝ} (hε : 0 < ε) {n : ℕ} (h : ε < 2 * (Φ₀ / 2 ^ n)) :
    n ≤ ⌈Real.logb 2 (Φ₀ / ε)⌉₊ := by
  have h2n : (2 : ℝ) ^ n * ε < 2 * Φ₀ := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rw [mul_div_assoc', lt_div_iff₀ hp] at h
    linarith
  have hΦ₀ : 0 < Φ₀ := by
    have : 0 < (2 : ℝ) ^ n * ε := by positivity
    linarith
  have hlt : (n : ℝ) < Real.logb 2 (2 * Φ₀ / ε) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast,
      lt_div_iff₀ hε]
    exact h2n
  rw [show 2 * Φ₀ / ε = 2 * (Φ₀ / ε) by ring, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num)] at hlt
  have hc := Nat.le_ceil (Real.logb 2 (Φ₀ / ε))
  have : (n : ℝ) < 1 + ⌈Real.logb 2 (Φ₀ / ε)⌉₊ := by linarith
  have : n < 1 + ⌈Real.logb 2 (Φ₀ / ε)⌉₊ := by exact_mod_cast this
  omega

/-- One step of the potential `h (P + 2) ≤ Q` along `h' ≤ h - h²/Q`. -/
theorem potential_step {h h' Q : ℝ} {P : ℕ} (hQ : 0 < Q) (hstep : h' ≤ h - h ^ 2 / Q)
    (hbd : h * ((P : ℝ) + 2) ≤ Q) : h' * (((P + 1 : ℕ) : ℝ) + 2) ≤ Q := by
  set b := Q / ((P : ℝ) + 2) with hb
  have hP2 : (0 : ℝ) < (P : ℝ) + 2 := by positivity
  have hhb : h ≤ b := by rw [hb, le_div_iff₀ hP2]; exact hbd
  have hbQ : b ≤ Q / 2 := by
    rw [hb, div_le_div_iff₀ hP2 (by norm_num)]
    have : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    nlinarith
  have hmon : h - h ^ 2 / Q ≤ b - b ^ 2 / Q := by
    have e : (b - b ^ 2 / Q) - (h - h ^ 2 / Q) = (b - h) * (Q - (b + h)) / Q := by
      field_simp; ring
    have : 0 ≤ (b - h) * (Q - (b + h)) / Q :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hQ.le
    linarith
  have hfin : (b - b ^ 2 / Q) * ((P : ℝ) + 3) ≤ Q := by
    have e : b - b ^ 2 / Q = Q * ((P : ℝ) + 1) / ((P : ℝ) + 2) ^ 2 := by
      rw [hb]; field_simp; ring
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h1 : h' ≤ b - b ^ 2 / Q := hstep.trans hmon
  have h2 : 0 ≤ (P : ℝ) + 3 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- **Gain of a step toward a point with a certified gap.** Let `F' ≤ F - s G + s² (L/2) d²` for
all `s ∈ [0, 1]`, with `d ≤ D`, a gap `G ≥ φ/K` and `0 ≤ φ ≤ K L D²`. Then
`F' ≤ F - φ²/(2 K² L D²)`: take `s = φ/(K L D²)`. -/
theorem gain_of_gap {F F' G d L D φ K : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hLD : 0 < L * D ^ 2)
    (hd0 : 0 ≤ d) (hd : d ≤ D) (hφ0 : 0 ≤ φ) (hφ : φ ≤ K * (L * D ^ 2)) (hG : φ / K ≤ G)
    (hq : ∀ s ∈ Set.Icc (0 : ℝ) 1, F' ≤ F - s * G + s ^ 2 * L / 2 * d ^ 2) :
    F' ≤ F - φ ^ 2 / (2 * K ^ 2 * (L * D ^ 2)) := by
  set s := φ / (K * (L * D ^ 2)) with hs
  have hs0 : 0 ≤ s := div_nonneg hφ0 (by positivity)
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact hφ
  have h1 := hq s ⟨hs0, hs1⟩
  have hd2 : s ^ 2 * L / 2 * d ^ 2 ≤ s ^ 2 * (L * D ^ 2) / 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd 2)
      (by positivity : (0 : ℝ) ≤ s ^ 2 * L)
    nlinarith
  have hg : s * (φ / K) ≤ s * G := mul_le_mul_of_nonneg_left hG hs0
  have he : s * (φ / K) - s ^ 2 * (L * D ^ 2) / 2 = φ ^ 2 / (2 * K ^ 2 * (L * D ^ 2)) := by
    rw [hs]; field_simp; ring
  linarith

section Accounting

variable {h φ : ℕ → ℝ} {c : ℕ → ℕ} {Q m : ℝ} {a : ℕ}

/-- **Dual-bound accounting, the state.** Under the three outcomes, the first `t` steps split
into `n` negative answers, `dr` drop steps and `gd` good steps with `c t + dr ≤ c 0 + a gd`,
`h t ≤ Q / (gd + 2)`, `φ t = φ 0 / 2 ^ n` and `h t ≤ 2 φ t`. -/
theorem dualBound_sublinear_state (hQ : 0 < Q) (hh0 : ∀ t, 0 ≤ h t) (h0 : h 0 ≤ 2 * φ 0)
    (hQ0 : 2 * h 0 ≤ Q)
    (hstep : ∀ t,
      (h t ≤ φ t ∧ h (t + 1) = h t ∧ c (t + 1) ≤ c t ∧ φ (t + 1) = φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t ∧ φ (t + 1) = φ t) ∨
      (h (t + 1) ≤ h t - 4 * φ t ^ 2 / Q ∧ c (t + 1) ≤ c t + a ∧ φ (t + 1) = φ t)) :
    ∀ t, ∃ n dr gd : ℕ, n + dr + gd = t ∧ c t + dr ≤ c 0 + a * gd ∧
      h t * ((gd : ℝ) + 2) ≤ Q ∧ φ t = φ 0 / 2 ^ n ∧ h t ≤ 2 * φ t := by
  intro t
  induction t with
  | zero => exact ⟨0, 0, 0, rfl, by simp, by push_cast; linarith, by simp, h0⟩
  | succ t ih =>
    obtain ⟨n, dr, gd, hsum, hcard, hpot, hφn, hinv⟩ := ih
    rcases hstep t with ⟨hcert, he, hc', hφ'⟩ | ⟨hle, hc', hφ'⟩ | ⟨hle, hc', hφ'⟩
    · exact ⟨n + 1, dr, gd, by omega, by omega, by rw [he]; exact hpot,
        by rw [hφ', hφn, pow_succ]; field_simp, by rw [he, hφ']; linarith⟩
    · exact ⟨n, dr + 1, gd, by omega, by omega,
        le_trans (mul_le_mul_of_nonneg_right hle (by positivity)) hpot, by rw [hφ', hφn],
        by rw [hφ']; linarith⟩
    · have hsq : h t ^ 2 ≤ 4 * φ t ^ 2 := by
        have := pow_le_pow_left₀ (hh0 t) hinv 2
        nlinarith
      have hgood : h (t + 1) ≤ h t - h t ^ 2 / Q := by
        have := div_le_div_of_nonneg_right hsq hQ.le
        linarith
      have hmono : h (t + 1) ≤ h t := by
        have : 0 ≤ h t ^ 2 / Q := by positivity
        linarith
      refine ⟨n, dr, gd + 1, by omega, ?_, potential_step hQ hgood hpot, by rw [hφ', hφn],
        by rw [hφ']; linarith⟩
      have : a * (gd + 1) = a * gd + a := by ring
      omega

/-- **Dual-bound accounting, sublinear rate.** Under the three outcomes, with `h ≥ 0`,
`h 0 ≤ 2 φ 0`, `2 h 0 ≤ Q` and a counter that never falls below its initial value, `h t ≤ ε` for
all `t ≥ ⌈log₂ (φ₀/ε)⌉₊ + (a + 1) ⌈Q/ε⌉₊`. -/
theorem dualBound_sublinear_rate (hQ : 0 < Q) (hh0 : ∀ t, 0 ≤ h t) (h0 : h 0 ≤ 2 * φ 0)
    (hQ0 : 2 * h 0 ≤ Q) (hc : ∀ t, c 0 ≤ c t)
    (hstep : ∀ t,
      (h t ≤ φ t ∧ h (t + 1) = h t ∧ c (t + 1) ≤ c t ∧ φ (t + 1) = φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t ∧ φ (t + 1) = φ t) ∨
      (h (t + 1) ≤ h t - 4 * φ t ^ 2 / Q ∧ c (t + 1) ≤ c t + a ∧ φ (t + 1) = φ t))
    {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : ⌈Real.logb 2 (φ 0 / ε)⌉₊ + (a + 1) * ⌈Q / ε⌉₊ ≤ t) : h t ≤ ε := by
  obtain ⟨n, dr, gd, hsum, hcard, hpot, hφn, hinv⟩ :=
    dualBound_sublinear_state hQ hh0 h0 hQ0 hstep t
  set P₀ := ⌈Q / ε⌉₊ with hP₀
  rcases Nat.lt_or_ge gd P₀ with hlt | hge
  · by_contra hgap
    push Not at hgap
    have hn := halvings_le hε (show ε < 2 * (φ 0 / 2 ^ n) by rw [← hφn]; linarith)
    have h1 : a * gd + a ≤ a * P₀ := by
      calc a * gd + a = a * (gd + 1) := by ring
        _ ≤ a * P₀ := Nat.mul_le_mul_left a hlt
    have h2 : (a + 1) * P₀ = a * P₀ + P₀ := by ring
    have := hc t
    omega
  · have h1 : Q ≤ ε * P₀ := by
      have := Nat.le_ceil (Q / ε)
      rw [div_le_iff₀ hε] at this
      linarith
    have h2 : (P₀ : ℝ) ≤ gd := by exact_mod_cast hge
    have h3 : h t * ((gd : ℝ) + 2) ≤ ε * ((gd : ℝ) + 2) := by nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)

/-- **Dual-bound accounting, the state with certificates of strong convexity.** If negative
answers also certify `m h t ≤ 2 φ t²`, the good steps split into `gpre` steps before the first
negative answer, each decreasing `h` by `4 φ₀²/Q`, and `gpost` later ones, each contracting `h` by
`exp (-m/(2Q))`. -/
theorem dualBound_linear_state (hQ : 0 < Q) (hm : 0 ≤ m) (hh0 : ∀ t, 0 ≤ h t)
    (h0 : h 0 ≤ 2 * φ 0)
    (hstep : ∀ t,
      (h t ≤ φ t ∧ m * h t ≤ 2 * φ t ^ 2 ∧ h (t + 1) = h t ∧ c (t + 1) ≤ c t ∧
        φ (t + 1) = φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t ∧ φ (t + 1) = φ t) ∨
      (h (t + 1) ≤ h t - 4 * φ t ^ 2 / Q ∧ c (t + 1) ≤ c t + a ∧ φ (t + 1) = φ t)) :
    ∀ t, ∃ n dr gpre gpost : ℕ, n + dr + gpre + gpost = t ∧
      c t + dr ≤ c 0 + a * (gpre + gpost) ∧ φ t = φ 0 / 2 ^ n ∧ h t ≤ 2 * φ t ∧
      (gpre : ℝ) * (4 * φ 0 ^ 2 / Q) ≤ h 0 ∧
      h t ≤ Real.exp (-(m / (2 * Q) * gpost)) * h 0 := by
  have hmono : ∀ t, h (t + 1) ≤ h t := fun t => by
    rcases hstep t with ⟨-, -, he, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · rw [he]
    · exact h1
    · have : 0 ≤ 4 * φ t ^ 2 / Q := by positivity
      linarith
  have hanti : Antitone h := antitone_nat_of_succ_le hmono
  set cc := m / (2 * Q) with hcc
  set q₀ := 4 * φ 0 ^ 2 / Q with hq₀
  have hcc0 : 0 ≤ cc := by positivity
  suffices hstate : ∀ t, ∃ n dr gpre gpost : ℕ, n + dr + gpre + gpost = t ∧
      c t + dr ≤ c 0 + a * (gpre + gpost) ∧ φ t = φ 0 / 2 ^ n ∧ h t ≤ 2 * φ t ∧
      (n = 0 → gpost = 0 ∧ (gpre : ℝ) * q₀ ≤ h 0 - h t) ∧ (gpre : ℝ) * q₀ ≤ h 0 ∧
      (1 ≤ n → m * h t ≤ 8 * φ t ^ 2) ∧ h t ≤ Real.exp (-(cc * gpost)) * h 0 by
    intro t
    obtain ⟨n, dr, gpre, gpost, h1, h2, h3, h4, -, h6, -, h8⟩ := hstate t
    exact ⟨n, dr, gpre, gpost, h1, h2, h3, h4, h6, h8⟩
  intro t
  induction t with
  | zero =>
    exact ⟨0, 0, 0, 0, rfl, by simp, by simp, h0, fun _ => ⟨rfl, by simp⟩, by simp [hh0 0],
      fun h => absurd h (by omega), by simp⟩
  | succ t ih =>
    obtain ⟨n, dr, gpre, gpost, hsum, hcard, hφn, hinv, hpre, hpre', hlin, hexp⟩ := ih
    rcases hstep t with ⟨hcert, hgeo, he, hc', hφ'⟩ | ⟨hle, hc', hφ'⟩ | ⟨hle, hc', hφ'⟩
    · refine ⟨n + 1, dr, gpre, gpost, by omega, by omega, by rw [hφ', hφn, pow_succ]; field_simp,
        by rw [he, hφ']; linarith, fun h => absurd h (by omega), hpre', fun _ => ?_,
        by rw [he]; exact hexp⟩
      rw [he, hφ']
      have e : 8 * (φ t / 2) ^ 2 = 2 * φ t ^ 2 := by ring
      linarith
    · refine ⟨n, dr + 1, gpre, gpost, by omega, by omega, by rw [hφ', hφn],
        by rw [hφ']; linarith, fun h0' => ⟨(hpre h0').1, by linarith [(hpre h0').2]⟩, hpre',
        fun h1 => ?_, hle.trans hexp⟩
      rw [hφ']
      have := hlin h1
      have := mul_le_mul_of_nonneg_left hle hm
      linarith
    · have hadd : a * (gpre + 1 + gpost) = a * (gpre + gpost) + a := by ring
      have hadd' : a * (gpre + (gpost + 1)) = a * (gpre + gpost) + a := by ring
      rcases Nat.eq_zero_or_pos n with hn0 | hn1
      · have hφt : φ t = φ 0 := by rw [hφn, hn0, pow_zero, div_one]
        have hq : h (t + 1) ≤ h t - q₀ := by rw [hq₀, ← hφt]; exact hle
        obtain ⟨hgp, hpre0⟩ := hpre hn0
        refine ⟨n, dr, gpre + 1, gpost, by omega, by omega, by rw [hφ', hφn],
          by rw [hφ']; linarith [hmono t], fun _ => ⟨hgp, ?_⟩, ?_, fun h => absurd h (by omega),
          ?_⟩
        · push_cast; linarith
        · push_cast; linarith [hh0 (t + 1)]
        · rw [hgp]; simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
          exact hanti (Nat.zero_le (t + 1))
      · have hl := hlin hn1
        have hprog : cc * h t ≤ 4 * φ t ^ 2 / Q := by
          rw [hcc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hQ]
          have h8 := mul_le_mul_of_nonneg_right hl hQ.le
          linarith only [h8]
        have hstep' : h (t + 1) ≤ Real.exp (-cc) * h t := by
          have h9 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-cc)) (hh0 t)
          calc h (t + 1) ≤ h t - 4 * φ t ^ 2 / Q := hle
            _ ≤ h t - cc * h t := by linarith only [hprog]
            _ = (-cc + 1) * h t := by ring
            _ ≤ Real.exp (-cc) * h t := h9
        refine ⟨n, dr, gpre, gpost + 1, by omega, by omega, by rw [hφ', hφn],
          by rw [hφ']; linarith [hmono t], fun h => absurd h (by omega), hpre', fun _ => ?_, ?_⟩
        · rw [hφ']
          have := mul_le_mul_of_nonneg_left (hmono t) hm
          linarith
        · calc h (t + 1) ≤ Real.exp (-cc) * h t := hstep'
            _ ≤ Real.exp (-cc) * (Real.exp (-(cc * gpost)) * h 0) :=
              mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
            _ = Real.exp (-(cc * ((gpost + 1 : ℕ) : ℝ))) * h 0 := by
              rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf

/-- **Dual-bound accounting, linear rate.** Under the three outcomes with certificates
`m h t ≤ 2 φ t²` at negative answers, `m > 0`, `h ≥ 0`, `h 0 ≤ 2 φ 0` and a counter that never
falls below its initial value, `h t ≤ ε` for all
`t ≥ ⌈log₂ (φ₀/ε)⌉₊ + 1 + (a + 1) ⌈Q/(2 φ₀)⌉₊ + (a + 1) ⌈(2Q/m) ln (h₀/ε)⌉₊`. -/
theorem dualBound_linear_rate (hQ : 0 < Q) (hm : 0 < m) (hh0 : ∀ t, 0 ≤ h t)
    (h0 : h 0 ≤ 2 * φ 0) (hc : ∀ t, c 0 ≤ c t)
    (hstep : ∀ t,
      (h t ≤ φ t ∧ m * h t ≤ 2 * φ t ^ 2 ∧ h (t + 1) = h t ∧ c (t + 1) ≤ c t ∧
        φ (t + 1) = φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t ∧ φ (t + 1) = φ t) ∨
      (h (t + 1) ≤ h t - 4 * φ t ^ 2 / Q ∧ c (t + 1) ≤ c t + a ∧ φ (t + 1) = φ t))
    {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : ⌈Real.logb 2 (φ 0 / ε)⌉₊ + 1 + (a + 1) * ⌈Q / (2 * φ 0)⌉₊ +
      (a + 1) * ⌈2 * Q / m * Real.log (h 0 / ε)⌉₊ ≤ t) : h t ≤ ε := by
  obtain ⟨n, dr, gpre, gpost, hsum, hcard, hφn, hinv, hpre', hexp⟩ :=
    dualBound_linear_state hQ hm.le hh0 h0 hstep t
  by_contra hgap
  push Not at hgap
  have hn := halvings_le hε (show ε < 2 * (φ 0 / 2 ^ n) by rw [← hφn]; linarith)
  have hh0pos : 0 < h 0 := by
    have h1 : Real.exp (-(m / (2 * Q) * gpost)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : 0 ≤ m / (2 * Q) * gpost := by positivity
                                  linarith)
    by_contra hneg
    push Not at hneg
    have : h 0 = 0 := le_antisymm hneg (hh0 0)
    rw [this, mul_zero] at hexp
    linarith
  have hφ0pos : 0 < φ 0 := by linarith
  set A := ⌈Q / (2 * φ 0)⌉₊ with hA
  set B := ⌈2 * Q / m * Real.log (h 0 / ε)⌉₊ with hB
  set cc := m / (2 * Q) with hcc
  have hcc0 : 0 ≤ cc := by positivity
  have hgpost : gpost < B := by
    by_contra hge
    push Not at hge
    have hcinv : cc * (2 * Q / m) = 1 := by
      rw [hcc]; field_simp
    have h1 : 2 * Q / m * Real.log (h 0 / ε) ≤ B := Nat.le_ceil _
    have h2 : (B : ℝ) ≤ gpost := by exact_mod_cast hge
    have hcB : Real.log (h 0 / ε) ≤ cc * gpost := by
      calc Real.log (h 0 / ε) = cc * (2 * Q / m * Real.log (h 0 / ε)) := by
            rw [← mul_assoc, hcinv, one_mul]
        _ ≤ cc * B := mul_le_mul_of_nonneg_left h1 hcc0
        _ ≤ cc * gpost := mul_le_mul_of_nonneg_left h2 hcc0
    have h3 : Real.exp (-(cc * gpost)) ≤ Real.exp (-Real.log (h 0 / ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpos : 0 < h 0 / ε := div_pos hh0pos hε
    rw [show Real.exp (-Real.log (h 0 / ε)) = (h 0 / ε)⁻¹ by
      rw [Real.exp_neg, Real.exp_log hpos]] at h3
    have h4 : Real.exp (-(cc * gpost)) * h 0 ≤ ε := by
      calc Real.exp (-(cc * gpost)) * h 0 ≤ (h 0 / ε)⁻¹ * h 0 :=
            mul_le_mul_of_nonneg_right h3 hh0pos.le
        _ = ε := by rw [inv_div]; exact div_mul_cancel₀ ε hh0pos.ne'
    linarith
  have hgpre : gpre ≤ A := by
    have h1 : (gpre : ℝ) * (4 * φ 0 ^ 2 / Q) ≤ 2 * φ 0 := by linarith
    have h3 : (gpre : ℝ) * (4 * φ 0 ^ 2) ≤ 2 * φ 0 * Q := by
      rw [mul_div_assoc', div_le_iff₀ hQ] at h1
      exact h1
    have h2φ : (0 : ℝ) < 2 * φ 0 := by linarith
    have h4 : (gpre : ℝ) * (2 * φ 0) * (2 * φ 0) ≤ Q * (2 * φ 0) := by
      have e1 : (gpre : ℝ) * (2 * φ 0) * (2 * φ 0) = (gpre : ℝ) * (4 * φ 0 ^ 2) := by ring
      have e2 : Q * (2 * φ 0) = 2 * φ 0 * Q := by ring
      rw [e1, e2]; exact h3
    have h5 : (gpre : ℝ) * (2 * φ 0) ≤ Q := le_of_mul_le_mul_right h4 h2φ
    have h6 : (gpre : ℝ) ≤ Q / (2 * φ 0) := by rw [le_div_iff₀ h2φ]; exact h5
    have h7 : (gpre : ℝ) ≤ (A : ℝ) := h6.trans (Nat.le_ceil _)
    exact_mod_cast h7
  have h1 : a * (gpre + gpost) + a ≤ a * A + a * B := by
    calc a * (gpre + gpost) + a = a * gpre + a * (gpost + 1) := by ring
      _ ≤ a * A + a * B := Nat.add_le_add (Nat.mul_le_mul_left a hgpre)
          (Nat.mul_le_mul_left a hgpost)
  have h2 : (a + 1) * A = a * A + A := by ring
  have h3 : (a + 1) * B = a * B + B := by ring
  have := hc t
  omega

end Accounting

end Lemmata.FrankWolfe

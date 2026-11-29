module

public import Lemmata.NesterovExactRate.NAGRelativeForcedSolve
public import Lemmata.NesterovExactRate.NAGRelativeGradientGain
public import Lemmata.NesterovExactRate.NAGRelativeParsevalGain
public import Lemmata.NesterovExactRate.NAGRelativeConditionalUpper
public import Lemmata.NesterovExactRate.NAGRelativeSeparatorChoice

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Finite induction for the upper-bound proof.  All sequence estimates below
are proved before they are applied to an actual NAG trajectory. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

namespace FiniteInduction

theorem energy_nonneg {d : ℕ} (u : Seq d) (n : ℕ) : 0 ≤ energy u n :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_mono {d : ℕ} (u : Seq d) {m n : ℕ} (h : m ≤ n) :
    energy u m ≤ energy u n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro i _ _
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_add_le {d : ℕ} (u v : Seq d) (n : ℕ) :
    energy (u + v) n ≤ 2 * energy u n + 2 * energy v n := by
  simp only [energy, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (u j i - v j i)]

theorem energy_smul {d : ℕ} (u : Seq d) (b : ℝ) (n : ℕ) :
    energy (b • u) n = b ^ 2 * energy u n := by
  simp [energy, mul_pow, Finset.mul_sum]

def clip {d : ℕ} (u : Seq d) (n : ℕ) : Seq d :=
  fun j ↦ if j < n then u j else 0

theorem clip_l2 {d : ℕ} (u : Seq d) (n : ℕ) : InL2 (clip u n) := by
  apply (summable_nat_add_iff n).mp
  simp [clip, Nat.not_lt.mpr (Nat.le_add_left _ _)]

theorem clip_total {d : ℕ} (u : Seq d) (n : ℕ) :
    totalEnergy (clip u n) = energy u n := by
  unfold totalEnergy energy
  rw [tsum_eq_sum (s := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [clip, Finset.mem_range.mp hj]
  · intro j hj
    simp [clip, Finset.mem_range.not.mp hj]

theorem total_le_of_prefix_le {d : ℕ} (u : Seq d) (b : ℝ)
    (h : ∀ n, energy u n ≤ b) : InL2 u ∧ totalEnergy u ≤ b := by
  have hu : InL2 u := summable_of_sum_range_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h
  exact ⟨hu, hu.tsum_le_of_sum_range_le h⟩

theorem l2_add {d : ℕ} {u v : Seq d} (hu : InL2 u) (hv : InL2 v) :
    InL2 (u + v) := by
  apply (total_le_of_prefix_le (u + v) (2 * totalEnergy u + 2 * totalEnergy v) ?_).1
  intro n
  exact (energy_add_le u v n).trans (add_le_add
    (mul_le_mul_of_nonneg_left (prefix_energy_le_total u hu n) (by norm_num))
    (mul_le_mul_of_nonneg_left (prefix_energy_le_total v hv n) (by norm_num)))

theorem total_add_le {d : ℕ} {u v : Seq d} (hu : InL2 u) (hv : InL2 v) :
    totalEnergy (u + v) ≤ 2 * totalEnergy u + 2 * totalEnergy v := by
  apply (total_le_of_prefix_le (u + v) (2 * totalEnergy u + 2 * totalEnergy v) ?_).2
  intro n
  exact (energy_add_le u v n).trans (add_le_add
    (mul_le_mul_of_nonneg_left (prefix_energy_le_total u hu n) (by norm_num))
    (mul_le_mul_of_nonneg_left (prefix_energy_le_total v hv n) (by norm_num)))

theorem l2_smul {d : ℕ} {u : Seq d} (hu : InL2 u) (b : ℝ) : InL2 (b • u) := by
  simpa [InL2, mul_pow, Finset.mul_sum] using hu.mul_left (b ^ 2)

theorem total_smul {d : ℕ} (u : Seq d) (b : ℝ) :
    totalEnergy (b • u) = b ^ 2 * totalEnergy u := by
  simp only [totalEnergy, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, tsum_mul_left]

theorem energy_succ {d : ℕ} (u : Seq d) (n : ℕ) :
    energy u (n + 1) = energy u n + ∑ i, (u n i) ^ 2 := by
  simp only [energy, Finset.sum_range_succ]

theorem delay_energy {d : ℕ} (u : Seq d) (k n : ℕ) :
    energy (delay u k) n = energy u (n - k) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy_succ, ih]
    by_cases hk : k ≤ n
    · rw [show n + 1 - k = n - k + 1 by omega, energy_succ]
      simp only [delay, hk, ite_true]
    · have hn : n - k = 0 := by omega
      have hn' : n + 1 - k = 0 := by omega
      simp [delay, hk, hn, hn', energy]

theorem response_as_delays {d : ℕ} (g : StableRationalKernel) (u : Seq d)
    (n N : ℕ) (hn : n < N) (i : Fin d) :
    response g u n i = ∑ k ∈ Finset.range N, g.impulse k * delay u k n i := by
  unfold response
  calc
    _ = ∑ k ∈ Finset.range (n + 1), g.impulse k * delay u k n i := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
      simp [delay, hkn]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      have hkn : ¬k ≤ n := by simpa using Finset.mem_range.not.mp hk
      simp [delay, hkn]

theorem response_square_le {d : ℕ} (g : StableRationalKernel) (u : Seq d)
    (n N : ℕ) (hn : n < N) (i : Fin d) :
    (response g u n i) ^ 2 ≤ (∑' k, |g.impulse k|) *
      ∑ k ∈ Finset.range N, |g.impulse k| * (delay u k n i) ^ 2 := by
  rw [response_as_delays g u n N hn i]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (r := fun k ↦ g.impulse k * delay u k n i)
    (f := fun k ↦ |g.impulse k|)
    (g := fun k ↦ |g.impulse k| * (delay u k n i)^2)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ by positivity)
    (fun k _ ↦ by rw [mul_pow]; nlinarith [sq_abs (g.impulse k)])
  exact h.trans (mul_le_mul_of_nonneg_right
    (g.summable_impulse.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by positivity))

theorem response_energy_le {d : ℕ} (g : StableRationalKernel) (u : Seq d) (N : ℕ) :
    energy (response g u) N ≤ (∑' k, |g.impulse k|) ^ 2 * energy u N := by
  let b := ∑' k, |g.impulse k|
  have hb : 0 ≤ b := tsum_nonneg fun _ ↦ abs_nonneg _
  calc
    energy (response g u) N ≤
        ∑ n ∈ Finset.range N, ∑ i, b *
          ∑ k ∈ Finset.range N, |g.impulse k| * (delay u k n i)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro i _
      exact response_square_le g u n N (Finset.mem_range.mp hn) i
    _ = b * ∑ k ∈ Finset.range N, |g.impulse k| * energy (delay u k) N := by
      simp only [energy, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
      rw [Finset.sum_comm]
    _ ≤ b * ∑ k ∈ Finset.range N, |g.impulse k| * energy u N := by
      apply mul_le_mul_of_nonneg_left _ hb
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [delay_energy]
      exact energy_mono u (Nat.sub_le _ _)
    _ = b * (∑ k ∈ Finset.range N, |g.impulse k|) * energy u N := by
      rw [← Finset.sum_mul, mul_assoc]
    _ ≤ b ^ 2 * energy u N := by
      have hm := g.summable_impulse.sum_le_tsum (Finset.range N)
        (fun _ _ ↦ abs_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm hb) (energy_nonneg u N)]

theorem response_bounded {d : ℕ} (g : StableRationalKernel) :
    Bounded (response (d := d) g) :=
  ⟨∑' k, |g.impulse k|, tsum_nonneg fun _ ↦ abs_nonneg _, response_energy_le g⟩

theorem response_total_le {d : ℕ} (g : StableRationalKernel) (u : Seq d)
    (hu : InL2 u) :
    totalEnergy (response g u) ≤ (∑' k, |g.impulse k|) ^ 2 * totalEnergy u := by
  apply (total_le_of_prefix_le _ _ ?_).2
  intro N
  exact (response_energy_le g u N).trans (mul_le_mul_of_nonneg_left
    (prefix_energy_le_total u hu N) (sq_nonneg _))

open MeasureTheory Filter SourceFourier
open scoped Topology

/-- The already proved interpolation and quantitative inequality work at every
parameter in the finite induction, with the same constants. -/
theorem homotopy_energy_bound (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (hq1 : q < 1) (S : SeparatorData) (hS : Separates s q S)
    (g : StableRationalKernel) (hg : KernelMatches s q g) (a : Instance (s^2))
    (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) (e v w : Seq a.d)
    (he : InL2 e) (hv : InL2 v) (hw : InL2 w)
    (hfb : Feedback g (scaled b (centeredScaledGradient a q)) (e, 0) (v, w)) :
    totalEnergy v + totalEnergy w ≤
      (gamma s q S / alpha s q S) * totalEnergy e := by
  have hc := performance_constants_positive s q hs hq hgap S hS
  have hm := (frequency_constants_positive s q hs hq hgap S hS).2.1
  have hi := ((finite_delay_cycle_multiplier s hs q hq S hS.1).2.2 a b hb).2
  have heq : w = scaled b (centeredScaledGradient a q) v := by
    funext n i
    simpa using hfb.2 n i
  have hid := source_supply_identification a.d (multiplier s q S a.d)
    (multiplier_admissible s q S a.d) v w hv hw
    (canonicalFourier hv) (canonicalFourier hw)
    (canonical_fourier_represents hv) (canonical_fourier_represents hw)
  obtain ⟨value, hvalue, hlim⟩ := hi v hv (heq ▸ hw)
  have hlim' : Tendsto (prefixSupply (multiplier s q S a.d) v w) atTop (nhds value) := by
    change Tendsto (fun N ↦ prefixSupply (multiplier s q S a.d) v w N) atTop (nhds value)
    simpa only [prefixSupply, heq] using hlim
  have hsoft : 0 ≤ sourceSupply (multiplier s q S a.d)
      (canonicalFourier hv) (canonicalFourier hw) :=
    (tendsto_nhds_unique hlim' hid.2) ▸ hvalue
  have hp := integrated_performance_bound s q hs hq hgap hq1 S hS g hg
    v w e hv hw he hfb.1
  have hbound : alpha s q S * (totalEnergy v + totalEnergy w) ≤
      gamma s q S * totalEnergy e := by
    nlinarith [mul_nonneg hm.le (total_energy_nonneg w)]
  rw [show (gamma s q S / alpha s q S) * totalEnergy e =
    (gamma s q S * totalEnergy e) / alpha s q S by ring]
  exact (le_div_iff₀ hc.1).mpr (by nlinarith [hbound])

/-- Enlarging the initialization by a truncated gradient gives exactly the
desired prefix at the next parameter. No summability premise is needed. -/
theorem prefix_agreement (s q : ℝ) (g : StableRationalKernel)
    (hg : KernelMatches s q g) (a : Instance (s^2)) (b h : ℝ)
    (e v w v' w' : Seq a.d) (N : ℕ)
    (hfb : Feedback g (scaled (b + h) (centeredScaledGradient a q)) (e, 0) (v, w))
    (hfb' : Feedback g (scaled b (centeredScaledGradient a q))
      (e + h • response g (clip (centeredScaledGradient a q v) N), 0) (v', w')) :
    ∀ n < N, v' n = v n := by
  simp only [Feedback] at hfb hfb'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    funext i
    rw [hfb'.1 n i, hfb.1 n i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      matching_response_past s q g hg]
    rw [Finset.mul_sum]
    simp_rw [hfb'.2, hfb.2]
    simp only [scaled, Pi.zero_apply, add_zero]
    have heq (k : ℕ) (hk : k ∈ Finset.range n) :
        centeredScaledGradient a q v' k i = centeredScaledGradient a q v k i := by
      have hk' : k < n := Finset.mem_range.mp hk
      exact congrArg (fun x : Vector a.d ↦ x i)
        (centered_gradient_current a q v' v k (ih k hk' (by omega)))
    have hclip (k : ℕ) (hk : k ∈ Finset.range n) :
        clip (centeredScaledGradient a q v) N k i = centeredScaledGradient a q v k i := by
      simp [clip, show k < N by have := Finset.mem_range.mp hk; omega]
    calc
      _ = (∑ k ∈ Finset.range n, impulse s q (n-k) *
          (b * centeredScaledGradient a q v k i)) +
          (e n i + ∑ k ∈ Finset.range n, h *
            (impulse s q (n-k) * centeredScaledGradient a q v k i)) := by
        congr 1
        · exact Finset.sum_congr rfl fun k hk ↦ by rw [heq k hk]
        · congr 1
          exact Finset.sum_congr rfl fun k hk ↦ by rw [hclip k hk]
      _ = _ := by
        rw [add_comm (e n i), ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring

/-- The finite induction proves membership for every square-summable forcing.
The only conditional bound used here is a proved theorem, not a new premise. -/
theorem internal_l2 (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (hq1 : q < 1) (S : SeparatorData) (hS : Separates s q S)
    (g : StableRationalKernel) (hg : KernelMatches s q g) (a : Instance (s^2))
    (e v w : Seq a.d) (he : InL2 e)
    (hfb : Feedback g (centeredScaledGradient a q) (e, 0) (v, w)) :
    InL2 v ∧ InL2 w := by
  let c := max 1 (gamma s q S / alpha s q S)
  let b := ∑' k, |g.impulse k|
  let l := s^2 - 1
  have hc : 1 ≤ c := le_max_left _ _
  have hc0 : 0 ≤ c := by linarith
  have hb : 0 ≤ b := tsum_nonneg fun _ ↦ abs_nonneg _
  have hl : 0 ≤ l := by dsimp [l]; nlinarith
  have hbounded := (scaled_gradient_bounded_causal (s^2) (by nlinarith) q hq a).2.1
  obtain ⟨m, hm⟩ := exists_nat_gt (4*c*b^2*l^2 + 1)
  have hmpos : 0 < (m : ℝ) := by nlinarith [mul_nonneg hc0 (mul_nonneg (sq_nonneg b) (sq_nonneg l))]
  have hmsq : 4*c*b^2*l^2 < (m : ℝ)^2 := by nlinarith [mul_nonneg hc0 (mul_nonneg (sq_nonneg b) (sq_nonneg l))]
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hparam (j : ℕ) (hj : j ≤ m) : (j : ℝ)/(m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hmpos.le,
      (div_le_one hmpos).mpr (by exact_mod_cast hj)⟩
  have hind : ∀ j : ℕ, j ≤ m → ∀ e v w : Seq a.d, InL2 e →
      Feedback g (scaled ((j : ℝ)/(m : ℝ)) (centeredScaledGradient a q))
        (e, 0) (v, w) → InL2 v ∧ InL2 w := by
    intro j
    induction j with
    | zero =>
      intro _ e v w he hfb
      have hw : w = 0 := by
        funext n i
        simpa [scaled] using hfb.2 n i
      have hv : v = e := by
        funext n i
        simpa [hw, response] using hfb.1 n i
      subst v
      subst w
      exact ⟨he, by simp [InL2]⟩
    | succ j ih =>
      intro hj e v w he hfb
      have hj' : j ≤ m := by omega
      have hnext : ((j+1 : ℕ) : ℝ)/(m : ℝ) =
          (j : ℝ)/(m : ℝ) + 1/(m : ℝ) := by push_cast; ring
      have hpref : ∀ N, energy v N ≤ 4*c*totalEnergy e := by
        intro N
        let u := clip (centeredScaledGradient a q v) N
        let e' := e + (1/(m : ℝ)) • response g u
        have hu : InL2 u := clip_l2 _ N
        have hgu : InL2 (response g u) := bounded_maps_l2 (response_bounded g) hu
        have he' : InL2 e' := l2_add he (l2_smul hgu _)
        let z := forcedSolve s q a ((j : ℝ)/(m : ℝ)) (e', 0)
        have hz := forced_solve_feedback s q g hg a ((j : ℝ)/(m : ℝ)) (e', 0)
        have hz' : Feedback g (scaled ((j : ℝ)/(m : ℝ)) (centeredScaledGradient a q))
            (e', 0) z := hz
        obtain ⟨hv', hw'⟩ := ih hj' e' z.1 z.2 he' hz'
        have hsame := prefix_agreement s q g hg a ((j : ℝ)/(m : ℝ)) (1/(m : ℝ))
          e v w z.1 z.2 N (by simpa only [hnext] using hfb) hz'
        have henergy : energy v N = energy z.1 N := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [hsame n (Finset.mem_range.mp hn)]
        have hgain := homotopy_energy_bound s q hs hq hgap hq1 S hS g hg a
          ((j : ℝ)/(m : ℝ)) (hparam j hj') e' z.1 z.2 he' hv' hw' hz'
        have hfirst : energy v N ≤ c * totalEnergy e' := by
          rw [henergy]
          calc
            _ ≤ totalEnergy z.1 := prefix_energy_le_total _ hv' N
            _ ≤ totalEnergy z.1 + totalEnergy z.2 := le_add_of_nonneg_right (total_energy_nonneg _)
            _ ≤ (gamma s q S / alpha s q S) * totalEnergy e' := hgain
            _ ≤ c * totalEnergy e' := mul_le_mul_of_nonneg_right
              (le_max_right _ _) (total_energy_nonneg _)
        have hclip : totalEnergy u ≤ l^2 * energy v N := by
          rw [clip_total]
          exact centered_gradient_prefix_gain a (by nlinarith : 1 < s^2) q hq v N
        have he'bound : totalEnergy e' ≤ 2 * totalEnergy e +
            2 * (1/(m : ℝ))^2 * b^2 * l^2 * energy v N := by
          calc
            _ ≤ 2 * totalEnergy e + 2 * totalEnergy ((1/(m : ℝ)) • response g u) :=
              total_add_le he (l2_smul hgu _)
            _ = 2 * totalEnergy e + 2 * (1/(m : ℝ))^2 * totalEnergy (response g u) := by
              rw [total_smul]; ring
            _ ≤ 2 * totalEnergy e + 2 * (1/(m : ℝ))^2 * (b^2 * totalEnergy u) := by
              gcongr
              exact response_total_le g u hu
            _ ≤ 2 * totalEnergy e + 2 * (1/(m : ℝ))^2 * (b^2 * (l^2 * energy v N)) := by
              gcongr
            _ = _ := by ring
        have hbound := hfirst.trans (mul_le_mul_of_nonneg_left he'bound hc0)
        have hscaled := mul_le_mul_of_nonneg_left hbound (sq_nonneg (m : ℝ))
        have hid : (m : ℝ)^2 * (c * (2 * totalEnergy e +
            2 * (1/(m : ℝ))^2 * b^2 * l^2 * energy v N)) =
            2*c*totalEnergy e*(m : ℝ)^2 + 2*c*b^2*l^2*energy v N := by
          field_simp
        rw [hid] at hscaled
        have hsmall := mul_le_mul_of_nonneg_right hmsq.le (energy_nonneg v N)
        apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hmpos)).mp
        nlinarith only [hscaled, hsmall]
      have hv : InL2 v := (total_le_of_prefix_le v (4*c*totalEnergy e) hpref).1
      have hw : w = scaled (((j+1 : ℕ) : ℝ)/(m : ℝ)) (centeredScaledGradient a q) v := by
        funext n i
        simpa using hfb.2 n i
      exact ⟨hv, hw ▸ bounded_maps_l2 (SourceFourier.scaled_bounded hbounded _) hv⟩
  apply hind m le_rfl e v w he
  have hscale : scaled ((m : ℝ)/(m : ℝ)) (centeredScaledGradient a q) =
      centeredScaledGradient a q := by
    funext u n i
    simp [scaled, hmne]
  simpa only [hscale] using hfb

end FiniteInduction

/-- Actual initialized NAG signals are square summable by finite induction,
with no ClassicalInputs or external stability premise. -/
theorem actual_internal_l2_finite (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (hq1 : q < 1) (S : SeparatorData) (hS : Separates s q S)
    (g : StableRationalKernel) (hg : KernelMatches s q g) (a : Instance (s^2)) :
    InL2 (barredQuery s q a) ∧ InL2 (barredSigma s q a) := by
  have he := (free_response_hasSum s q hs hq hgap a).summable
  exact FiniteInduction.internal_l2 s q hs hq hgap hq1 S hS g hg a
    (freeResponse s q a) (barredQuery s q a) (barredSigma s q a) he
    (standard_start_feedback s q hs hq g hg a)

/-- The quantitative rate bound for a given strict separator is unconditional. -/
theorem geometric_error_finite_induction (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (hq1 : q < 1) (S : SeparatorData) (hS : Separates s q S)
    (a : Instance (s^2)) (n : ℕ) :
    errorReal a n ≤ rateConstant s q S * q^n := by
  let g := nagKernel s q hs hq hgap
  have hg : KernelMatches s q g := nag_kernel_matches s q hs hq hgap
  obtain ⟨hv, hw⟩ := actual_internal_l2_finite s q hs hq hgap hq1 S hS g hg a
  exact geometric_error_of_internal_l2 s q hs hq hgap hq1 S hS g hg a hv hw n

/-- Every strict trial factor below one has a bound fixed before the instance. -/
theorem uniform_error_bound_finite_induction (s q : ℝ) (hs : 1 < s)
    (hqs : qStar s < q) (hq1 : q < 1) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ a : Instance (s^2), ∀ n : ℕ, errorReal a n ≤ b*q^n := by
  obtain ⟨hq, hgap, S, hS⟩ := separator_data_above_optimum s q hs hqs hq1
  exact ⟨rateConstant s q S, rate_constant_ge_one s q S,
    fun a n ↦ geometric_error_finite_induction s q hs hq hgap hq1 S hS a n⟩

/-- The separator implication also includes factors at least one; no upper
restriction on q is inserted into the manuscript proposition. -/
theorem strict_separator_uniform_bound (s q : ℝ) (hs : 1 < s)
    (hgap : qZero s < q) (S : SeparatorData) (hS : Separates s q S) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ a : Instance (s^2), ∀ n : ℕ, errorReal a n ≤ b*q^n := by
  by_cases hq1 : q < 1
  · have hq : 0 < q := lt_of_le_of_lt (sq_nonneg _) hgap
    exact ⟨rateConstant s q S, rate_constant_ge_one s q S,
      fun a n ↦ geometric_error_finite_induction s q hs hq hgap hq1 S hS a n⟩
  · have ha := variational_optimum_attained s hs
    have hstar : qStar s < 1 := lt_of_le_of_lt ha.2.2.2 (by
      have hi : 0 < 1 / s := one_div_pos.mpr (by linarith)
      linarith)
    let r := (qStar s + 1)/2
    have hsr : qStar s < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hr0 : 0 ≤ r := (ha.1.1.trans hsr).le
    obtain ⟨b, hb, hbound⟩ := uniform_error_bound_finite_induction s r hs hsr hr1
    refine ⟨b, hb, fun a n ↦ (hbound a n).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 (by linarith) n) (by linarith)

/-- The manuscript proposition for unnormalized trajectories, including an
optimal initialization and dimension zero. The pair at time n is
(x_(n-1), x_n), so its initial value states the standard initialization. -/
theorem strict_separator_trajectory_bound (s q : ℝ) (hs : 1 < s)
    (hgap : qZero s < q) (S : SeparatorData) (hS : Separates s q S) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (d : ℕ) (f : Space d → ℝ),
      Differentiable ℝ f → StrongConvexOn Set.univ 1 f →
      LipschitzWith (s^2).toNNReal (gradient f) →
      ∀ xmin : Space d, IsMinOn f Set.univ xmin →
      ∀ (x0 : Space d) (v : ℕ → Space d × Space d),
      v 0 = (x0, x0) →
      (∀ n, v (n+1) = ((v n).2,
        (v n).2 + beta (s^2) • ((v n).2-(v n).1) -
          (1/(s^2)) • gradient f ((v n).2 + beta (s^2) • ((v n).2-(v n).1)))) →
      ∀ n, ‖(v n).2-xmin‖^2 ≤ b*q^n*‖x0-xmin‖^2 := by
  obtain ⟨b, hb, hbound⟩ := strict_separator_uniform_bound s q hs hgap S hS
  refine ⟨b, hb, ?_⟩
  intro d f hd hc hl xmin hm x0 v hv0 hv n
  by_cases hx : x0=xmin
  · have hg : gradient f xmin = 0 := by
      rw [gradient, (hm.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
    have hfixed : ∀ k, v k = (xmin, xmin) := by
      intro k
      induction k with
      | zero => simpa [hx] using hv0
      | succ k ih => simp [hv k, ih, hg]
    simp [hfixed n, hx]
  · have hdim : 1 ≤ d := by
      by_contra h
      have hz : d=0 := by omega
      subst d
      exact hx (Subsingleton.elim _ _)
    let a : Instance (s^2) :=
      ⟨d, hdim, f, hd, hc, hl, xmin, hm, x0, hx⟩
    have heq : ∀ k, v k = state a k := by
      intro k
      induction k with
      | zero => exact hv0
      | succ k ih => simp only [hv k, ih, state]; rfl
    have he := hbound a n
    change ‖iterate a n-xmin‖^2 / ‖x0-xmin‖^2 ≤ b*q^n at he
    have hpos : 0 < ‖x0-xmin‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    rw [heq n]
    exact (div_le_iff₀ hpos).mp he

end NAGRelative

end

end Lemmata.NesterovExactRate

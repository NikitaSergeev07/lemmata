module

public import Lemmata.BlockFW.Rates

@[expose] public section

/-!
# The adaptive step sizes (Remark 2.1 and Theorem 2.2)

An estimate is either the previous one times `η ≤ 1`, or it was increased after the condition of
Fact 2.1 failed, which for a convex `L`-smooth objective only happens below `L`; so
`M_t ≤ max(η^t M_0, τL)`. Over a window the weights `∑_k M_{t+k} D²` are then at most
`K max(η^{t+1} M_0, τL) D²`, which gives a transient bound for every window by the tangent line of
`ρ`, and from the first `n_0` with `η^{n_0 K} M_0 ≤ τL` on they are at most `KτLD²`, so Lemma 1.3
applies to the shifted sequence.
-/

namespace Lemmata.BlockFW

open scoped InnerProductSpace

universe u v

theorem huber_tangent' {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : x - b / 2 ≤ huber x b := by
  rcases hb.lt_or_eq with hb | hb
  · exact huber_tangent hb x
  · rw [← hb, huber_zero]; linarith [le_abs_self x]

/-- Remark 2.1. -/
theorem adaptive_bound {M : ℕ → ℝ} {η τ L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ)
    (hL : 0 < L) (h : IsAdaptiveEstimates M η τ L) :
    (∀ t, 0 < M t) ∧ ∀ t, M t ≤ max (η ^ t * M 0) (τ * L) := by
  have hpos : ∀ t, 0 < M t := by
    intro t
    induction t with
    | zero => exact h.1
    | succ t ih =>
      obtain ⟨j, hj, -⟩ := h.2 t
      rw [hj]
      have : 0 < τ ^ j := pow_pos (by linarith) j
      positivity
  refine ⟨hpos, fun t => ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨j, hj, hinc⟩ := h.2 t
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [hj, pow_zero, one_mul]
      have h1 : η * M t ≤ η * max (η ^ t * M 0) (τ * L) := mul_le_mul_of_nonneg_left ih hη0.le
      have h2 : η * max (η ^ t * M 0) (τ * L) ≤ max (η ^ (t + 1) * M 0) (τ * L) := by
        rw [mul_max_of_nonneg _ _ hη0.le, pow_succ]
        apply max_le_max (le_of_eq (by ring))
        exact mul_le_of_le_one_left (by positivity) hη1
      exact h1.trans h2
    · exact (hinc h0).le.trans (le_max_right _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Theorem 2.2. -/
theorem adaptive_rate_aux {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ} {grad : PiLp 2 E → PiLp 2 E}
    {L D η τ : ℝ} {K : ℕ} {I : ℕ → Finset ι} {M : ℕ → ℝ} {x v : ℕ → PiLp 2 E}
    {xstar : PiLp 2 E} (hC : ∀ i, Convex ℝ (C i)) (hcC : ∀ i, IsCompact (C i))
    (hne : ∀ i, (C i).Nonempty) (hL : 0 < L) (hD0 : 0 < D) (hK1 : 1 ≤ K) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hτ : 1 < τ) (hD : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D)
    (hconv : ConvexOn ℝ (prodSet C) f) (hg : ∀ y ∈ prodSet C, HasGradientAt f (grad y) y)
    (hxs : xstar ∈ prodSet C) (hopt : ∀ y ∈ prodSet C, f xstar ≤ f y) (hK : IsKActivated I K)
    (hM : IsAdaptiveEstimates M η τ L) (hrun : IsShortRun C grad I M x v)
    (hexit : ∀ t, ‖grad (x t) - grad (x (t + 1))‖ ^ 2 / (2 * M (t + 1)) ≤
      f (x t) - f (x (t + 1)) - ⟪grad (x (t + 1)), x t - x (t + 1)⟫_ℝ) :
    (∀ n : ℕ, 1 ≤ n → f (x (n * K)) - f xstar ≤
      K * max (η ^ ((n - 1) * K + 1) * M 0) (τ * L) * D ^ 2 / 2 -
        extraGap C grad I K x ((n - 1) * K)) ∧
    ∀ n₀ : ℕ, η ^ (n₀ * K) * M 0 ≤ τ * L →
      f (x ((n₀ + 1) * K)) - f xstar ≤ K * τ * L * D ^ 2 / 2 - extraGap C grad I K x (n₀ * K) ∧
      ∀ q : ℕ, 2 ≤ q → f (x ((n₀ + q) * K)) - f xstar ≤ 2 * (K * τ * L * D ^ 2) /
        ((q : ℝ) - 1 + 2 * (K * τ * L * D ^ 2) / (f (x ((n₀ + 1) * K)) - f xstar) +
          ∑ p ∈ Finset.Ico 1 q, (2 * extraGap C grad I K x ((n₀ + p) * K) /
            (f (x ((n₀ + 1) * K)) - f xstar) +
            (extraGap C grad I K x ((n₀ + p) * K) / (f (x ((n₀ + 1) * K)) - f xstar)) ^ 2)) := by
  have hmem := run_mem hC hrun
  have hCb := prodSet_bounded hcC
  obtain ⟨hMpos, hMb⟩ := adaptive_bound hη0 hη1 hτ hL hM
  obtain ⟨-, hwin⟩ := convex_progress_aux hC hcC hne hD hconv hg hxs hopt hMpos hK hrun hexit
  have hA0 : ∀ t, 0 ≤ extraGap C grad I K x t :=
    fun t => Finset.sum_nonneg fun k _ => partialGap_nonneg hCb _ _ (hmem _) _
  have hh0 : ∀ t, 0 ≤ f (x t) - f xstar := fun t => by linarith [hopt _ (hmem t)]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hτL : 0 < τ * L := by positivity
  -- the window weights
  have hweight : ∀ t, ∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2 ≤
      K * max (η ^ (t + 1) * M 0) (τ * L) * D ^ 2 := by
    intro t
    calc ∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2
        ≤ ∑ _k ∈ Finset.range K, max (η ^ (t + 1) * M 0) (τ * L) * D ^ 2 := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine (hMb _).trans (max_le_max ?_ le_rfl)
          apply mul_le_mul_of_nonneg_right _ (hMpos 0).le
          exact pow_le_pow_of_le_one hη0.le hη1 (by omega)
      _ = K * max (η ^ (t + 1) * M 0) (τ * L) * D ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hwpos : ∀ t, 0 ≤ ∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2 :=
    fun t => Finset.sum_nonneg fun k _ => mul_nonneg (hMpos _).le (sq_nonneg _)
  constructor
  · -- the transient bound
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [add_tsub_cancel_right]
    have hw := hwin (m * K)
    have htan := huber_tangent' (hwpos (m * K))
      (f (x (m * K)) - f xstar + extraGap C grad I K x (m * K))
    have hW := hweight (m * K)
    rw [show m * K + K = (m + 1) * K by ring] at hw
    linarith
  · intro n₀ hn₀
    -- from `n₀` on, the weights are at most `KτLD²`
    have hwin' : ∀ p, huber (f (x ((n₀ + p) * K)) - f xstar + extraGap C grad I K x ((n₀ + p) * K))
        (K * τ * L * D ^ 2) ≤ (f (x ((n₀ + p) * K)) - f xstar) -
          (f (x ((n₀ + (p + 1)) * K)) - f xstar) := by
      intro p
      have hw := hwin ((n₀ + p) * K)
      have hle : ∑ k ∈ Finset.range K, M ((n₀ + p) * K + k + 1) * D ^ 2 ≤ K * τ * L * D ^ 2 := by
        refine (hweight _).trans (le_of_eq ?_)
        rw [max_eq_right]
        · ring
        · calc η ^ ((n₀ + p) * K + 1) * M 0 ≤ η ^ (n₀ * K) * M 0 := by
                apply mul_le_mul_of_nonneg_right _ (hMpos 0).le
                exact pow_le_pow_of_le_one hη0.le hη1 (by nlinarith)
            _ ≤ τ * L := hn₀
      have := huber_anti' (hwpos _) hle (f (x ((n₀ + p) * K)) - f xstar +
        extraGap C grad I K x ((n₀ + p) * K))
      rw [show (n₀ + (p + 1)) * K = (n₀ + p) * K + K by ring]
      linarith
    have hb0 : 0 < (K : ℝ) * τ * L * D ^ 2 := by positivity
    obtain ⟨-, h1, hq⟩ := huber_recursion_aux (h := fun p => f (x ((n₀ + p) * K)) - f xstar)
      (a := fun p => extraGap C grad I K x ((n₀ + p) * K)) hb0 (fun p => hh0 _) (fun p => hA0 _)
      hwin'
    simp only [add_zero] at h1
    refine ⟨by linarith, fun q hq2 => hq q hq2⟩

namespace Proof

theorem adaptive_estimate_bound : AdaptiveEstimateBound := by
  intro M η τ L hη0 hη1 hτ hL h
  exact adaptive_bound hη0 hη1 hτ hL h

theorem adaptive_rate : AdaptiveRate.{u, v} := by
  intro ι _ _ E _ _ _ C f grad L D η τ K I M x v xstar hC hcC hne hL hD0 hK1 hη0 hη1 hτ hD hconv
    hg hxs hopt hK hM hrun hexit
  exact adaptive_rate_aux hC hcC hne hL hD0 hK1 hη0 hη1 hτ hD hconv hg hxs hopt hK hM hrun hexit

end Proof

end Lemmata.BlockFW

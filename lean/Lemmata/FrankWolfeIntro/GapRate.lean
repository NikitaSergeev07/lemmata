module

public import Lemmata.FrankWolfeIntro.Proof

@[expose] public section

/-!
# Theorem 4.5: the Frank–Wolfe gap

Summing `γ_k g_k ≤ h_k - h_{k+1} + γ_k² L D²/2` over the second half `k₀ ≤ k ≤ t` of the run, with
`k₀ = ⌊(t+2)/2⌋`, `h_{k₀} ≤ 2 L D²/(k₀+2)` and `Σ 1/(k+2)² ≤ 1/(k₀+1) - 1/(t+2)`, bounds the
smallest gap `g_k` in that window by `6.75 L D²/(t+2)`. This argument on real sequences is
`gap_rate_abstract` of the core (`FrankWolfe/Proof/Sequences.lean`).
-/

namespace Lemmata.FrankWolfeIntro

open Lemmata.FrankWolfe

universe u

namespace Proof

theorem gap_rate : GapRate.{u} := by
  intro E _ _ C lmo f L h xStar hxs x₀ hx₀ t ht
  have hγI : ∀ k : ℕ, ∀ y ∈ C, (openLoopStep 2 : ℕ → E → ℝ) k y ∈ Set.Icc (0 : ℝ) 1 :=
    fun k _ _ => by
      show (2 : ℝ) / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1
      exact ⟨by positivity, by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
  set x := fwIterates lmo (fderiv ℝ f) (openLoopStep 2) x₀ with hx
  have hmem : ∀ k, x k ∈ C := fwIterates_mem h.convex h.lmo_mem (fderiv ℝ f) hγI hx₀
  have hK : (0 : ℝ) ≤ L * Metric.diam C ^ 2 := by positivity
  have hA : ∀ k : ℕ, 2 / ((k : ℝ) + 2) * fderiv ℝ f (x k) (x k - lmo (fderiv ℝ f (x k))) ≤
      (f (x k) - f xStar) - (f (x (k + 1)) - f xStar) +
        (2 / ((k : ℝ) + 2)) ^ 2 * (L * Metric.diam C ^ 2) / 2 := by
    intro k
    have hprog := h.isSmooth.progress (x k) (lmo (fderiv ℝ f (x k))) (2 / ((k : ℝ) + 2))
    have hd : ‖lmo (fderiv ℝ f (x k)) - x k‖ ≤ Metric.diam C := by
      exact norm_sub_le_diam h.isCompact.isBounded (h.lmo_mem _) (hmem k)
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hc : (0 : ℝ) ≤ (2 / ((k : ℝ) + 2)) ^ 2 * L / 2 := by positivity
    have hsucc : x (k + 1) = x k + (2 / ((k : ℝ) + 2)) • (lmo (fderiv ℝ f (x k)) - x k) := rfl
    rw [hsucc]
    nlinarith [mul_le_mul_of_nonneg_left hd2 hc]
  have hB : ∀ k : ℕ, 1 ≤ k → f (x k) - f xStar ≤ 2 * (L * Metric.diam C ^ 2) / ((k : ℝ) + 2) := by
    intro k hk
    have := rate_of_dominated h (step := openLoopStep 2) hγI (fun _ _ _ => Or.inl le_rfl) hxs hx₀
      k hk
    have e : 2 * (L : ℝ) * Metric.diam C ^ 2 = 2 * (L * Metric.diam C ^ 2) := by ring
    rw [e] at this
    exact this
  have hC : ∀ k, 0 ≤ f (x k) - f xStar := fun k => by linarith [hxs.2 _ (hmem k)]
  obtain ⟨τ, hτ, hb⟩ := gap_rate_abstract
    (g := fun k => fderiv ℝ f (x k) (x k - lmo (fderiv ℝ f (x k))))
    (h := fun k => f (x k) - f xStar) hK hA hB hC t ht
  refine ⟨τ, hτ, ?_⟩
  rw [fwGap_eq_lmo h.isLMO]
  have e : 27 / 4 * (L : ℝ) * Metric.diam C ^ 2 / ((t : ℝ) + 2) =
      27 / 4 * (L * Metric.diam C ^ 2) / ((t : ℝ) + 2) := by ring
  rw [e]
  exact hb

end Proof

end Lemmata.FrankWolfeIntro

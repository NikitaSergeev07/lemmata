module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Sequence lemmas

Facts about real sequences that turn the per-step guarantees of an algorithm into a rate. They do
not mention the algorithm.

*Drop-step accounting.* Algorithms with active sets alternate between steps that contract the
primal gap and may enlarge the active set by one vertex, and drop steps that only remove a vertex.
A drop step needs an earlier step that added the vertex, so at least half of the steps contract.
-/

namespace Lemmata.FrankWolfe

/-- **Drop-step accounting**, general form. Let `P k t` be a property of time `t` after `k`
progress steps. If every step from a time with `P k t` is either a progress step, giving
`P (k + 1) (t + 1)` while the counter `c` grows by at most one, or a drop step, keeping `P k` while
`c` drops by at least one, then the first `t` steps split into `k` progress steps and `b` drop
steps with `c t + b ≤ c 0 + k` and `P k t`. -/
theorem drop_step_induction {c : ℕ → ℕ} {P : ℕ → ℕ → Prop} (h0 : P 0 0)
    (hstep : ∀ t k, P k t → (P (k + 1) (t + 1) ∧ c (t + 1) ≤ c t + 1) ∨
      (P k (t + 1) ∧ c (t + 1) + 1 ≤ c t)) :
    ∀ t, ∃ k b : ℕ, k + b = t ∧ c t + b ≤ c 0 + k ∧ P k t := by
  intro t
  induction t with
  | zero => exact ⟨0, 0, rfl, le_rfl, h0⟩
  | succ t ih =>
    obtain ⟨k, b, hkb, hc, hP⟩ := ih
    rcases hstep t k hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k + 1, b, by omega, by omega, h1⟩
    · exact ⟨k, b + 1, by omega, by omega, h1⟩

/-- **Drop-step accounting.** Let every step either contract `h` by the factor `q ≥ 0` while the
counter `c` grows by at most one, or not increase `h` while `c` drops by at least one. Then the
first `t` steps split into `k` contracting steps and `b` drop steps with `c t + b ≤ c 0 + k`, and
`h t ≤ q ^ k * h 0`. -/
theorem drop_step_count {h : ℕ → ℝ} {c : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ t, (h (t + 1) ≤ q * h t ∧ c (t + 1) ≤ c t + 1) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t)) :
    ∀ t, ∃ k b : ℕ, k + b = t ∧ c t + b ≤ c 0 + k ∧ h t ≤ q ^ k * h 0 :=
  drop_step_induction (P := fun k t => h t ≤ q ^ k * h 0) (by simp) fun t k hP =>
    (hstep t).imp
      (fun ⟨h1, h2⟩ => ⟨by
        calc h (t + 1) ≤ q * h t := h1
          _ ≤ q * (q ^ k * h 0) := mul_le_mul_of_nonneg_left hP hq
          _ = q ^ (k + 1) * h 0 := by ring, h2⟩)
      (fun ⟨h1, h2⟩ => ⟨h1.trans hP, h2⟩)

/-- With `q ≤ 1`, `h 0 ≥ 0` and a counter that never falls below its initial value, drop-step
accounting gives a geometric rate at half speed: `h t ≤ q ^ ⌈t/2⌉ * h 0`. -/
theorem drop_step_geometric {h : ℕ → ℝ} {c : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : 0 ≤ h 0) (hc : ∀ t, c 0 ≤ c t)
    (hstep : ∀ t, (h (t + 1) ≤ q * h t ∧ c (t + 1) ≤ c t + 1) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t)) :
    ∀ t, h t ≤ q ^ ((t + 1) / 2) * h 0 := by
  intro t
  obtain ⟨k, b, hkb, hcard, hh⟩ := drop_step_count hq hstep t
  have hk : (t + 1) / 2 ≤ k := by have := hc t; omega
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 hk) h0)

end Lemmata.FrankWolfe

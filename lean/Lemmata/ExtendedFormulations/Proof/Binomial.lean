module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Binomial coefficients

Exponential lower bounds on binomial coefficients, for the counting arguments of the entries
that build on the core.
-/

namespace Lemmata.ExtendedFormulations

/-- The central binomial coefficient `C(2k, k)` is at least `2^k`. -/
theorem two_pow_le_centralBinom (k : ℕ) : 2 ^ k ≤ Nat.centralBinom k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h1 : (k + 1) * (2 * Nat.centralBinom k) ≤ (k + 1) * Nat.centralBinom (k + 1) := by
      rw [h]
      nlinarith [Nat.centralBinom_pos k]
    have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * Nat.centralBinom k := Nat.mul_le_mul_left 2 ih
      _ ≤ Nat.centralBinom (k + 1) := h2

/-- For `2 k ≤ n` the binomial coefficient `C(n, k)` is at least `2^k`. -/
theorem two_pow_le_choose {n k : ℕ} (h : 2 * k ≤ n) : 2 ^ k ≤ n.choose k :=
  (two_pow_le_centralBinom k).trans (by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_choose k h)

end Lemmata.ExtendedFormulations

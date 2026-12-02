module

public import Lemmata.SmallIndex.Defs

@[expose] public section

/-!
# Inequalities between binomial coefficients and factorials

The numerical facts used in the proof of the theorem on subgroups of small index.
-/

namespace Lemmata.SmallIndex.Proof

open Nat

/-- Binomial coefficients increase up to the middle: `C(n, k) ≤ C(n, u)` for
`k ≤ u ≤ n - k`. -/
theorem choose_le_choose_of_mid {n k u : ℕ} (hk : k ≤ u) (hu : u + k ≤ n) :
    n.choose k ≤ n.choose u := by
  have key : ∀ v, k ≤ v → 2 * v ≤ n → n.choose k ≤ n.choose v := by
    intro v hkv
    induction v, hkv using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ v hkv ih =>
        intro hv
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : 2 * u ≤ n
  · exact key u hk h
  · have h1 : n.choose u = n.choose (n - u) := (Nat.choose_symm (by omega)).symm
    rw [h1]
    exact key (n - u) (by omega) (by omega)

/-- `C(n, k) ≤ C(n, w) C(n - w, k - w)` for `w ≤ k`. -/
theorem choose_le_choose_mul {n k w : ℕ} (hw : w ≤ k) :
    n.choose k ≤ n.choose w * (n - w).choose (k - w) := by
  rw [← Nat.choose_mul hw]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hw)

/-- `4 C(d, k) ≤ C(d, ⌊d/2⌋)` for `d ≥ 9` and `4k ≤ d`, except for `d = 9` and `k = 2`. -/
theorem four_mul_choose_le_middle {d k : ℕ} (hd : 9 ≤ d) (hk : 4 * k ≤ d)
    (h9 : d = 9 → k ≤ 1) : 4 * d.choose k ≤ d.choose (d / 2) := by
  by_cases hd9 : d = 9
  · have hk1 := h9 hd9
    subst hd9
    interval_cases k <;> decide
  by_cases hd14 : 14 ≤ d
  · obtain ⟨e, rfl⟩ : ∃ e, d = k + (e + 1) := ⟨d - k - 1, by omega⟩
    have h1 := Nat.choose_succ_right_eq (k + (e + 1)) k
    have h2 := Nat.choose_succ_right_eq (k + (e + 1)) (k + 1)
    have h3 : k + (e + 1) - k = e + 1 := by omega
    have h4 : k + (e + 1) - (k + 1) = e := by omega
    rw [h3] at h1
    rw [h4] at h2
    have h5 : 4 * ((k + 1) * (k + 2)) ≤ (e + 1) * e := by nlinarith
    have h6 : (k + (e + 1)).choose (k + 2) * ((k + 1) * (k + 2)) =
        (k + (e + 1)).choose k * ((e + 1) * e) := by
      calc (k + (e + 1)).choose (k + 2) * ((k + 1) * (k + 2))
          = ((k + (e + 1)).choose (k + 1 + 1) * (k + 1 + 1)) * (k + 1) := by ring
        _ = ((k + (e + 1)).choose (k + 1) * e) * (k + 1) := by rw [h2]
        _ = ((k + (e + 1)).choose (k + 1) * (k + 1)) * e := by ring
        _ = ((k + (e + 1)).choose k * (e + 1)) * e := by rw [h1]
        _ = (k + (e + 1)).choose k * ((e + 1) * e) := by ring
    have h7 : 4 * (k + (e + 1)).choose k ≤ (k + (e + 1)).choose (k + 2) := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (k + 1) * (k + 2) by positivity)
      rw [h6]
      calc 4 * (k + (e + 1)).choose k * ((k + 1) * (k + 2))
          = (k + (e + 1)).choose k * (4 * ((k + 1) * (k + 2))) := by ring
        _ ≤ (k + (e + 1)).choose k * ((e + 1) * e) := Nat.mul_le_mul_left _ h5
    exact h7.trans (Nat.choose_le_middle _ _)
  · have hd' : d ≤ 13 := by omega
    have hk' : k ≤ 3 := by omega
    interval_cases d <;> interval_cases k <;> first | omega | decide

/-- `2^(2m - 1) ≤ m!` for `m ≥ 8`. -/
theorem two_pow_le_factorial {m : ℕ} (hm : 8 ≤ m) : 2 ^ (2 * m - 1) ≤ m ! := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have h1 : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
      rw [h1, pow_add, Nat.factorial_succ, mul_comm]
      exact Nat.mul_le_mul (by omega) ih

/-- `2 C(d, k) ≤ ⌈d/2⌉!` for `d ≥ 9` and `4k ≤ d`, except for `d = 9` and `k = 2`. -/
theorem two_mul_choose_le_factorial {d k : ℕ} (hd : 9 ≤ d) (hk : 4 * k ≤ d)
    (h9 : d = 9 → k ≤ 1) : 2 * d.choose k ≤ ((d + 1) / 2)! := by
  by_cases hd9 : d = 9
  · have hk1 := h9 hd9
    subst hd9
    interval_cases k <;> decide
  by_cases hd15 : 15 ≤ d
  · have h1 := four_mul_choose_le_middle hd hk h9
    have h2 := Nat.choose_le_two_pow d (d / 2)
    have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h4 : 2 * d.choose k ≤ 2 ^ (d - 1) := by omega
    have h5 : 2 ^ (d - 1) ≤ 2 ^ (2 * ((d + 1) / 2) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact h4.trans (h5.trans (two_pow_le_factorial (by omega)))
  · have hd' : d ≤ 14 := by omega
    have hk' : k ≤ 3 := by omega
    interval_cases d <;> interval_cases k <;> first | omega | decide

end Lemmata.SmallIndex.Proof

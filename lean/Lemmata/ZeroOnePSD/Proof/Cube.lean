module

public import Lemmata.ZeroOnePSD.Proof.Counting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# 0/1 polytopes

The points of `{0, 1}^n` are separated with values at most `n`: for a point `x`, the affine
function `z ↦ (|x| - 1) + ∑ i, (1 - 2 x i) z i` is the Hamming distance to `x` minus one at the
points of `{0, 1}^n`. There are `2 ^ 2 ^ n` sets of such points, and the bound of the counting
theorem is smaller if `64 n r⁴ < 2 ^ n`.
-/

namespace Lemmata.ZeroOnePSD

open Matrix Lemmata.ExtendedFormulations

variable {n : ℕ}

/-- The point of `{0, 1}^n` of a Boolean vector. -/
def cubePoint (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

/-- The linear part of the function that separates the point of `x`: the vector `1 - 2 x`. -/
def cubeNormal (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then -1 else 1

/-- The constant part of the function that separates the point of `x`: the number of ones of `x`
minus one. -/
def cubeConst (x : Fin n → Bool) : ℝ :=
  ∑ i, (if x i then (1 : ℝ) else 0) - 1

/-- The separating function of `x` at the point of `y` is the Hamming distance minus one. -/
theorem cube_value (x y : Fin n → Bool) :
    cubeConst x + cubeNormal x ⬝ᵥ cubePoint y = ∑ i, (if x i = y i then (0 : ℝ) else 1) - 1 := by
  unfold cubeConst cubeNormal cubePoint dotProduct
  rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hx : x i with _ | _ <;> rcases hy : y i with _ | _ <;> simp [hx, hy]

/-- The points of `{0, 1}^n` are separated with values at most `n`. -/
theorem isSeparated_cube (n : ℕ) :
    IsSeparated (cubePoint (n := n)) cubeNormal cubeConst (n : ℝ) := by
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun x y => ?_⟩
  · rw [cube_value]
    simp
  · rw [cube_value]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon
      push Not at hcon
      exact hxy (funext hcon)
    have h1 : (if x i = y i then (0 : ℝ) else 1) ≤ ∑ i, (if x i = y i then (0 : ℝ) else 1) :=
      Finset.single_le_sum (f := fun i => if x i = y i then (0 : ℝ) else 1)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    have h0 : (if x i = y i then (0 : ℝ) else 1) = 1 := by simp [hi]
    rw [h0] at h1
    linarith
  · rw [cube_value]
    have h1 : ∑ i, (if x i = y i then (0 : ℝ) else 1) ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    linarith

/-- The points of the cube have entries `0` and `1`. -/
theorem cubePoint_apply (x : Fin n → Bool) (i : Fin n) : cubePoint x i = 0 ∨ cubePoint x i = 1 := by
  unfold cubePoint
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For `n ≥ 15` the cubic polynomial of the small case is below `2 ^ n`. -/
theorem cube_small_lt (n : ℕ) (hn : 15 ≤ n) : (4 * n ^ 2 + 6 * n + 1) * (2 * n + 1) < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have h3 : 15 * n ^ 2 ≤ n ^ 3 :=
        calc 15 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
          _ = n ^ 3 := by ring
      have h4 : 15 * n ≤ n ^ 2 :=
        calc 15 * n ≤ n * n := Nat.mul_le_mul_right _ hn
          _ = n ^ 2 := by ring
      have e1 : (4 * (n + 1) ^ 2 + 6 * (n + 1) + 1) * (2 * (n + 1) + 1) =
          8 * n ^ 3 + 40 * n ^ 2 + 64 * n + 33 := by ring
      have e2 : (4 * n ^ 2 + 6 * n + 1) * (2 * n + 1) = 8 * n ^ 3 + 16 * n ^ 2 + 8 * n + 1 := by
        ring
      rw [e1, pow_succ 2 n]
      rw [e2] at ih
      omega

/-- The exponent of the counting bound is below `2 ^ n`. -/
theorem cube_exponent_lt (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (h : 64 * n * r ^ 4 < 2 ^ n) :
    (n + 1 + (4 * n + 5) * r ^ 2) * (n + 1 + r ^ 2) < 2 ^ n := by
  by_cases hcase : n + 1 ≤ r ^ 2
  · have h1 : n + 1 + r ^ 2 ≤ 2 * r ^ 2 := by omega
    have h2 : n + 1 + (4 * n + 5) * r ^ 2 ≤ 10 * n * r ^ 2 := by nlinarith
    calc (n + 1 + (4 * n + 5) * r ^ 2) * (n + 1 + r ^ 2) ≤ 10 * n * r ^ 2 * (2 * r ^ 2) :=
          Nat.mul_le_mul h2 h1
      _ = 20 * n * r ^ 4 := by ring
      _ ≤ 64 * n * r ^ 4 := by nlinarith [Nat.zero_le (n * r ^ 4)]
      _ < 2 ^ n := h
  · have hrn : r ^ 2 ≤ n := by omega
    have h1 : (n + 1 + (4 * n + 5) * r ^ 2) * (n + 1 + r ^ 2) ≤
        (4 * n ^ 2 + 6 * n + 1) * (2 * n + 1) := by
      refine Nat.mul_le_mul ?_ (by omega)
      nlinarith
    by_cases hn15 : 15 ≤ n
    · exact h1.trans_lt (cube_small_lt n hn15)
    · have hr3 : r ≤ 3 := by
        by_contra hcon
        have : 16 ≤ r ^ 2 := by nlinarith
        omega
      interval_cases n <;> interval_cases r <;> simp_all

/-- The bound of the counting theorem for the cube is below the number of sets of points. -/
theorem countingBound_cube_lt (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (h : 64 * n * r ^ 4 < 2 ^ n) :
    countingBound n (2 ^ n) r n < 2 ^ 2 ^ n := by
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hr4 : r ^ 4 < 2 ^ n := by nlinarith [Nat.zero_le (n * r ^ 4), Nat.zero_le (r ^ 4)]
  have hr1 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hr2 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right hr (by norm_num)
  have hD : n + 1 + r ^ 2 ≤ 2 ^ (n + 1) := by
    rw [pow_succ 2 n]
    omega
  have hG : 8 * (n + 1 + r ^ 2) * r * 2 ^ n * n + 3 ≤ 2 ^ (4 * n + 5) := by
    have h1 : 8 * (n + 1 + r ^ 2) * r * 2 ^ n * n ≤ 8 * 2 ^ (n + 1) * 2 ^ n * 2 ^ n * 2 ^ n := by
      have hr' : r ≤ 2 ^ n := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hD) hr') le_rfl)
        hn2.le
    have h2 : 8 * 2 ^ (n + 1) * 2 ^ n * 2 ^ n * 2 ^ n = 2 ^ (4 * n + 4) := by ring
    have h3 : 3 ≤ 2 ^ (4 * n + 4) :=
      (show 3 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : 2 ^ (4 * n + 5) = 2 ^ (4 * n + 4) + 2 ^ (4 * n + 4) := by ring
    omega
  have hbase : 2 ^ n * (8 * (n + 1 + r ^ 2) * r * 2 ^ n * n + 3) ^ r ^ 2 + 1 ≤
      2 ^ (n + 1 + (4 * n + 5) * r ^ 2) := by
    have h1 : (8 * (n + 1 + r ^ 2) * r * 2 ^ n * n + 3) ^ r ^ 2 ≤ 2 ^ ((4 * n + 5) * r ^ 2) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hG _
    have h2 : 2 ^ n * (8 * (n + 1 + r ^ 2) * r * 2 ^ n * n + 3) ^ r ^ 2 ≤
        2 ^ (n + (4 * n + 5) * r ^ 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 ^ (n + 1 + (4 * n + 5) * r ^ 2) = 2 * 2 ^ (n + (4 * n + 5) * r ^ 2) := by ring
    have h4 : 1 ≤ 2 ^ (n + (4 * n + 5) * r ^ 2) := Nat.one_le_two_pow
    omega
  unfold countingBound
  calc (2 ^ n * (8 * (n + 1 + r ^ 2) * r * 2 ^ n * n + 3) ^ r ^ 2 + 1) ^ (n + 1 + r ^ 2)
      ≤ (2 ^ (n + 1 + (4 * n + 5) * r ^ 2)) ^ (n + 1 + r ^ 2) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((n + 1 + (4 * n + 5) * r ^ 2) * (n + 1 + r ^ 2)) := (pow_mul _ _ _).symm
    _ < 2 ^ 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (cube_exponent_lt n r hn hr h)

namespace Proof

/-- **0/1 polytopes with high semidefinite extension complexity.** For `n ≥ 1` and
`64 n r⁴ < 2 ^ n` there is a set of points of `{0, 1}^n` whose convex hull has semidefinite
extension complexity at least `r`. -/
theorem zeroOne_polytopes (n r : ℕ) (hn : 1 ≤ n) (h : 64 * n * r ^ 4 < 2 ^ n) :
    ∃ X : Set (Fin n → ℝ), (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) ∧
      (r : ℕ∞) ≤ xcPSD (convexHull ℝ X) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, fun x hx => absurd hx (Set.notMem_empty x), by simp⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ X ∈ (Finset.univ : Finset (Finset (Fin n → Bool))),
      xcPSD (convexHull ℝ (cubePoint '' (X : Set (Fin n → Bool)))) < r := fun X _ =>
    hcon _ (by
      rintro _ ⟨x, -, rfl⟩ i
      exact cubePoint_apply x i)
  have hcount := card_le_countingBound cubePoint cubeNormal cubeConst n r (isSeparated_cube n)
    Finset.univ hall
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_bool] at hcount
  exact absurd hcount (not_le.mpr (countingBound_cube_lt n r hn hr h))

/-- **0/1 polytopes with high semidefinite extension complexity**, with one set for all
admissible `r`. -/
theorem zeroOne_polytopes_all (n : ℕ) (hn : 1 ≤ n) :
    ∃ X : Set (Fin n → ℝ), (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ r : ℕ, 64 * n * r ^ 4 < 2 ^ n → (r : ℕ∞) ≤ xcPSD (convexHull ℝ X) := by
  classical
  have h0 : 64 * n * 0 ^ 4 < 2 ^ n := by simp
  have hspec := Nat.findGreatest_spec (P := fun r => 64 * n * r ^ 4 < 2 ^ n) (Nat.zero_le (2 ^ n))
    h0
  obtain ⟨X, hX, hr⟩ := zeroOne_polytopes n _ hn hspec
  refine ⟨X, hX, fun r h => le_trans ?_ hr⟩
  have hle : r ≤ 2 ^ n := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact Nat.zero_le _
    · have h1 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
      nlinarith [Nat.zero_le (n * r ^ 4), Nat.zero_le (r ^ 4)]
  exact_mod_cast Nat.le_findGreatest (P := fun r => 64 * n * r ^ 4 < 2 ^ n) hle h

end Proof

end Lemmata.ZeroOnePSD

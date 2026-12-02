module

public import Lemmata.ZeroOnePSD.Proof.Counting
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Polygons with integral vertices

The points `(t, t²)`, `t = 1, …, 2 d`, are separated with values at most `4 d²`: the tangent of
the parabola at `(t, t²)`, shifted by one, gives the affine function `(x, y) ↦ y - 2 t x + t² - 1`,
with the value `(s - t)² - 1` at `(s, s²)`. There are at least `2 ^ d` sets of `d` of these
points, and the bound of the counting theorem is smaller if `64 r⁴ (⌊log₂ d⌋ + 1) < d`.
-/

namespace Lemmata.ZeroOnePSD

open Matrix Lemmata.ExtendedFormulations

variable {d : ℕ}

/-- The `i`-th point of the parabola, `(i + 1, (i + 1)²)`. -/
def polyPoint (i : Fin (2 * d)) : Fin 2 → ℝ :=
  parabolaPoint ((i : ℕ) + 1)

/-- The linear part of the function that separates the `i`-th point. -/
def polyNormal (i : Fin (2 * d)) : Fin 2 → ℝ :=
  ![-2 * (((i : ℕ) + 1 : ℕ) : ℝ), 1]

/-- The constant part of the function that separates the `i`-th point. -/
def polyConst (i : Fin (2 * d)) : ℝ :=
  (((i : ℕ) + 1 : ℕ) : ℝ) ^ 2 - 1

/-- The separating function of the `i`-th point at the `j`-th point. -/
theorem poly_value (i j : Fin (2 * d)) :
    polyConst i + polyNormal i ⬝ᵥ polyPoint j = (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ 2 - 1 := by
  simp only [polyConst, polyNormal, polyPoint, parabolaPoint, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one]
  ring

/-- The points of the parabola are separated with values at most `4 d²`. -/
theorem isSeparated_polygon (d : ℕ) :
    IsSeparated (polyPoint (d := d)) polyNormal polyConst ((4 * d ^ 2 : ℕ) : ℝ) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · rw [poly_value]
    simp
  · rw [poly_value]
    have hne : (i : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
      nlinarith
  · rw [poly_value]
    have hi : ((i : ℕ) : ℝ) ≤ 2 * d := by exact_mod_cast i.2.le
    have hj : ((j : ℕ) : ℝ) ≤ 2 * d := by exact_mod_cast j.2.le
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith

/-- The bound of the counting theorem for the parabola is below `2 ^ d`. -/
theorem countingBound_polygon_lt (d r : ℕ) (hr : 1 ≤ r)
    (h : 64 * r ^ 4 * (Nat.log 2 d + 1) < d) :
    countingBound 2 (2 * d) r (4 * d ^ 2) < 2 ^ d := by
  set L := Nat.log 2 d + 1 with hL
  have hL1 : 1 ≤ L := by omega
  have hdL : d < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) d
  have hr4 : r ^ 4 < d := by nlinarith [Nat.zero_le (r ^ 4 * L), Nat.zero_le (r ^ 4)]
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  have hr3 : r ^ 3 ≤ r ^ 4 := Nat.pow_le_pow_right hr (by norm_num)
  have hD : 2 + 1 + r ^ 2 ≤ 4 * r ^ 2 := by omega
  have hG : 8 * (2 + 1 + r ^ 2) * r * (2 * d) * (4 * d ^ 2) + 3 ≤ 2 ^ (4 * L + 9) := by
    have h1 : 8 * (2 + 1 + r ^ 2) * r * (2 * d) * (4 * d ^ 2) =
        64 * ((2 + 1 + r ^ 2) * r) * d ^ 3 := by ring
    have h2 : (2 + 1 + r ^ 2) * r ≤ 4 * d := by
      calc (2 + 1 + r ^ 2) * r ≤ 4 * r ^ 2 * r := Nat.mul_le_mul_right _ hD
        _ = 4 * r ^ 3 := by ring
        _ ≤ 4 * d := by omega
    have h3 : 64 * ((2 + 1 + r ^ 2) * r) * d ^ 3 ≤ 256 * d ^ 4 := by
      calc 64 * ((2 + 1 + r ^ 2) * r) * d ^ 3 ≤ 64 * (4 * d) * d ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = 256 * d ^ 4 := by ring
    have h4 : d ^ 4 ≤ 2 ^ (4 * L) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hdL.le 4
    have h5 : 2 ^ (4 * L + 9) = 256 * 2 ^ (4 * L) + 256 * 2 ^ (4 * L) := by ring
    have h6 : 1 ≤ 2 ^ (4 * L) := Nat.one_le_two_pow
    omega
  have hbase : 2 * d * (8 * (2 + 1 + r ^ 2) * r * (2 * d) * (4 * d ^ 2) + 3) ^ r ^ 2 + 1 ≤
      2 ^ (L + 2 + (4 * L + 9) * r ^ 2) := by
    have h1 : (8 * (2 + 1 + r ^ 2) * r * (2 * d) * (4 * d ^ 2) + 3) ^ r ^ 2 ≤
        2 ^ ((4 * L + 9) * r ^ 2) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hG _
    have h2 : 2 * d ≤ 2 ^ (L + 1) := by
      rw [pow_succ 2 L]
      omega
    have h3 : 2 * d * (8 * (2 + 1 + r ^ 2) * r * (2 * d) * (4 * d ^ 2) + 3) ^ r ^ 2 ≤
        2 ^ (L + 1 + (4 * L + 9) * r ^ 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul h2 h1
    have h4 : 2 ^ (L + 2 + (4 * L + 9) * r ^ 2) = 2 * 2 ^ (L + 1 + (4 * L + 9) * r ^ 2) := by
      ring
    have h5 : 1 ≤ 2 ^ (L + 1 + (4 * L + 9) * r ^ 2) := Nat.one_le_two_pow
    omega
  have hexp : (L + 2 + (4 * L + 9) * r ^ 2) * (2 + 1 + r ^ 2) < d := by
    have h1 : L + 2 + (4 * L + 9) * r ^ 2 ≤ 16 * L * r ^ 2 := by nlinarith
    calc (L + 2 + (4 * L + 9) * r ^ 2) * (2 + 1 + r ^ 2) ≤ 16 * L * r ^ 2 * (4 * r ^ 2) :=
          Nat.mul_le_mul h1 hD
      _ = 64 * r ^ 4 * L := by ring
      _ < d := h
  unfold countingBound
  calc (2 * d * (8 * (2 + 1 + r ^ 2) * r * (2 * d) * (4 * d ^ 2) + 3) ^ r ^ 2 + 1) ^
        (2 + 1 + r ^ 2)
      ≤ (2 ^ (L + 2 + (4 * L + 9) * r ^ 2)) ^ (2 + 1 + r ^ 2) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((L + 2 + (4 * L + 9) * r ^ 2) * (2 + 1 + r ^ 2)) := (pow_mul _ _ _).symm
    _ < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hexp

namespace Proof

/-- **Polygons with integral vertices and high semidefinite extension complexity.** If
`64 r⁴ (⌊log₂ d⌋ + 1) < d`, there are `d` numbers `t` between `1` and `2 d` such that the convex
hull of the points `(t, t²)` has semidefinite extension complexity at least `r`. -/
theorem integral_polygons (d r : ℕ) (h : 64 * r ^ 4 * (Nat.log 2 d + 1) < d) :
    ∃ T : Finset ℕ, T.card = d ∧ (∀ t ∈ T, 1 ≤ t ∧ t ≤ 2 * d) ∧
      (r : ℕ∞) ≤ xcPSD (convexHull ℝ (parabolaPoint '' (T : Set ℕ))) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨Finset.Icc 1 d, by simp, fun t ht => ?_, by simp⟩
    rw [Finset.mem_Icc] at ht
    omega
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective fun i : Fin (2 * d) => (i : ℕ) + 1 := fun i j e =>
    Fin.ext (by simpa using e)
  have hall : ∀ X ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (2 * d))),
      xcPSD (convexHull ℝ (polyPoint '' (X : Set (Fin (2 * d))))) < r := by
    intro X hX
    have hcard : (X.image fun i : Fin (2 * d) => (i : ℕ) + 1).card = d := by
      rw [Finset.card_image_of_injective _ hinj, (Finset.mem_powersetCard.mp hX).2]
    have hrange : ∀ t ∈ X.image fun i : Fin (2 * d) => (i : ℕ) + 1, 1 ≤ t ∧ t ≤ 2 * d := by
      intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      have := i.2
      omega
    have h1 := hcon _ hcard hrange
    have e : parabolaPoint '' ((X.image fun i : Fin (2 * d) => (i : ℕ) + 1 : Finset ℕ) : Set ℕ) =
        polyPoint '' (X : Set (Fin (2 * d))) := by
      rw [Finset.coe_image, Set.image_image]
      rfl
    rwa [e] at h1
  have hcount := card_le_countingBound polyPoint polyNormal polyConst (4 * d ^ 2) r
    (isSeparated_polygon d) _ hall
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcount
  have h1 : 2 ^ d ≤ (2 * d).choose d := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact two_pow_le_centralBinom d
  exact absurd (h1.trans hcount) (not_le.mpr (countingBound_polygon_lt d r hr h))

/-- The points `(t, t²)` with `1 ≤ t ≤ 2 d` are in convex position. -/
theorem parabolaPoint_notMem_convexHull (d : ℕ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, 1 ≤ t ∧ t ≤ 2 * d) {t : ℕ} (ht : t ∈ T) :
    parabolaPoint t ∉ convexHull ℝ (parabolaPoint '' ((T.erase t : Finset ℕ) : Set ℕ)) := by
  obtain ⟨ht1, ht2⟩ := hT t ht
  let i : Fin (2 * d) := ⟨t - 1, by omega⟩
  have hi : polyPoint i = parabolaPoint t := by
    change parabolaPoint (t - 1 + 1) = parabolaPoint t
    rw [Nat.sub_add_cancel ht1]
  have hsub : parabolaPoint '' ((T.erase t : Finset ℕ) : Set ℕ) ⊆
      polyPoint '' {j : Fin (2 * d) | j ≠ i} := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Finset.mem_coe, Finset.mem_erase] at hs
    obtain ⟨hs1, hs2⟩ := hT s hs.2
    refine ⟨⟨s - 1, by omega⟩, fun e => hs.1 ?_, ?_⟩
    · have := congrArg Fin.val e
      simp only [i] at this
      omega
    · change parabolaPoint (s - 1 + 1) = parabolaPoint s
      rw [Nat.sub_add_cancel hs1]
  intro hmem
  rw [← hi] at hmem
  exact notMem_convexHull_of_isSeparated (isSeparated_polygon d) i {j | j ≠ i}
    (fun h => h rfl) (convexHull_mono hsub hmem)

/-- **Polygons with integral vertices and high semidefinite extension complexity**, with one
polygon for all admissible `r`. -/
theorem integral_polygons_all (d : ℕ) :
    ∃ T : Finset ℕ, T.card = d ∧ (∀ t ∈ T, 1 ≤ t ∧ t ≤ 2 * d) ∧
      (∀ t ∈ T, parabolaPoint t ∉
        convexHull ℝ (parabolaPoint '' ((T.erase t : Finset ℕ) : Set ℕ))) ∧
      ∀ r : ℕ, 64 * r ^ 4 * (Nat.log 2 d + 1) < d →
        (r : ℕ∞) ≤ xcPSD (convexHull ℝ (parabolaPoint '' (T : Set ℕ))) := by
  classical
  by_cases h0 : 64 * 0 ^ 4 * (Nat.log 2 d + 1) < d
  · have hspec := Nat.findGreatest_spec (P := fun r => 64 * r ^ 4 * (Nat.log 2 d + 1) < d)
      (Nat.zero_le d) h0
    obtain ⟨T, hcard, hrange, hr⟩ := integral_polygons d _ hspec
    refine ⟨T, hcard, hrange, fun t ht => parabolaPoint_notMem_convexHull d T hrange ht,
      fun r h => le_trans ?_ hr⟩
    have hle : r ≤ d := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact Nat.zero_le _
      · have h1 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
        nlinarith [Nat.zero_le (r ^ 4 * Nat.log 2 d), Nat.zero_le (r ^ 4)]
    exact_mod_cast Nat.le_findGreatest (P := fun r => 64 * r ^ 4 * (Nat.log 2 d + 1) < d) hle h
  · have hd : d = 0 := by
      by_contra hne
      exact h0 (by simpa using Nat.pos_of_ne_zero hne)
    subst hd
    exact ⟨∅, rfl, fun t ht => absurd ht (Finset.notMem_empty t),
      fun t ht => absurd ht (Finset.notMem_empty t), fun r h => absurd h (Nat.not_lt_zero _)⟩

end Proof

end Lemmata.ZeroOnePSD

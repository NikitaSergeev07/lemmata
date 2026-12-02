module

public import Lemmata.CommonInfoUDISJ.Proof.Fooling
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# Approximations of the cube

The slack matrix of the cube `[-1, 1]^n` has a fooling set of `2n` entries with value `2`, whose
crossed entries are `0` or `2`. The fooling set method for shifts bounds the extension complexity
of the polyhedra between the cube and its dilate by `ρ`, for `ρ - 1` of the order `1 / n²`. For
the cube `[0, 1]^n` the slack matrix of the cube in its dilate shifts only the rows of the
inequalities `x i ≤ 1`, and the method for shifts by rows gives the same bound. In both cases two
opposite inequalities have slacks with a constant sum, so the extension complexity of the pair is
the nonnegative rank of its slack matrix.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations
open scoped Pointwise

variable {n : ℕ}

/-- The vertex of the cube `[-1, 1]^n` with the signs `s`. -/
def signVec (s : Fin n → Bool) : Fin n → ℝ :=
  fun i => if s i then 1 else -1

/-- The slack of the inequality `x i ≤ ρ`, for `p = (i, true)`, or `-x i ≤ ρ`, for
`p = (i, false)`. -/
def cubeSlack (ρ : ℝ) (p : Fin n × Bool) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Fin n → ℝ) ρ -
    ((if p.2 then (1 : ℝ) else -1) • (LinearMap.proj p.1 : (Fin n → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

theorem cubeSlack_apply (ρ : ℝ) (p : Fin n × Bool) (x : Fin n → ℝ) :
    cubeSlack ρ p x = ρ - (if p.2 then (1 : ℝ) else -1) * x p.1 := by
  obtain ⟨i, σ⟩ := p
  cases σ <;> simp [cubeSlack]

/-- The slack matrix of the cube: the entry of the inequality `p = (i, σ)` and the vertex with
signs `s` is `0` if `s i = σ` and `2` otherwise. -/
def cubeMatrix (p : Fin n × Bool) (s : Fin n → Bool) : ℝ :=
  if s p.1 = p.2 then 0 else 2

/-- The cube is the convex hull of its vertices. -/
theorem cube_eq_hull : cube n = convexHull ℝ (Set.range (signVec (n := n))) := by
  have e1 : Set.range (signVec (n := n)) = Set.univ.pi fun _ => ({-1, 1} : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩ i
      by_cases hs : s i <;> simp [signVec, hs]
    · intro h
      refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
      rcases h i with hi | hi <;> simp [signVec, hi]
      norm_num
  have e2 : convexHull ℝ ({-1, 1} : Set ℝ) = Set.Icc (-1) 1 := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  rw [e1, convexHull_pi]
  ext x
  simp only [cube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, e2, Set.mem_Icc,
    abs_le]

/-- The dilate of the cube is the set where the slacks are nonnegative. -/
theorem smul_cube_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • cube n = {x | ∀ p, 0 ≤ cubeSlack ρ p x} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne']
  simp only [cube, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, cubeSlack_apply, sub_nonneg,
    Prod.forall, abs_le]
  constructor
  · intro h i σ
    have h1 := (h i).1
    have h2 := (h i).2
    rw [inv_mul_le_iff₀ hρ] at h2
    rw [← sub_nonneg] at h1
    have h3 : 0 ≤ ρ * (ρ⁻¹ * x i - -1) := mul_nonneg hρ.le h1
    have e : ρ * (ρ⁻¹ * x i - -1) = x i + ρ := by
      field_simp
      ring
    rw [e] at h3
    cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte]
      linarith
  · intro h i
    have h1 := h i true
    have h2 := h i false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
    constructor
    · rw [← sub_nonneg]
      have e : ρ⁻¹ * x i - -1 = ρ⁻¹ * (x i + ρ) := by
        field_simp
        ring
      rw [e]
      exact mul_nonneg (inv_pos.mpr hρ).le (by linarith)
    · rw [inv_mul_le_iff₀ hρ]
      linarith

/-- The slack matrix of the cube in its dilate is the shifted slack matrix of the cube. -/
theorem slackMatrix_cube (ρ : ℝ) :
    slackMatrix (cubeSlack (n := n) ρ) signVec = fun p s => cubeMatrix p s + (ρ - 1) := by
  ext p s
  change cubeSlack ρ p (signVec s) = _
  rw [cubeSlack_apply, cubeMatrix, signVec]
  obtain ⟨i, σ⟩ := p
  cases σ <;> cases hs : s i <;> simp <;> ring

/-- The vertex of the fooling set that belongs to the inequality `p = (i, σ)`: its signs are `σ`
before `i` and the opposite from `i` on. -/
def foolVertex (p : Fin n × Bool) : Fin n → Bool :=
  fun j => decide (j < p.1) == p.2

theorem cubeMatrix_foolVertex (p : Fin n × Bool) : cubeMatrix p (foolVertex p) = 2 := by
  obtain ⟨i, σ⟩ := p
  cases σ <;> simp [cubeMatrix, foolVertex]

theorem cubeMatrix_le (p : Fin n × Bool) (s : Fin n → Bool) : cubeMatrix p s ≤ 2 := by
  unfold cubeMatrix
  split_ifs <;> norm_num

/-- The entries of the inequalities and their vertices form a fooling set. -/
theorem cubeMatrix_fooling (p q : Fin n × Bool) (hpq : p ≠ q) :
    cubeMatrix p (foolVertex q) = 0 ∨ cubeMatrix q (foolVertex p) = 0 := by
  obtain ⟨i, σ⟩ := p
  obtain ⟨j, τ⟩ := q
  simp only [cubeMatrix, foolVertex]
  rcases lt_trichotomy i j with hij | hij | hij
  · have hji : ¬j < i := not_lt.mpr hij.le
    cases σ <;> cases τ <;> simp [hij, hji]
  · subst hij
    have hστ : σ ≠ τ := fun h => hpq (by rw [h])
    cases σ <;> cases τ <;> simp_all
  · have hji : ¬i < j := not_lt.mpr hij.le
    cases σ <;> cases τ <;> simp [hij, hji]

/-! ### The cube `[0, 1]^n` -/

/-- The vertex of the cube `[0, 1]^n` with the bits `s`. -/
def bitVec (s : Fin n → Bool) : Fin n → ℝ :=
  fun i => if s i then 1 else 0

/-- The slack of the inequality `x i ≤ ρ`, for `p = (i, true)`, or `0 ≤ x i`, for
`p = (i, false)`. -/
def unitSlack (ρ : ℝ) (p : Fin n × Bool) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  if p.2 then
    AffineMap.const ℝ (Fin n → ℝ) ρ - (LinearMap.proj p.1 : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  else (LinearMap.proj p.1 : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap

theorem unitSlack_apply (ρ : ℝ) (p : Fin n × Bool) (x : Fin n → ℝ) :
    unitSlack ρ p x = if p.2 then ρ - x p.1 else x p.1 := by
  obtain ⟨i, σ⟩ := p
  cases σ <;> simp [unitSlack]

/-- The unit cube is the convex hull of its vertices. -/
theorem unitCube_eq_hull : unitCube n = convexHull ℝ (Set.range (bitVec (n := n))) := by
  have e1 : Set.range (bitVec (n := n)) = Set.univ.pi fun _ => ({0, 1} : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩ i
      by_cases hs : s i <;> simp [bitVec, hs]
    · intro h
      refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
      rcases h i with hi | hi <;> simp [bitVec, hi]
  have e2 : convexHull ℝ ({0, 1} : Set ℝ) = Set.Icc 0 1 := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  rw [e1, convexHull_pi]
  ext x
  simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, e2,
    Set.mem_Icc]

/-- The dilate of the unit cube is the set where the slacks are nonnegative. -/
theorem smul_unitCube_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • unitCube n = {x | ∀ p, 0 ≤ unitSlack ρ p x} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne']
  simp only [unitCube, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, unitSlack_apply,
    Prod.forall]
  constructor
  · intro h i σ
    have h1 := (h i).1
    have h2 := (h i).2
    rw [inv_mul_le_iff₀ hρ] at h2
    have h3 : 0 ≤ ρ * (ρ⁻¹ * x i) := mul_nonneg hρ.le h1
    rw [mul_inv_cancel_left₀ hρ.ne'] at h3
    cases σ
    · simpa using h3
    · simp only [↓reduceIte]
      linarith
  · intro h i
    have h1 := h i true
    have h2 := h i false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
    exact ⟨mul_nonneg (inv_pos.mpr hρ).le h2, by rw [inv_mul_le_iff₀ hρ]; linarith⟩

/-- The slack matrix of the unit cube in its dilate: the slack matrix of the unit cube, with the
rows of the inequalities `x i ≤ 1` shifted by `ρ - 1`. -/
theorem slackMatrix_unitCube (ρ : ℝ) :
    slackMatrix (unitSlack (n := n) ρ) bitVec =
      fun p s => cubeMatrix p s / 2 + if p.2 then ρ - 1 else 0 := by
  ext p s
  change unitSlack ρ p (bitVec s) = _
  rw [unitSlack_apply, cubeMatrix, bitVec]
  obtain ⟨i, σ⟩ := p
  cases σ <;> cases hs : s i <;> simp

/-- The two rows of the inequalities of one coordinate add up to the constant `2`. -/
theorem cubeMatrix_add (i : Fin n) (s : Fin n → Bool) :
    cubeMatrix (i, true) s + cubeMatrix (i, false) s = 2 := by
  cases hs : s i <;> simp [cubeMatrix, hs]

namespace Proof

/-- **Approximations of the cube.** For `n ≥ 1` and `1 ≤ ρ ≤ 1 + 1 / (2 (2n - 1)²)`, every
polyhedron between the cube `[-1, 1]^n` and its dilate by `ρ` has extension complexity at least
`√2 · n`. -/
theorem xcPair_cube (hn : 1 ≤ n) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ρ - 1 ≤ 1 / (2 * (2 * (n : ℝ) - 1) ^ 2)) (r : ℕ)
    (h : xcPair (cube n) (ρ • cube n) ≤ r) : √2 * n ≤ r := by
  have hρ0 : 0 < ρ := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : xcPair (cube n) (ρ • cube n) =
      nonnegRank (fun p s => cubeMatrix p s + (ρ - 1) :
        Matrix (Fin n × Bool) (Fin n → Bool) ℝ) := by
    rw [smul_cube_eq hρ0, cube_eq_hull, sandwich_theorem, slackMatrix_cube]
    refine lpRank_eq_nonnegRank _ (⟨0, hn⟩, true) (⟨0, hn⟩, false) (2 * ρ) (fun s => ?_)
      ⟨fun _ => true, fun _ => false, ?_⟩
    · have := cubeMatrix_add (⟨0, hn⟩ : Fin n) s
      linarith
    · simp [cubeMatrix]
  rw [h1] at h
  have hcard : (Fintype.card (Fin n × Bool) : ℝ) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have hs2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hs2pos : 0 < √2 := sqrt_pos.mpr (by norm_num)
  have hs2lt : √2 < 2 := by nlinarith
  have hlog : logb 2 (Fintype.card (Fin n × Bool) / (√2 * n)) = 1 / 2 := by
    have e : (Fintype.card (Fin n × Bool) : ℝ) / (√2 * n) = √2 := by
      rw [hcard, div_eq_iff (by positivity)]
      nlinarith
    rw [e, logb, log_sqrt (by norm_num)]
    have hL : log 2 ≠ 0 := (log_pos one_lt_two).ne'
    field_simp
  exact foolingSet_shift (ι := Fin n × Bool) cubeMatrix id foolVertex 2 2 (ρ - 1) (√2 * n)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) (by norm_num)
    (by norm_num) (fun p => (cubeMatrix_foolVertex p).ge) (fun p q _ => cubeMatrix_le _ _)
    cubeMatrix_fooling (by linarith) (by positivity) (by rw [hcard]; nlinarith)
    (by
      rw [hlog, hcard]
      refine hρ.trans (le_of_eq ?_)
      have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp)
    r h

/-- **Approximations of the unit cube.** For `n ≥ 1` and `1 ≤ ρ ≤ 1 + 1 / (4 (2n - 1)²)`, every
polyhedron between the cube `[0, 1]^n` and its dilate by `ρ` has extension complexity at least
`√2 · n`. -/
theorem xcPair_unitCube (hn : 1 ≤ n) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ρ - 1 ≤ 1 / (4 * (2 * (n : ℝ) - 1) ^ 2)) (r : ℕ)
    (h : xcPair (unitCube n) (ρ • unitCube n) ≤ r) : √2 * n ≤ r := by
  have hρ0 : 0 < ρ := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : xcPair (unitCube n) (ρ • unitCube n) =
      nonnegRank (fun p s => cubeMatrix p s / 2 + (if p.2 then ρ - 1 else 0) :
        Matrix (Fin n × Bool) (Fin n → Bool) ℝ) := by
    rw [smul_unitCube_eq hρ0, unitCube_eq_hull, sandwich_theorem, slackMatrix_unitCube]
    refine lpRank_eq_nonnegRank _ (⟨0, hn⟩, true) (⟨0, hn⟩, false) ρ (fun s => ?_)
      ⟨fun _ => true, fun _ => false, ?_⟩
    · have := cubeMatrix_add (⟨0, hn⟩ : Fin n) s
      simp only [↓reduceIte, Bool.false_eq_true]
      linarith
    · simp [cubeMatrix]
  rw [h1] at h
  have hcard : (Fintype.card (Fin n × Bool) : ℝ) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have hs2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hs2pos : 0 < √2 := sqrt_pos.mpr (by norm_num)
  have hs2lt : √2 < 2 := by nlinarith
  have hlog : logb 2 (Fintype.card (Fin n × Bool) / (√2 * n)) = 1 / 2 := by
    have e : (Fintype.card (Fin n × Bool) : ℝ) / (√2 * n) = √2 := by
      rw [hcard, div_eq_iff (by positivity)]
      nlinarith
    rw [e, logb, log_sqrt (by norm_num)]
    have hL : log 2 ≠ 0 := (log_pos one_lt_two).ne'
    field_simp
  exact foolingSet_rowShift (ι := Fin n × Bool) (fun p s => cubeMatrix p s / 2) id foolVertex
    1 1 (ρ - 1) (√2 * n) (fun p => if p.2 then ρ - 1 else 0)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) (by norm_num)
    (by norm_num) (fun p => by rw [id, cubeMatrix_foolVertex]; norm_num)
    (fun p q _ => by have := cubeMatrix_le (id p) (foolVertex q); linarith)
    (fun p q hpq => by
      rcases cubeMatrix_fooling p q hpq with h0 | h0
      · exact Or.inl (by rw [id, h0, zero_div])
      · exact Or.inr (by rw [id, h0, zero_div]))
    (fun p => by split_ifs <;> linarith) (fun p => by split_ifs <;> linarith)
    (by positivity) (by rw [hcard]; nlinarith)
    (by
      rw [hlog, hcard]
      refine hρ.trans (le_of_eq ?_)
      have hd : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring)
    r h

end Proof

end Lemmata.CommonInfoUDISJ

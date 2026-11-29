module

public import Lemmata.FrankWolfe.Lp.Smooth
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-!
# The squared `ℓ_p` norm: derivative and smoothness

For `2 ≤ p < ∞`, the derivative of `‖·‖_p²` on `ℓ_p^n` at `u` is the functional `lpDual u`, with
`lpDual u u = 2‖u‖²`, and `‖·‖_p²` satisfies the quadratic upper bound
`‖u + h‖² ≤ ‖u‖² + lpDual u h + (p - 1)‖h‖²` (from `lp_sq_smooth_fun`). Hölder's inequality gives
`|lpDual u h| ≤ 2‖u‖‖h‖`, hence also the lower bound `lpDual u h ≤ ‖u + h‖² - ‖u‖²`, so `lpDual u`
is the Fréchet derivative of `‖·‖²` at `u` and `‖lpDual u‖ ≤ 2‖u‖`. These facts serve the
applications of Frank–Wolfe to `ℓ_p` spaces, such as the approximate Carathéodory theorem.
-/

namespace Lemmata.FrankWolfe.Lp

open Filter Topology

variable {n : ℕ} {p : ENNReal}

/-- The derivative of `‖·‖_p²` at `u`, as a continuous linear functional on `ℓ_p^n`. -/
noncomputable def lpDual (u : PiLp p (fun _ : Fin n => ℝ)) :
    StrongDual ℝ (PiLp p (fun _ : Fin n => ℝ)) :=
  ∑ i, (2 * (∑ j, (u j ^ 2) ^ (p.toReal / 2)) ^ (2 / p.toReal - 1) *
    ((u i ^ 2) ^ (p.toReal / 2 - 1) * u i)) • PiLp.proj p (fun _ : Fin n => ℝ) i

theorem lpDual_apply (u h : PiLp p (fun _ : Fin n => ℝ)) :
    lpDual u h = lpJ p.toReal (fun i => u i) (fun i => h i) := by
  simp only [lpDual, lpJ, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem lp_norm_sq (hr : 0 < p.toReal) (x : PiLp p (fun _ : Fin n => ℝ)) :
    ‖x‖ ^ 2 = (∑ i, (x i ^ 2) ^ (p.toReal / 2)) ^ (2 / p.toReal) := by
  rw [PiLp.norm_eq_sum hr]
  have e : ∀ y : ℝ, ‖y‖ ^ p.toReal = (y ^ 2) ^ (p.toReal / 2) := by
    intro y
    rw [Real.norm_eq_abs, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have key : ∀ S : ℝ, 0 ≤ S → (S ^ (1 / p.toReal)) ^ 2 = S ^ (2 / p.toReal) := by
    intro S hS
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
    congr 1; push_cast; ring
  rw [key _ (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))]
  simp only [e]

theorem lpDual_self (hr : 0 < p.toReal) (u : PiLp p (fun _ : Fin n => ℝ)) :
    lpDual u u = 2 * ‖u‖ ^ 2 := by
  rw [lpDual_apply, lp_norm_sq hr]
  unfold lpJ
  set S := ∑ i, (u i ^ 2) ^ (p.toReal / 2) with hS
  have hterm : ∀ i, (u i ^ 2) ^ (p.toReal / 2 - 1) * u i * u i = (u i ^ 2) ^ (p.toReal / 2) := by
    intro i
    by_cases hu : u i = 0
    · rw [hu]; simp [Real.zero_rpow (by positivity : p.toReal / 2 ≠ 0)]
    · have hpos : 0 < u i ^ 2 := by positivity
      rw [mul_assoc, ← sq, ← Real.rpow_add_one hpos.ne']
      congr 1; ring
  simp only [hterm]
  rw [← hS]
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (sq_nonneg (u i))
    (p.toReal / 2)) : (0 : ℝ) ≤ S) with h0 | hpos
  · have h0' : S = 0 := by rw [hS]; exact h0.symm
    rw [h0']; simp [Real.zero_rpow (by positivity : 2 / p.toReal ≠ 0)]
  · rw [mul_assoc, ← Real.rpow_add_one hpos.ne']
    congr 2; ring

theorem lp_sq_smooth (hp2 : 2 ≤ p.toReal) (u h : PiLp p (fun _ : Fin n => ℝ)) :
    ‖u + h‖ ^ 2 ≤ ‖u‖ ^ 2 + lpDual u h + (p.toReal - 1) * ‖h‖ ^ 2 := by
  have hr : 0 < p.toReal := by linarith
  rw [lp_norm_sq hr, lp_norm_sq hr, lp_norm_sq hr, lpDual_apply]
  simp only [PiLp.add_apply]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [lpJ, Real.zero_rpow (by positivity : 2 / p.toReal ≠ 0)]
  · exact lp_sq_smooth_fun hn hp2 (fun i => u i) (fun i => h i)

/-- Hölder's inequality for `lpDual`: `lpDual u h ≤ 2 ‖u‖ ‖h‖`. -/
theorem lpDual_le [Fact (1 ≤ p)] (hp2 : 2 ≤ p.toReal) (u h : PiLp p (fun _ : Fin n => ℝ)) :
    lpDual u h ≤ 2 * ‖u‖ * ‖h‖ := by
  have hr : 0 < p.toReal := by linarith
  rw [lpDual_apply]
  unfold lpJ
  have hnh : (∑ i, |h i| ^ p.toReal) ^ (1 / p.toReal) = ‖h‖ := by
    rw [PiLp.norm_eq_sum hr]; simp [Real.norm_eq_abs]
  have hnu : (∑ i, |u i| ^ p.toReal) ^ (1 / p.toReal) = ‖u‖ := by
    rw [PiLp.norm_eq_sum hr]; simp [Real.norm_eq_abs]
  set P := p.toReal with hP
  set S := ∑ i, (u i ^ 2) ^ (P / 2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sq_nonneg _) _
  set a : Fin n → ℝ := fun i => (u i ^ 2) ^ (P / 2 - 1) * u i with hadef
  have hpow : ∀ y : ℝ, (y ^ 2) ^ (P / 2) = |y| ^ P := by
    intro y
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have ha : ∀ i, |a i| = |u i| ^ (P - 1) := by
    intro i
    simp only [hadef]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), ← sq_abs, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _)]
    rcases eq_or_lt_of_le (abs_nonneg (u i)) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : P - 1 ≠ 0), mul_zero]
    · rw [mul_comm, ← Real.rpow_one_add' hpos.le (by push_cast; linarith)]
      congr 1; push_cast; ring
  have hq := Real.HolderConjugate.conjExponent (show 1 < P by linarith)
  have hHolder := Real.inner_le_Lp_mul_Lq Finset.univ a (fun i => h i) hq.symm
  beta_reduce at hHolder
  have hqP : (P - 1) * Real.conjExponent P = P := by
    unfold Real.conjExponent
    have : P - 1 ≠ 0 := by linarith
    field_simp
  have hsum : ∑ i, |a i| ^ Real.conjExponent P = S := by
    rw [hS]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha, ← Real.rpow_mul (abs_nonneg _), hqP, hpow]
  have hh : (∑ i, |h i| ^ P) ^ (1 / P) = ‖h‖ := hnh
  have hu : S ^ (1 / P) = ‖u‖ := by
    rw [← hnu, hS]; simp only [hpow]
  rw [hsum, hh] at hHolder
  have hinvq : 1 / Real.conjExponent P = (P - 1) / P := by
    unfold Real.conjExponent; field_simp
  rw [hinvq] at hHolder
  show 2 * S ^ (2 / P - 1) * ∑ i, a i * h i ≤ 2 * ‖u‖ * ‖h‖
  have hSx : 0 ≤ S ^ (2 / P - 1) := Real.rpow_nonneg hS0 _
  have hcomb : S ^ (2 / P - 1) * S ^ ((P - 1) / P) = S ^ (1 / P) := by
    rcases eq_or_lt_of_le hS0 with h0 | hpos
    · have hne : (P - 1) / P ≠ 0 := by apply div_ne_zero <;> linarith
      have hne' : 1 / P ≠ 0 := by positivity
      rw [← h0, Real.zero_rpow (x := (P - 1) / P) hne, mul_zero, Real.zero_rpow hne']
    · rw [← Real.rpow_add hpos]; congr 1; field_simp; ring
  calc 2 * S ^ (2 / P - 1) * ∑ i, a i * h i
      ≤ 2 * S ^ (2 / P - 1) * (S ^ ((P - 1) / P) * ‖h‖) :=
        mul_le_mul_of_nonneg_left hHolder (by positivity)
    _ = 2 * (S ^ (2 / P - 1) * S ^ ((P - 1) / P)) * ‖h‖ := by ring
    _ = 2 * ‖u‖ * ‖h‖ := by rw [hcomb, hu]

theorem abs_lpDual_le [Fact (1 ≤ p)] (hp2 : 2 ≤ p.toReal) (u h : PiLp p (fun _ : Fin n => ℝ)) :
    |lpDual u h| ≤ 2 * ‖u‖ * ‖h‖ := by
  rw [abs_le]
  refine ⟨?_, lpDual_le hp2 u h⟩
  have := lpDual_le hp2 u (-h)
  rw [map_neg, norm_neg] at this
  linarith

theorem norm_lpDual_le [Fact (1 ≤ p)] (hp2 : 2 ≤ p.toReal) (u : PiLp p (fun _ : Fin n => ℝ)) :
    ‖lpDual u‖ ≤ 2 * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
    rw [Real.norm_eq_abs]; exact abs_lpDual_le hp2 u h

/-- `lpDual u` is the derivative of `‖·‖²` at `u`. -/
theorem hasFDerivAt_norm_sq [Fact (1 ≤ p)] (hp2 : 2 ≤ p.toReal)
    (u : PiLp p (fun _ : Fin n => ℝ)) :
    HasFDerivAt (fun z : PiLp p (fun _ : Fin n => ℝ) => ‖z‖ ^ 2) (lpDual u) u := by
  have hr : 0 < p.toReal := by linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : PiLp p (fun _ : Fin n => ℝ),
      ‖‖u + h‖ ^ 2 - ‖u‖ ^ 2 - lpDual u h‖ ≤ (p.toReal - 1) * ‖‖h‖ ^ 2‖ := by
    intro h
    have hup := lp_sq_smooth hp2 u h
    have hlow : lpDual u h ≤ ‖u + h‖ ^ 2 - ‖u‖ ^ 2 := by
      have h1 := lpDual_le hp2 u (u + h)
      have h2 := lpDual_self hr u
      rw [map_add] at h1
      nlinarith [sq_nonneg (‖u‖ - ‖u + h‖)]
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖h‖]
  have hO : (fun h : PiLp p (fun _ : Fin n => ℝ) => ‖u + h‖ ^ 2 - ‖u‖ ^ 2 - lpDual u h) =O[𝓝 0]
      (fun h => ‖h‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound (p.toReal - 1) (Eventually.of_forall hbound)
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < 2))

end Lemmata.FrankWolfe.Lp

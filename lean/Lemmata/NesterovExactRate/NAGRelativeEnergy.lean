module

public import Lemmata.NesterovExactRate.NAGRelativeSmooth
public import Lemmata.NesterovExactRate.NAGRelativeEnergyAlgebra

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual arbitrary-history energy for every objective in Instance κ. All
three first-order premises of the saved algebraic helper are discharged here.
EnergyAlgebra is copied byte-for-byte from the earlier checked controller:
SHA256 d290c5ee6e2c59aad84080ded714235c5ac9c6a78a29ff147c00956d6c9d78f9.
No external energy theorem or initialization assumption is used. -/
noncomputable section
open scoped InnerProductSpace
namespace NAGRelative

/-- The objective-level arbitrary-history contraction required before the
classical cap on feasible factors; u and v need not be an actual NAG history. -/
theorem arbitrary_history_energy (κ : ℝ) (hκ : 1 < κ) (a : Instance κ)
    (u v : Space a.d) :
    let s := Real.sqrt κ
    let y := v + beta κ • (v-u)
    let w := y - (1/κ) • gradient a.objective y
    a.objective w - a.objective a.minimizer +
      ‖s • (w-a.minimizer) - (s-1) • (v-a.minimizer)‖^2/2 ≤
      (1-1/s) * (a.objective v - a.objective a.minimizer +
        ‖s • (v-a.minimizer) - (s-1) • (u-a.minimizer)‖^2/2) := by
  let s := Real.sqrt κ
  let y := v + beta κ • (v-u)
  let g := gradient a.objective y
  let w := y - (1/κ) • g
  let X := v - a.minimizer
  let Y := y - a.minimizer
  let V := s • X - (s-1) • (u-a.minimizer)
  have hs : 1 < s := by simpa [s] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hκ
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s + 1 ≠ 0 := by linarith
  have hsq : s ^ 2 = κ := Real.sq_sqrt (by linarith)
  have hinv : 1 / κ = (1 / s) ^ 2 := by rw [div_pow, one_pow, hsq]
  have hbeta : beta κ = (s-1)/(s+1) := rfl
  have hquery : (1+1/s) • Y = X + (1/s) • V := by
    dsimp [Y, X, V, y]
    rw [hbeta]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hX : a.objective y + inner ℝ g (X-Y) + ‖X-Y‖^2/2 ≤ a.objective v := by
    have he : X-Y = v-y := by dsimp [X,Y]; module
    rw [he]
    exact stronglyConvex_gradient_support a.objective a.stronglyConvex a.differentiable y v
  have hStar : a.objective y - inner ℝ g Y + ‖Y‖^2/2 ≤ a.objective a.minimizer := by
    have h := stronglyConvex_gradient_support a.objective a.stronglyConvex a.differentiable y a.minimizer
    rw [← neg_sub y a.minimizer, inner_neg_right, norm_neg] at h
    exact h
  have hDescent : a.objective w ≤ a.objective y - (1/s)^2 * ‖g‖^2/2 := by
    have h := smooth_gradient_upper_support a.objective a.differentiable κ (by linarith)
      (fun x z ↦ by
        simpa only [Real.coe_toNNReal _ (by linarith : 0 ≤ κ)] using a.lipschitz.norm_sub_le x z) y w
    have hd : w-y = -(1/κ) • g := by dsimp [w]; module
    rw [hd] at h
    have halg : inner ℝ g (-(1/κ) • g) + κ/2 * ‖-(1/κ) • g‖^2 = -(1/κ) * ‖g‖^2/2 := by
      simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
      ring
    change a.objective w ≤ a.objective y + inner ℝ g (-(1/κ) • g) + κ/2 * ‖-(1/κ) • g‖^2 at h
    rw [add_assoc, halg, hinv] at h
    simpa only [neg_mul, neg_div, sub_eq_add_neg] using h
  have hstep : (1-1/s) • V + (1/s) • Y - (1/s) • g =
      s • (w-a.minimizer) - (s-1) • (v-a.minimizer) := by
    dsimp only [V, X, Y, w, y]
    rw [hinv, hbeta]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h := DeltaProbe.arbitrary_history_energy_contraction (1/s) (by positivity)
    ((div_le_one (by linarith : 0 < s)).mpr hs.le) X V Y g
    (a.objective v) (a.objective y) (a.objective w) (a.objective a.minimizer)
    hquery hX hStar hDescent
  rw [hstep] at h
  exact h

end NAGRelative

end

end Lemmata.NesterovExactRate

module

public import Lemmata.NesterovExactRate.NAGRelativeSpectralBlocks

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The actual frozen spectral tail satisfies every integer-time algebraic NAG
and dual-coordinate identity. This is data-level dynamics; no interpolating
objective or standard-start trajectory is assumed or claimed. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedLower

/-- Real-linear packing transports the scalar query identity at every integer time. -/
theorem tail_query_identity (s q φ : ℝ) (hs : 1 < s) (hq : 0 < q)
    (A : Atoms) (t : ℤ) :
    (tailSample s q φ A t).y = tailX s q A t + momentum s •
      (tailX s q A t - tailX s q A (t-1)) := by
  have hc : (1/(s^2-1)) • complexSigma s q A t + complexR q A t -
      (iterateFactor s * (1+momentum s)) • complexR q A (t-1) +
      (iterateFactor s * momentum s) • complexR q A (t-2) = 0 := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      Complex.real_smul, complexSigma, complexR]
    linear_combination (Real.sqrt (A.weight j) : ℂ) *
      coefficient_query_identity s hs (z q (A.angle j)) (z_ne_zero hq (A.angle j)) t
  have hp := congrArg (packRealLinearMap A) hc
  simp only [map_add, map_sub, map_smul, map_zero] at hp
  change (1/(s^2-1)) • tailSigma s q A t + tailR q A t -
    (iterateFactor s * (1+momentum s)) • tailR q A (t-1) +
    (iterateFactor s * momentum s) • tailR q A (t-2) = 0 at hp
  have ht : t-1-1 = t-2 := by ring
  dsimp only [tailSample, tailX]
  rw [ht]
  linear_combination (norm := module) hp

theorem tail_gradient_step (s q φ : ℝ) (hs : 1 < s) (A : Atoms) (t : ℤ) :
    tailX s q A (t+1) = (tailSample s q φ A t).y -
      (1/s^2) • (tailSample s q φ A t).g := by
  simpa only [tailX, add_sub_cancel_right] using!
    (sampleFromDual_gradient_step s hs (tailR q A t) (tailSigma s q A t) (q^t*φ)).symm

theorem tailSample_coordinates (s q φ : ℝ) (A : Atoms) (t : ℤ) :
    dualPoint (tailSample s q φ A t) = tailSigma s q A t ∧
    dualSlope s (tailSample s q φ A t) = tailR q A t ∧
    dualValue s (tailSample s q φ A t) = q^t*φ :=
  sampleFromDual_coordinates s (tailR q A t) (tailSigma s q A t) (q^t*φ)

/-- Exact saved D05 recurrence/dual producer, for EVERY valid atomization. -/
theorem spectral_tail_nag_identities : FocusedLower.SpectralTailNAGIdentities := by
  intro s q φ hs hq _hq1 ν A hA
  refine ⟨beta_sq_eq_momentum s (by linarith), ?_⟩
  intro t
  refine ⟨tail_query_identity s q φ hs hq A t, tail_gradient_step s q φ hs A t,
    ?_, tailSample_coordinates s q φ A t⟩
  simp only [tailX, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    tailR_norm_sq q hq.le ν A hA]

end NAGRelative

end

end Lemmata.NesterovExactRate

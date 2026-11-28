module

public import Lemmata.BlockFW.Gap

@[expose] public section

/-!
# Componentwise step sizes need not converge (Examples 1.1 and 1.2)

For `f(x) = (x¹ + x²)²` on `[-1, 1]²` and the iterate `x_t = (σ, σ)` with `σ = (-1)^t`, both
blocks have the oracle answer `-σ`. Moving one block alone along `-2σ` gives
`f = (2σ(1 - s))²`, minimized at `s = 1`, and the blockwise short step with `β_i = 2` is also
`1`. So both blocks jump to `-σ` at once, and the iterates alternate between `(1, 1)` and
`(-1, -1)`.
-/

namespace Lemmata.BlockFW

open scoped InnerProductSpace

theorem exF_hasGradient (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt exF (exGrad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
    with hℓ
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => ℓ y) ℓ x := ℓ.hasFDerivAt
  have hsq := hlin.pow 2
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) => ℓ y ^ 2) = exF := by
    funext y
    simp [hℓ, exF]
  rw [hfun] at hsq
  convert hsq using 1
  ext h
  simp [hℓ, exGrad, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The alternating run of Examples 1.1 and 1.2. -/
noncomputable def exX (t : ℕ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (-1 : ℝ) ^ t)

theorem exX_apply (t : ℕ) (i : Fin 2) : exX t i = (-1 : ℝ) ^ t := rfl

theorem sigma_sq (t : ℕ) : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem sigma_succ (t : ℕ) : (-1 : ℝ) ^ (t + 1) = -(-1 : ℝ) ^ t := by
  rw [pow_succ]; ring

theorem sigma_mem (t : ℕ) : (-1 : ℝ) ^ t ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases neg_one_pow_eq_or ℝ t with h | h <;> rw [h] <;> constructor <;> norm_num

theorem exGrad_exX (t : ℕ) (i : Fin 2) : exGrad (exX t) i = 4 * (-1 : ℝ) ^ t := by
  simp [exGrad, exX_apply]
  ring

theorem exF_exX (t : ℕ) : exF (exX t) = 4 := by
  simp only [exF, exX_apply]
  have := sigma_sq t
  nlinarith

/-- Moving one block of `x_t` by `s d`. -/
theorem exF_step (t : ℕ) (i : Fin 2) (s d : ℝ) :
    exF (exX t + s • WithLp.toLp 2 (Pi.single i d)) = (2 * (-1 : ℝ) ^ t + s * d) ^ 2 := by
  fin_cases i <;> simp [exF, exX_apply] <;> ring

theorem componentwise_fails_aux : ComponentwiseFails := by
  refine ⟨exF_hasGradient, exX, fun t => exX (t + 1), fun _ _ => 1, ⟨fun i => ?_, ?_⟩, ?_, ?_,
    exF_exX, by simp [exF], fun i => ?_⟩
  · -- `x_0 ∈ C`
    rw [exX_apply]
    exact sigma_mem 0
  · intro t i
    refine ⟨fun _ => ⟨?_, ?_, ⟨by norm_num, le_rfl⟩, ?_⟩, fun h => absurd (Finset.mem_univ i) h⟩
    · rw [exX_apply]
      exact sigma_mem (t + 1)
    · intro w hw
      rw [exGrad_exX, exX_apply, sigma_succ]
      simp only [RCLike.inner_apply, conj_trivial]
      have hσ := sigma_sq t
      obtain ⟨hw1, hw2⟩ := hw
      rcases neg_one_pow_eq_or ℝ t with h | h <;> rw [h] <;> nlinarith
    · rw [one_smul, add_sub_cancel]
  · -- componentwise line search
    intro t i s hs
    show exF (exX t + (1 : ℝ) • WithLp.toLp 2 (Pi.single i (exX (t + 1) i - exX t i))) ≤
      exF (exX t + s • WithLp.toLp 2 (Pi.single i (exX (t + 1) i - exX t i)))
    rw [exF_step, exF_step, exX_apply, exX_apply, sigma_succ]
    have : (2 * (-1 : ℝ) ^ t + 1 * (-(-1) ^ t - (-1) ^ t)) = 0 := by ring
    rw [this]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · -- the blockwise short step with `β_i = 2` is `1`
    intro t i
    rw [exGrad_exX, exX_apply, exX_apply, sigma_succ]
    have hσ := sigma_sq t
    have e1 : 4 * (-1 : ℝ) ^ t * ((-1) ^ t - -(-1) ^ t) = 8 := by nlinarith
    have e2 : 2 * ((-1 : ℝ) ^ t - -(-1) ^ t) ^ 2 = 8 := by nlinarith
    rw [e1, e2]
    norm_num
  · -- `0 ∈ C`
    simp [exC]

namespace Proof

theorem componentwise_fails' : ComponentwiseFails := componentwise_fails_aux

end Proof

end Lemmata.BlockFW

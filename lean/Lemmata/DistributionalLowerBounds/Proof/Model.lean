module

public import Lemmata.DistributionalLowerBounds.Statement
public import Lemmata.FrankWolfe.Proof.UniformlyConvex
public import Lemmata.FrankWolfe.Proof.Quadratic

@[expose] public section

/-!
# The hard family in the vocabulary of the core

The feasible set `S̃_π = α⁻¹ S_π` is the image of an intersection of closed unit balls under a
positive scaling, so the rules of the core give compactness, convexity and
`(1/2 · α, 2)`-uniform convexity. In coordinates, `f̃(x) = (L/α²) Φ_M(αx)` with
`Φ_M(y) = ½ ∑ (yᵢ - M)²`, so the unique minimizer of `Φ_M` over `S_π` gives the unique minimizer of
`f̃` over `S̃_π`, and the linear minimization oracle of `S_π` gives one of `S̃_π`. The derivative of
`f̃` is `L ⟪x - c, ·⟫`, so `f̃` is `L`-smooth with gradient `L (x - c)`, and the identity
`‖a X + b Y‖² = a ‖X‖² + b ‖Y‖² - a b ‖X - Y‖²` for `a + b = 1` makes it `L`-strongly convex.
-/

namespace Lemmata.DistributionalLowerBounds

open MeasureTheory Lemmata.FrankWolfe
open scoped Gradient Pointwise InnerProductSpace

namespace Proof

variable {T : ℕ}

theorem dim_pos (T : ℕ) : 0 < dim T := by
  unfold dim linearProofDimension
  positivity

/-- Membership in `S̃_π` in coordinates. -/
theorem mem_hardSet_iff {alpha : ℝ} {π : Equiv.Perm (Fin (dim T))} (x : Space T) :
    x ∈ hardSet T alpha π ↔
      coordinateEnergy (permutedHardWeight (dim T) π) (alpha • WithLp.ofLp x) ≤
        hardC (dim T) ^ 2 :=
  (scaledFeasible_iff_mem alpha π x).symm

/-- Feasibility of a coordinate vector is membership of its point in `S̃_π`. -/
theorem toLp_mem_hardSet_iff {alpha : ℝ} {π : Equiv.Perm (Fin (dim T))} (x : Fin (dim T) → ℝ) :
    WithLp.toLp 2 x ∈ hardSet T alpha π ↔ ScaledFeasible alpha π x :=
  (scaledFeasible_iff_mem alpha π (WithLp.toLp 2 x)).symm

/-- `S̃_π = α⁻¹ S_π`. -/
theorem hardSet_eq_smul {alpha : ℝ} (ha : alpha ≠ 0) (π : Equiv.Perm (Fin (dim T))) :
    hardSet T alpha π =
      alpha⁻¹ • weightedHardSet (hardC (dim T)) (permutedHardWeight (dim T) π) := by
  unfold hardSet
  rw [scaledSet_eq_image ha, Set.image_smul]

theorem hard_sets : HardSets := by
  intro T alpha ha π
  set S := weightedHardSet (hardC (dim T)) (permutedHardWeight (dim T) π) with hS
  have hball := concreteHardSet_eq_sInter (dim T) π
  have hconv : Convex ℝ S := by
    rw [hS, hball]
    exact convex_sInter (by rintro _ ⟨s, rfl⟩; exact convex_closedBall _ _)
  have hclosed : IsClosed S := by
    rw [hS, hball]
    exact isClosed_sInter (by rintro _ ⟨s, rfl⟩; exact Metric.isClosed_closedBall)
  have hbdd : Bornology.IsBounded S := concreteHardSet_isBounded (dim T) π
  have heq := hardSet_eq_smul (T := T) ha.ne' π
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).smul _
  · rw [heq]
    exact hconv.smul _
  · rw [heq]
    have h := (concreteHardSet_uniformlyConvex (dim T) π).smul_two (inv_pos.2 ha)
    convert h using 1
    field_simp
  · unfold hardSet hardDiam
    rw [diam_scaledSet ha hbdd, concreteHardSet_diameter π (dim_pos T)]

/-! ### The objective -/

/-- The objective in coordinates: `f̃(x) = (L/α²) Φ_M(α x)` with `Φ_M(y) = ½ ∑ (yᵢ - M)²`. -/
theorem hardObjective_eq_coord {L alpha : ℝ} (ha : alpha ≠ 0) (x : Space T) :
    hardObjective T L alpha x = L / alpha ^ 2 *
      coordinateObjective (objectiveCenter (hardRho T) (hardTopWeight (dim T)))
        (alpha • WithLp.ofLp x) := by
  set M := objectiveCenter (hardRho T) (hardTopWeight (dim T)) with hM
  have h := coordinateObjective_eq_norm (dim T) M (alpha • x)
  have e1 : (fun i => (alpha • x) i) = alpha • WithLp.ofLp x := by
    funext i
    simp
  rw [e1] at h
  rw [h]
  have e2 : alpha • x - WithLp.toLp 2 (fun _ : Fin (dim T) => M) =
      alpha • (x - hardCenter T alpha) := by
    rw [smul_sub]
    congr 1
    ext i
    simp [hardCenter, ← hM, mul_div_cancel₀ _ ha]
  rw [e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold hardObjective
  field_simp

theorem hasFDerivAt_hardObjective (L alpha : ℝ) (x : Space T) :
    HasFDerivAt (hardObjective T L alpha) (L • innerSL ℝ (x - hardCenter T alpha)) x := by
  have h := (hasFDerivAt_norm_sub_sq (hardCenter T alpha) x).const_mul (L / 2)
  have e : (L / 2) • (2 : ℝ) • innerSL ℝ (x - hardCenter T alpha) =
      L • innerSL ℝ (x - hardCenter T alpha) := by
    rw [smul_smul]
    congr 1
    ring
  rw [e] at h
  exact h

theorem fderiv_hardObjective (L alpha : ℝ) (x : Space T) :
    fderiv ℝ (hardObjective T L alpha) x = L • innerSL ℝ (x - hardCenter T alpha) :=
  (hasFDerivAt_hardObjective L alpha x).fderiv

/-- The gradient `∇f̃(x) = L (x - (M/α) 𝟏)`. -/
theorem gradient_hardObjective (L alpha : ℝ) (x : Space T) :
    ∇ (hardObjective T L alpha) x = L • (x - hardCenter T alpha) := by
  have h : HasGradientAt (hardObjective T L alpha) (L • (x - hardCenter T alpha)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_hardObjective L alpha x using 1
    ext v
    simp
  exact h.gradient

theorem hardObjective_smooth {L alpha : ℝ} (hL : 0 < L) :
    IsSmooth (hardObjective T L alpha) L.toNNReal := by
  refine ⟨fun x => (hasFDerivAt_hardObjective L alpha x).differentiableAt,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [fderiv_hardObjective, fderiv_hardObjective, dist_eq_norm, ← smul_sub, ← map_sub,
    show x - hardCenter T alpha - (y - hardCenter T alpha) = x - y by abel, norm_smul,
    innerSL_apply_norm, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hL, Real.coe_toNNReal _ hL.le]

theorem hardObjective_strongConvex (L alpha : ℝ) :
    StrongConvexOn Set.univ L (hardObjective T L alpha) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set c := hardCenter T alpha
  have e : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    rw [smul_sub, smul_sub]
    have : c = (a + b) • c := by rw [hab, one_smul]
    conv_lhs => rw [this]
    rw [add_smul]
    abel
  have exy : x - y = (x - c) - (y - c) := by abel
  set X := x - c
  set Y := y - c
  show L / 2 * ‖a • x + b • y - c‖ ^ 2 ≤
    a • (L / 2 * ‖X‖ ^ 2) + b • (L / 2 * ‖Y‖ ^ 2) - a * b * (L / 2 * ‖x - y‖ ^ 2)
  have h1 : ‖a • X + b • Y‖ ^ 2 = a ^ 2 * ‖X‖ ^ 2 + 2 * (a * b) * ⟪X, Y⟫_ℝ + b ^ 2 * ‖Y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [e, exy, h1, norm_sub_sq_real X Y, smul_eq_mul, smul_eq_mul, show b = 1 - a by linarith]
  apply le_of_eq
  ring

/-- `x⋆_π` is feasible, and it is the unique minimizer of `f̃` over `S̃_π`. -/
theorem hardMinimizer_spec {L alpha : ℝ} (hL : 0 < L) (ha : 0 < alpha)
    (π : Equiv.Perm (Fin (dim T))) :
    hardMinimizer T alpha π ∈ hardSet T alpha π ∧ ∀ y ∈ hardSet T alpha π,
      hardObjective T L alpha (hardMinimizer T alpha π) ≤ hardObjective T L alpha y ∧
      (hardObjective T L alpha y = hardObjective T L alpha (hardMinimizer T alpha π) →
        y = hardMinimizer T alpha π) := by
  have h := concrete_optimizerPoint_unique_minimizer π (hardRho_spec T).1 (hardRho_spec T).2
  dsimp only at h
  have hstar : alpha • WithLp.ofLp (hardMinimizer T alpha π) =
      optimizerPoint (hardRho T) (hardTopWeight (dim T)) (permutedHardWeight (dim T) π) := by
    simp [hardMinimizer, smul_smul, mul_inv_cancel₀ ha.ne']
  have hk : 0 < L / alpha ^ 2 := by positivity
  refine ⟨?_, fun y hy => ?_⟩
  · rw [mem_hardSet_iff, hstar]
    exact h.1.le
  · rw [mem_hardSet_iff] at hy
    obtain ⟨hle, heq⟩ := h.2 _ hy
    rw [hardObjective_eq_coord ha.ne', hardObjective_eq_coord ha.ne', hstar]
    refine ⟨mul_le_mul_of_nonneg_left hle hk.le, fun hval => ?_⟩
    have hval' := mul_left_cancel₀ hk.ne' hval
    have hy' := heq hval'
    rw [← hstar] at hy'
    have := congrArg (fun v => alpha⁻¹ • v) hy'
    simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at this
    exact (WithLp.ofLp_injective 2) this

/-- The minimum value does not depend on the instance. -/
theorem hardMinimizer_value {L alpha : ℝ} (ha : alpha ≠ 0) (π π' : Equiv.Perm (Fin (dim T))) :
    hardObjective T L alpha (hardMinimizer T alpha π) =
      hardObjective T L alpha (hardMinimizer T alpha π') := by
  rw [hardObjective_eq_coord ha, hardObjective_eq_coord ha]
  congr 1
  simp only [hardMinimizer, WithLp.ofLp_toLp, smul_smul, mul_inv_cancel₀ ha, one_smul]
  unfold coordinateObjective optimizerPoint permutedHardWeight
  exact (Equiv.sum_comp π (fun k => (1 / 2 : ℝ) * (optimizerCoordinate (hardRho T)
      (hardTopWeight (dim T)) (hardWeight (dim T) k) -
        objectiveCenter (hardRho T) (hardTopWeight (dim T))) ^ 2)).trans
    (Equiv.sum_comp π' (fun k => (1 / 2 : ℝ) * (optimizerCoordinate (hardRho T)
      (hardTopWeight (dim T)) (hardWeight (dim T) k) -
        objectiveCenter (hardRho T) (hardTopWeight (dim T))) ^ 2)).symm

theorem hard_optimum : HardOptimum := by
  intro T L alpha hL ha
  refine ⟨hardObjective_smooth hL, hardObjective_strongConvex L alpha, fun π π' => ⟨?_,
    hardMinimizer_value ha.ne' π π'⟩⟩
  have hs := hardMinimizer_spec (T := T) hL ha π
  ext y
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hmin⟩
    exact (hs.2 y hy).2 (le_antisymm (hmin _ hs.1) (hs.2 y hy).1)
  · rintro rfl
    exact ⟨hs.1, fun y hy => (hs.2 y hy).1⟩

/-! ### The oracle -/

theorem inner_eq_sum (g w : Space T) : ⟪g, w⟫_ℝ = ∑ i, g i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem hard_oracle : HardOracle := by
  intro T L alpha ha π
  have hc := concreteLMO_correct (dim T) π
  refine ⟨fun g => ⟨?_, fun y hy => ?_⟩, ?_, fun q => ?_⟩
  · rw [mem_hardSet_iff]
    simp only [hardLMO, WithLp.ofLp_toLp, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    exact (hc (WithLp.ofLp g)).1
  · rw [mem_hardSet_iff] at hy
    have h := (hc (WithLp.ofLp g)).2 _ hy
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [inner_eq_sum, inner_eq_sum]
    have e1 : ∑ i, g i * hardLMO T alpha π g i =
        alpha⁻¹ * ∑ i, g i * concreteLMO (dim T) π (WithLp.ofLp g) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hardLMO, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
      ring
    have e2 : ∑ i, g i * y i = alpha⁻¹ * ∑ i, g i * (alpha * y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha.le)
  · simp [hardLMO, concreteLMO_zero]
  · simp only [hardOracle, scaledConcreteOracle, scaleAnswer, concreteOracle, scaleQuery]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [hardObjective_eq_coord ha.ne']
    · rw [gradient_hardObjective]
      funext i
      simp [hardCenter]
      field_simp
    · simp [hardLMO]

end Proof

end Lemmata.DistributionalLowerBounds

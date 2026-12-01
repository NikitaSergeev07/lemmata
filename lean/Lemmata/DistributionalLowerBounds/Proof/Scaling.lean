module

public import Lemmata.DistributionalLowerBounds.Proof.MainLowerBound
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic

@[expose] public section

/-!
# Positive rescaling

The set `{x | α x ∈ S}` of the rescaling (Lemma 2.6 of the paper) and its diameter.
The other parts of Lemma 2.6, uniform convexity, the objective and the oracle, are
stated with the notions of the core in `Model.lean`.
-/

open Set InnerProductSpace
local notation "inner" => inner ℝ

namespace Lemmata.DistributionalLowerBounds.Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Set divided by a positive spatial scale. -/
def scaledSet (S : Set E) (alpha : ℝ) : Set E := {x | alpha • x ∈ S}

lemma scaledSet_eq_image {S : Set E} {alpha : ℝ} (ha : alpha ≠ 0) :
    scaledSet S alpha = (fun x : E => alpha⁻¹ • x) '' S := by
  ext x
  constructor
  · intro hx
    refine ⟨alpha • x, hx, ?_⟩
    change alpha⁻¹ • (alpha • x) = x
    rw [← mul_smul, inv_mul_cancel₀ ha, one_smul]
  · rintro ⟨y, hy, rfl⟩
    change alpha • (alpha⁻¹ • y) ∈ S
    rw [← mul_smul, mul_inv_cancel₀ ha, one_smul]
    exact hy

/-- Exact diameter scaling under a positive scalar. -/
theorem diam_scaledSet {S : Set E} {alpha : ℝ}
    (ha : 0 < alpha) (hS : Bornology.IsBounded S) :
    Metric.diam (scaledSet S alpha) = Metric.diam S / alpha := by
  let Kinv : NNReal := NNReal.mk alpha⁻¹ (inv_nonneg.mpr ha.le)
  let K : NNReal := NNReal.mk alpha ha.le
  have hinvLip : LipschitzWith Kinv (fun x : E => alpha⁻¹ • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    rfl
  have hLip : LipschitzWith K (fun x : E => alpha • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    rfl
  have hscaledEq := scaledSet_eq_image (S := S) ha.ne'
  have hupper0 := hinvLip.diam_image_le S hS
  have hupper : Metric.diam (scaledSet S alpha) ≤
      alpha⁻¹ * Metric.diam S := by
    rw [hscaledEq]
    simpa [Kinv] using hupper0
  have hscaledBdd : Bornology.IsBounded (scaledSet S alpha) := by
    rw [hscaledEq]
    exact hinvLip.isBounded_image hS
  have himage : (fun x : E => alpha • x) '' scaledSet S alpha = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨alpha⁻¹ • y, ?_, ?_⟩
      · change alpha • (alpha⁻¹ • y) ∈ S
        rw [← mul_smul, mul_inv_cancel₀ ha.ne', one_smul]
        exact hy
      · change alpha • (alpha⁻¹ • y) = y
        rw [← mul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hlower0 := hLip.diam_image_le (scaledSet S alpha) hscaledBdd
  rw [himage] at hlower0
  have hlower : Metric.diam S / alpha ≤ Metric.diam (scaledSet S alpha) := by
    apply (div_le_iff₀ ha).2
    simpa [K, mul_comm] using hlower0
  have hupper' : Metric.diam (scaledSet S alpha) ≤ Metric.diam S / alpha := by
    simpa [div_eq_inv_mul] using hupper
  exact le_antisymm hupper' hlower

end Lemmata.DistributionalLowerBounds.Proof

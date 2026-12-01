module

public import Lemmata.ApproxLimitsLP.Defs
public import Mathlib.GroupTheory.GroupAction.Pointwise

@[expose] public section

/-!
# Dilates and the slack matrix of a pair

The dilate by `ρ > 0` of a polyhedron `{x | w i x ≤ b i}` is `{x | w i x ≤ ρ * b i}`. So the
slack matrix of a set of points in the dilate is the slack matrix in the polyhedron with
`(ρ - 1) * b i` added to row `i`, and the factorization theorem for pairs of the core expresses
the least size of an approximate extended formulation through its LP rank.
-/

namespace Lemmata.ApproxLimitsLP

open Lemmata.ExtendedFormulations
open scoped Pointwise

section General

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The extension complexity of a pair decreases when the outer set grows. -/
theorem xcPair_mono_right {P Q Q' : Set E} (h : Q ⊆ Q') : xcPair P Q' ≤ xcPair P Q :=
  le_iInf₂ fun K hK => iInf₂_le K ⟨hK.1, hK.2.trans h⟩

/-- The extension complexity of a pair decreases when the inner set shrinks. -/
theorem xcPair_mono_left {P P' Q : Set E} (h : P' ⊆ P) : xcPair P' Q ≤ xcPair P Q :=
  le_iInf₂ fun K hK => iInf₂_le K ⟨h.trans hK.1, hK.2⟩

/-- A set between `P` and `Q` has extension complexity at least that of the pair. -/
theorem xcPair_le_xc {P Q K : Set E} (h1 : P ⊆ K) (h2 : K ⊆ Q) : xcPair P Q ≤ xc K :=
  iInf₂_le K ⟨h1, h2⟩

/-- The extension complexity of a pair does not increase under an affine map. -/
theorem xcPair_image_le (g : E →ᵃ[ℝ] E') (P Q : Set E) :
    xcPair (g '' P) (g '' Q) ≤ xcPair P Q :=
  le_iInf₂ fun K hK =>
    (iInf₂_le (g '' K) ⟨Set.image_mono hK.1, Set.image_mono hK.2⟩).trans (xc_image g K)

/-- **Dilates of a polyhedron.** For `ρ > 0`, the dilate by `ρ` of the set of solutions of the
inequalities `w i x ≤ b i` is the set of solutions of the inequalities `w i x ≤ ρ * b i`. -/
theorem smul_halfspaces {I : Type*} (w : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • {x : E | ∀ i, w i x ≤ b i} = {x | ∀ i, w i x ≤ ρ * b i} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne']
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul]
  exact forall_congr' fun i => by rw [inv_mul_le_iff₀ hρ]

/-- The slack of the inequality `w x ≤ ρ * b`. -/
def dilateSlack (w : E →ₗ[ℝ] ℝ) (b ρ : ℝ) : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E (ρ * b) - w.toAffineMap

theorem dilateSlack_apply (w : E →ₗ[ℝ] ℝ) (b ρ : ℝ) (x : E) :
    dilateSlack w b ρ x = ρ * b - w x := by
  simp [dilateSlack]

end General

namespace Proof

variable {E I J : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Approximate extended formulations and the slack matrix.** For points `v j`, inequalities
`w i x ≤ b i` and `ρ > 0`, the extension complexity of the pair of the convex hull of the points
and the dilate by `ρ` of the polyhedron of the inequalities is the LP rank of the matrix with the
entries `b i - w i (v j) + (ρ - 1) * b i`. -/
theorem dilate_slack [FiniteDimensional ℝ E] (w : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (v : J → E)
    (ρ : ℝ) (hρ : 0 < ρ) :
    xcPair (convexHull ℝ (Set.range v)) (ρ • {x : E | ∀ i, w i x ≤ b i}) =
      lpRank (fun i j => b i - w i (v j) + (ρ - 1) * b i : Matrix I J ℝ) := by
  have e1 : {x : E | ∀ i, w i x ≤ ρ * b i} = {x | ∀ i, 0 ≤ dilateSlack (w i) (b i) ρ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, dilateSlack_apply, sub_nonneg]
  have e2 : slackMatrix (fun i => dilateSlack (w i) (b i) ρ) v =
      (fun i j => b i - w i (v j) + (ρ - 1) * b i : Matrix I J ℝ) := by
    ext i j
    change dilateSlack (w i) (b i) ρ (v j) = _
    rw [dilateSlack_apply]
    ring
  rw [smul_halfspaces w b hρ, e1, sandwich_theorem, e2]

end Proof

end Lemmata.ApproxLimitsLP

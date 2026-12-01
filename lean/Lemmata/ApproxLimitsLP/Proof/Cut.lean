module

public import Lemmata.ApproxLimitsLP.Proof.Dilate

@[expose] public section

/-!
# The cut polytope has no approximate extended formulation for arbitrary weights

Every polyhedron between the correlation polytope of `n + 1` elements and one of its dilates
satisfies the homogeneous inequalities `⟨T_a, z⟩ ≥ 0` for the rank-one matrices
`T_a = (-1, a) (-1, a)ᵀ`. The slacks of the vertices `(1, b) (1, b)ᵀ` in these inequalities are
the entries `(1 - |a ∩ b|)²` of the matrix of the entry on exponential lower bounds, so the
extension complexity is exponential whatever the dilation factor is. The cut polytope is a linear
image of the correlation polytope, and linear maps commute with dilation.
-/

namespace Lemmata.ApproxLimitsLP

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds
open scoped Pointwise

section Correlation

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The vector `(1, -a)`: one at the additional coordinate, `-1` on `a` and zero elsewhere. -/
def tVec (a : Finset β) (k : Option β) : ℝ :=
  k.elim 1 fun i => if i ∈ a then -1 else 0

/-- The linear function `z ↦ ⟨T_a, z⟩` for `T_a = (1, -a) (1, -a)ᵀ`. -/
def psdForm (a : Finset β) : Matrix (Option β) (Option β) ℝ →ₗ[ℝ] ℝ :=
  ∑ k, ∑ l, (tVec a k * tVec a l) • Matrix.entryLinearMap ℝ ℝ k l

theorem psdForm_apply (a : Finset β) (z : Matrix (Option β) (Option β) ℝ) :
    psdForm a z = ∑ k, ∑ l, tVec a k * tVec a l * z k l := by
  simp [psdForm, LinearMap.sum_apply]

/-- At a vertex of the correlation polytope the function is a square. -/
theorem psdForm_corPoint (a : Finset β) (c : Finset (Option β)) :
    psdForm a (corPoint c) = (∑ k, tVec a k * (if k ∈ c then 1 else 0)) ^ 2 := by
  rw [psdForm_apply, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hk : k ∈ c <;> by_cases hl : l ∈ c <;> simp [corPoint, hk, hl]

/-- The function is nonnegative on every dilate of the correlation polytope. -/
theorem psdForm_nonneg (a : Finset β) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : Matrix (Option β) (Option β) ℝ} (hz : z ∈ ρ • corPolytope (Option β)) :
    0 ≤ psdForm a z := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [map_smul, smul_eq_mul]
  refine mul_nonneg hρ ?_
  have hconv : Convex ℝ ((psdForm a).toAffineMap ⁻¹' Set.Ici 0) :=
    (convex_Ici 0).affine_preimage _
  refine convexHull_min ?_ hconv hy
  rintro _ ⟨c, rfl⟩
  change 0 ≤ psdForm a (corPoint c)
  rw [psdForm_corPoint]
  exact sq_nonneg _

/-- The set `{0} ∪ b` for a subset `b`, where `0` is the additional element. -/
def optSet (b : Finset β) : Finset (Option β) :=
  insert none (b.map Function.Embedding.some)

/-- The slack of the vertex of `{0} ∪ b` is the entry `(1 - |a ∩ b|)²`. -/
theorem psdForm_optSet (a b : Finset β) :
    psdForm a (corPoint (optSet b)) = udisjMatrix β a b := by
  rw [psdForm_corPoint, udisjMatrix_eq_sq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | none => simp [tVec, optSet]
  | some i => by_cases hi : i ∈ b <;> simp [tVec, optSet, hi]

namespace Proof

/-- **Dilates of the correlation polytope.** For every `ρ ≥ 0`, every polyhedron between the
correlation polytope of `n + 1` elements and its dilate by `ρ` has extension complexity at least
`(3/2) ^ n - 1`. -/
theorem xcPair_cor_self (ρ : ℝ) (hρ : 0 ≤ ρ) (r : ℕ)
    (h : xcPair (corPolytope (Option β)) (ρ • corPolytope (Option β)) ≤ r) :
    (3 / 2 : ℝ) ^ Fintype.card β ≤ r + 1 := by
  have hle : lpRank (udisjMatrix β) ≤
      xcPair (corPolytope (Option β)) (ρ • corPolytope (Option β)) := by
    refine le_iInf₂ fun K hK => ?_
    have h1 := slack_lower_bound_lp K (fun a : Finset β => (psdForm a).toAffineMap)
      (fun b : Finset β => corPoint (optSet b))
      (fun b => hK.1 (subset_convexHull ℝ _ ⟨_, rfl⟩))
      (fun a x hx => psdForm_nonneg a hρ (hK.2 hx))
    have e : slackMatrix (fun a : Finset β => (psdForm a).toAffineMap)
        (fun b : Finset β => corPoint (optSet b)) = udisjMatrix β := by
      ext a b
      exact psdForm_optSet a b
    rwa [e] at h1
  have h2 : nonnegRank (udisjMatrix β) ≤ ((r + 1 : ℕ) : ℕ∞) :=
    ((lpRank_bounds _).2).trans (by
      push_cast
      exact add_le_add_left (hle.trans h) 1)
  have h3 := Lemmata.XCLowerBounds.Proof.nonnegRank_udisj (r + 1) h2
  exact_mod_cast h3

end Proof

end Correlation

section Cut

/-- The pair of the correlation polytope and its dilate is a linear image of the pair of the cut
polytope and its dilate. -/
theorem xcPair_cor_le_cut {α : Type*} [Fintype α] [DecidableEq α] (ρ : ℝ) :
    xcPair (corPolytope α) (ρ • corPolytope α) ≤
      xcPair (cutPolytope (Option α)) (ρ • cutPolytope (Option α)) := by
  have h := xcPair_image_le (covariance α).toAffineMap (cutPolytope (Option α))
    (ρ • cutPolytope (Option α))
  have e1 : (covariance α).toAffineMap '' cutPolytope (Option α) = corPolytope α :=
    covariance_image_cutPolytope
  have e2 : (covariance α).toAffineMap '' (ρ • cutPolytope (Option α)) = ρ • corPolytope α := by
    rw [← covariance_image_cutPolytope]
    exact image_smul_set (covariance α) ρ _
  rwa [e1, e2] at h

/-- The pair of the cut polytope of a subgraph and its dilate is a linear image of the pair for
the larger graph. -/
theorem xcPair_cut_mono {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W) (ρ : ℝ) :
    xcPair (cutPolytope V) (ρ • cutPolytope V) ≤ xcPair (cutPolytope W) (ρ • cutPolytope W) := by
  have h := xcPair_image_le (LinearMap.funLeft ℝ ℝ (edgeMap f)).toAffineMap (cutPolytope W)
    (ρ • cutPolytope W)
  have e1 : (LinearMap.funLeft ℝ ℝ (edgeMap f)).toAffineMap '' cutPolytope W = cutPolytope V :=
    funLeft_image_cutPolytope f
  have e2 : (LinearMap.funLeft ℝ ℝ (edgeMap f)).toAffineMap '' (ρ • cutPolytope W) =
      ρ • cutPolytope V := by
    rw [← funLeft_image_cutPolytope f]
    exact image_smul_set (LinearMap.funLeft ℝ ℝ (edgeMap f)) ρ _
  rwa [e1, e2] at h

namespace Proof

/-- **Dilates of the cut polytope.** For every `ρ ≥ 0` and `n ≥ 2` vertices, every polyhedron
between the cut polytope and its dilate by `ρ` has extension complexity at least
`(3/2) ^ (n - 2) - 1`. -/
theorem xcPair_cut {V : Type*} [Fintype V] [DecidableEq V] (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hV : 2 ≤ Fintype.card V) (r : ℕ) (h : xcPair (cutPolytope V) (ρ • cutPolytope V) ≤ r) :
    (3 / 2 : ℝ) ^ (Fintype.card V - 2) ≤ r + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 + 1 := ⟨Fintype.card V - 2, by omega⟩
  have e : Option (Option (Fin m)) ≃ V :=
    ((Equiv.optionCongr (finSuccEquiv m).symm).trans (finSuccEquiv (m + 1)).symm).trans
      (Fintype.equivFinOfCardEq hm).symm
  have h1 : xcPair (corPolytope (Option (Fin m))) (ρ • corPolytope (Option (Fin m))) ≤ r :=
    ((xcPair_cor_le_cut ρ).trans (xcPair_cut_mono e.toEmbedding ρ)).trans h
  have h2 := xcPair_cor_self ρ hρ r h1
  rw [Fintype.card_fin] at h2
  have e2 : Fintype.card V - 2 = m := by omega
  rw [e2]
  exact h2

end Proof

end Cut

end Lemmata.ApproxLimitsLP

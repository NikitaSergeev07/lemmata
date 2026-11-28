module

public import Lemmata.BlockFW.Huber
public import Lemmata.FrankWolfe.Proof.Run

@[expose] public section

/-!
# Partial Frank–Wolfe gaps (Lemma 1.1)

For bounded blocks the suprema defining the block gaps are finite, and every point `w ∈ C_i` gives
`⟪g_i, x_i - w⟫ ≤ G_i(x)`. With the gradient `g` of a convex `f` at `z`, first-order convexity
bounds `f(z) - f(y)` by `⟪g, z - y⟫`, which only sees the blocks where `y` and `z` differ.
-/

namespace Lemmata.BlockFW

open scoped InnerProductSpace

universe u v

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]

omit [Fintype ι] in
theorem blockGap_bdd {C : ∀ i, Set (E i)} {i : ι} (hC : Bornology.IsBounded (C i))
    (g x : PiLp 2 E) : BddAbove (Set.range fun w : C i => ⟪g i, x i - (w : E i)⟫_ℝ) := by
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  refine ⟨‖g i‖ * (‖x i‖ + R), ?_⟩
  rintro _ ⟨w, rfl⟩
  calc ⟪g i, x i - (w : E i)⟫_ℝ ≤ ‖g i‖ * ‖x i - (w : E i)‖ := real_inner_le_norm _ _
    _ ≤ ‖g i‖ * (‖x i‖ + R) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by linarith [hR w w.2])

omit [Fintype ι] in
theorem le_blockGap {C : ∀ i, Set (E i)} {i : ι} (hC : Bornology.IsBounded (C i))
    (g x : PiLp 2 E) {w : E i} (hw : w ∈ C i) : ⟪g i, x i - w⟫_ℝ ≤ blockGap C g x i :=
  le_ciSup (f := fun w : C i => ⟪g i, x i - (w : E i)⟫_ℝ) (blockGap_bdd hC g x) ⟨w, hw⟩

omit [Fintype ι] in
theorem blockGap_nonneg {C : ∀ i, Set (E i)} {i : ι} (hC : Bornology.IsBounded (C i))
    (g x : PiLp 2 E) (hx : x i ∈ C i) : 0 ≤ blockGap C g x i := by
  have := le_blockGap hC g x hx
  rwa [sub_self, inner_zero_right] at this

omit [Fintype ι] in
theorem partialGap_nonneg {C : ∀ i, Set (E i)} (hC : ∀ i, Bornology.IsBounded (C i))
    (g x : PiLp 2 E) (hx : x ∈ prodSet C) (J : Finset ι) : 0 ≤ partialGap C g x J :=
  Finset.sum_nonneg fun i _ => blockGap_nonneg (hC i) g x (hx i)

/-- The derivative of a function with gradient `g`, applied to `h`, is `⟪g, h⟫`. -/
theorem fderiv_eq_inner [∀ i, CompleteSpace (E i)] {f : PiLp 2 E → ℝ} {g z : PiLp 2 E}
    (hg : HasGradientAt f g z) (h : PiLp 2 E) : fderiv ℝ f z h = ⟪g, h⟫_ℝ := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp hg).fderiv, InnerProductSpace.toDual_apply_apply]

/-- Lemma 1.1. -/
theorem partial_gap_bound_aux [∀ i, CompleteSpace (E i)] {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ}
    {g z : PiLp 2 E} (hC : ∀ i, Bornology.IsBounded (C i)) (hconv : ConvexOn ℝ (prodSet C) f)
    (hz : z ∈ prodSet C) (hg : HasGradientAt f g z) (J : Finset ι) :
    0 ≤ partialGap C g z J ∧
      ∀ y ∈ prodSet C, (∀ i ∉ J, y i = z i) → f z - f y ≤ partialGap C g z J := by
  refine ⟨partialGap_nonneg hC g z hz J, fun y hy hyz => ?_⟩
  have hfo := Lemmata.FrankWolfe.convexOn_add_fderiv_le hconv hz hg.differentiableAt hy
  rw [fderiv_eq_inner hg] at hfo
  have h1 : f z - f y ≤ ⟪g, z - y⟫_ℝ := by
    have : ⟪g, z - y⟫_ℝ = -⟪g, y - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  have h2 : ⟪g, z - y⟫_ℝ = ∑ i ∈ J, ⟪g i, z i - y i⟫_ℝ := by
    rw [PiLp.inner_apply]
    symm
    apply Finset.sum_subset (Finset.subset_univ J)
    intro i _ hi
    rw [hyz i hi, sub_self, inner_zero_right]
  rw [h2] at h1
  exact h1.trans (Finset.sum_le_sum fun i _ => le_blockGap (hC i) g z (hy i))

namespace Proof

theorem partial_gap_bound' : PartialGapBound.{u, v} := by
  intro ι _ E _ _ _ C f g z hC hconv hz hg J
  exact partial_gap_bound_aux hC hconv hz hg J

end Proof

end Lemmata.BlockFW

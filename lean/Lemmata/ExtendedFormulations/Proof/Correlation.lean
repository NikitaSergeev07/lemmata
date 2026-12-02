module

public import Lemmata.ExtendedFormulations.Proof.Disjointness
public import Lemmata.ExtendedFormulations.Proof.Sandwich
public import Lemmata.ExtendedFormulations.Proof.Calculus
public import Lemmata.ExtendedFormulations.Proof.PSDSquare
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# The correlation polytope

The inequalities `⟨2 diag(a) - a aᵀ, x⟩ ≤ 1` are valid for the correlation polytope, and their
slack matrix with respect to the vertices `b bᵀ` is the matrix `M`. So the extension complexity
of the correlation polytope is at least the nonnegative rank of `M`.
-/

namespace Lemmata.ExtendedFormulations

open scoped Pointwise

variable {α : Type*} [DecidableEq α]

/-- The slack of the inequality `⟨2 diag(a) - a aᵀ, x⟩ ≤ 1`, as an affine function of the
matrix `x`: `1 - (2 ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j)`. -/
def corSlack (a : Finset α) : Matrix α α ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Matrix α α ℝ) 1 -
    ((2 : ℝ) • ∑ i ∈ a, Matrix.entryLinearMap ℝ ℝ i i -
      ∑ i ∈ a, ∑ j ∈ a, Matrix.entryLinearMap ℝ ℝ i j).toAffineMap

omit [DecidableEq α] in
/-- The slack function, evaluated. -/
theorem corSlack_apply (a : Finset α) (x : Matrix α α ℝ) :
    corSlack a x = 1 - (2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j) := by
  simp [corSlack, LinearMap.sum_apply]

/-- The relaxation of the correlation polytope is the set where all slacks are nonnegative. -/
theorem corRelaxation_eq : corRelaxation α = {x | ∀ a, 0 ≤ corSlack a x} := by
  ext x
  simp only [corRelaxation, Set.mem_ofPred_eq, corSlack_apply, sub_nonneg]

/-- The number of elements of `a ∩ b`, as a sum over `a`. -/
theorem sum_ite_mem_eq_card_inter (a b : Finset α) :
    ∑ i ∈ a, (if i ∈ b then (1 : ℝ) else 0) = ((a ∩ b).card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter]

/-- **The slack of a vertex.** The slack of the vertex `b bᵀ` in the inequality of the set `a`
is the entry `(1 - |a ∩ b|)²` of the matrix `M`. -/
theorem corSlack_corPoint (a b : Finset α) : corSlack a (corPoint b) = udisjMatrix α a b := by
  rw [corSlack_apply]
  have h1 : ∑ i ∈ a, corPoint b i i = ((a ∩ b).card : ℝ) := by
    rw [← sum_ite_mem_eq_card_inter]
    exact Finset.sum_congr rfl fun i _ => by simp [corPoint]
  have h2 : ∑ i ∈ a, ∑ j ∈ a, corPoint b i j = ((a ∩ b).card : ℝ) * ((a ∩ b).card : ℝ) := by
    rw [← sum_ite_mem_eq_card_inter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ b <;> by_cases hj : j ∈ b <;> simp [corPoint, hi, hj]
  rw [h1, h2]
  unfold udisjMatrix
  ring

/-- The slack matrix of the inequalities of the sets `a` and the vertices `b bᵀ` is `M`. -/
theorem slackMatrix_cor : slackMatrix (corSlack (α := α)) corPoint = udisjMatrix α := by
  ext a b
  exact corSlack_corPoint a b

/-- The correlation polytope lies in its relaxation. -/
theorem corPolytope_subset_corRelaxation : corPolytope α ⊆ corRelaxation α := by
  have hconv : Convex ℝ (corRelaxation α) := by
    rw [corRelaxation_eq]
    have e : {x : Matrix α α ℝ | ∀ a, 0 ≤ corSlack a x} =
        ⋂ a, (corSlack (α := α) a) ⁻¹' Set.Ici 0 := by
      ext x
      simp
    rw [e]
    exact convex_iInter fun a => (convex_Ici 0).affine_preimage _
  refine convexHull_min ?_ hconv
  rintro _ ⟨b, rfl⟩
  rw [corRelaxation_eq]
  intro a
  rw [corSlack_corPoint]
  exact udisjMatrix_nonneg a b

/-- Two different vertices of the correlation polytope of a nonempty set. -/
theorem exists_corPoint_ne [Nonempty α] : ∃ b₁ b₂ : Finset α, corPoint b₁ ≠ corPoint b₂ := by
  obtain ⟨i⟩ := ‹Nonempty α›
  refine ⟨∅, {i}, fun h0 => ?_⟩
  have h1 := congrFun (congrFun h0 i) i
  simp [corPoint] at h1

/-- The pairs `i < j` of elements of `Fin n`: they index the entries of a symmetric
matrix above the diagonal, and the edges of the complete graph. -/
abbrev OrdPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The number of pairs `i < j`. -/
theorem card_ordPair (n : ℕ) : 2 * Fintype.card (OrdPair n) + n = n * n := by
  classical
  have h1 : Fintype.card (OrdPair n) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩
  have h3 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have e : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image fun i : Fin n => (i, i) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨p.1, Prod.ext rfl h⟩
      · rintro ⟨i, rfl⟩
        rfl
    rw [e, Finset.card_image_of_injective _ (fun i j h => (Prod.ext_iff.mp h).1),
      Finset.card_univ, Fintype.card_fin]
  have h4 : (Finset.univ : Finset (Fin n × Fin n)).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card +
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      rcases hp with hp | hp
      · exact absurd hq hp.ne
      · exact absurd hq.symm hp.ne
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact absurd hq (not_lt.mpr hp.le)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, h2, h3, ← h1] at h4
  omega

/-- The slack of the inequality of the set `a` in the dilate by `ρ` of the relaxation. -/
def corSlackDilate (ρ : ℝ) (a : Finset α) : Matrix α α ℝ →ᵃ[ℝ] ℝ :=
  corSlack a + AffineMap.const ℝ (Matrix α α ℝ) (ρ - 1)

omit [DecidableEq α] in
theorem corSlackDilate_apply (ρ : ℝ) (a : Finset α) (x : Matrix α α ℝ) :
    corSlackDilate ρ a x = ρ - (2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j) := by
  simp only [corSlackDilate, AffineMap.coe_add, Pi.add_apply, corSlack_apply,
    AffineMap.const_apply]
  ring

/-- The dilate of the relaxation is the set where the shifted slacks are nonnegative. -/
theorem smul_corRelaxation_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • corRelaxation α = {x | ∀ a, 0 ≤ corSlackDilate ρ a x} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne']
  simp only [corRelaxation, Set.mem_ofPred_eq, corSlackDilate_apply, sub_nonneg, Matrix.smul_apply,
    smul_eq_mul, ← Finset.mul_sum]
  refine forall_congr' fun a => ?_
  rw [show 2 * (ρ⁻¹ * ∑ i ∈ a, x i i) - ρ⁻¹ * ∑ i ∈ a, ∑ j ∈ a, x i j =
    ρ⁻¹ * (2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j) by ring, inv_mul_le_iff₀ hρ, mul_one]

/-- The slack matrix of the correlation polytope in the dilate of its relaxation is the shifted
matrix of unique disjointness. -/
theorem slackMatrix_cor_dilate (ρ : ℝ) :
    slackMatrix (corSlackDilate (α := α) ρ) corPoint = fun a b => udisjMatrix α a b + (ρ - 1) := by
  ext a b
  change corSlackDilate ρ a (corPoint b) = _
  simp only [corSlackDilate, AffineMap.coe_add, Pi.add_apply, corSlack_corPoint,
    AffineMap.const_apply]

/-- The entries of the matrix `M` are the squares of the products of the vectors `(1, -a)` and
`(1, b)`. -/
theorem udisjMatrix_eq_sq [Fintype α] (a b : Finset α) :
    udisjMatrix α a b =
      (∑ k : Option α, (k.elim (1 : ℝ) fun i => if i ∈ a then -1 else 0) *
        k.elim (1 : ℝ) fun i => if i ∈ b then 1 else 0) ^ 2 := by
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, mul_one]
  have e : ∑ i : α, (if i ∈ a then (-1 : ℝ) else 0) * (if i ∈ b then 1 else 0) =
      -((a ∩ b).card : ℝ) := by
    rw [← sum_ite_mem_eq_card_inter, ← Finset.sum_neg_distrib,
      ← Finset.sum_subset (Finset.subset_univ a)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hb : i ∈ b <;> simp [hi, hb]
    · intro i _ hi
      simp [hi]
  rw [e]
  unfold udisjMatrix
  ring

namespace Proof

/-- **The slack of a vertex**, written out. -/
theorem cor_slack (a b : Finset α) :
    1 - (2 * ∑ i ∈ a, corPoint b i i - ∑ i ∈ a, ∑ j ∈ a, corPoint b i j) =
      udisjMatrix α a b := by
  rw [← corSlack_apply, corSlack_corPoint]

variable [Fintype α]

/-- **The correlation polytope.** For a set with `n ≥ 1` elements, the extension complexity of
the correlation polytope is at least `(3/2) ^ n`. -/
theorem xc_corPolytope [Nonempty α] (r : ℕ) (h : xc (corPolytope α) ≤ r) :
    (3 / 2 : ℝ) ^ Fintype.card α ≤ r := by
  refine nonnegRank_udisj r (le_trans ?_ h)
  rw [← slackMatrix_cor]
  refine nonnegRank_slackMatrix_le_xc corSlack corPoint (fun a b => ?_) exists_corPoint_ne
  rw [corSlack_corPoint]
  exact udisjMatrix_nonneg a b

/-- The correlation polytope of an `n`-element set has at most `2 ^ n` vertices. -/
theorem xc_corPolytope_le : xc (corPolytope α) ≤ 2 ^ Fintype.card α := by
  have h := xc_convexHull_le (corPoint (α := α))
  rw [Fintype.card_finset] at h
  exact_mod_cast h

/-- **Between the correlation polytope and its relaxation**, the linear side: the LP rank of the
matrix `M` is at least `(3/2) ^ n - 1`. -/
theorem xcPair_cor (r : ℕ) (h : xcPair (corPolytope α) (corRelaxation α) ≤ r) :
    (3 / 2 : ℝ) ^ Fintype.card α ≤ r + 1 := by
  have h1 : xcPair (corPolytope α) (corRelaxation α) = lpRank (udisjMatrix α) := by
    rw [corRelaxation_eq, corPolytope, sandwich, slackMatrix_cor]
  rw [h1] at h
  have h2 : nonnegRank (udisjMatrix α) ≤ ((r + 1 : ℕ) : ℕ∞) :=
    (nonnegRank_le_lpRank_add_one _).trans (by
      push_cast
      exact add_le_add_left h 1)
  have h3 := nonnegRank_udisj (r + 1) h2
  exact_mod_cast h3

/-- **The PSD rank of the matrix `M`** is at most `n + 1`. -/
theorem psdRank_udisj : psdRank (udisjMatrix α) ≤ Fintype.card α + 1 := by
  have h := psdRank_square (udisjMatrix α) _ _ (udisjMatrix_eq_sq (α := α))
  rw [Fintype.card_option] at h
  exact_mod_cast h

/-- **Between the correlation polytope and its relaxation**, the semidefinite side. -/
theorem xcPSDPair_cor :
    xcPSDPair (corPolytope α) (corRelaxation α) ≤ Fintype.card α + 1 := by
  have h1 : xcPSDPair (corPolytope α) (corRelaxation α) = sdpRank (udisjMatrix α) := by
    rw [corRelaxation_eq, corPolytope, psd_sandwich, slackMatrix_cor]
  rw [h1]
  exact (sdpRank_le_psdRank _).trans psdRank_udisj

/-- **Between the correlation polytope and a dilate of its relaxation.** The extension complexity
of the pair is the LP rank of the shifted matrix of unique disjointness. -/
theorem xcPair_cor_dilate_eq {ρ : ℝ} (hρ : 0 < ρ) :
    xcPair (corPolytope α) (ρ • corRelaxation α) =
      lpRank (fun a b => udisjMatrix α a b + (ρ - 1) : Matrix (Finset α) (Finset α) ℝ) := by
  rw [smul_corRelaxation_eq hρ, corPolytope, sandwich, slackMatrix_cor_dilate]

end Proof

end Lemmata.ExtendedFormulations

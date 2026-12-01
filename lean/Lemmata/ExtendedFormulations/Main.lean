module

public import Lemmata.ExtendedFormulations.Statement
public import Lemmata.ExtendedFormulations.Proof.Duality
public import Lemmata.ExtendedFormulations.Proof.Sandwich
public import Lemmata.ExtendedFormulations.Proof.Calculus
public import Lemmata.ExtendedFormulations.Proof.RankAlgebra
public import Lemmata.ExtendedFormulations.Proof.Cover

@[expose] public section

/-!
# Extended formulations: the core

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
/-- Farkas' lemma for finitely many functionals on a vector space over an ordered field. -/
theorem farkas_lemma : FarkasLemma := fun a c h => Proof.farkas a c h

/-- Farkas' lemma for an affine function that is nonnegative on a nonempty polyhedron. -/
theorem affine_farkas : AffineFarkas := fun s w hne hw => Proof.affine_farkas s w hne hw

/-- The affine form of Farkas' lemma on an affine subspace. -/
theorem affine_farkas_on : AffineFarkasOn := fun L s w hne hw =>
  Proof.affine_farkas_on L s w hne hw

/-- The certificate of an infeasible system of affine inequalities. -/
theorem farkas_infeasible : FarkasInfeasible := fun s => Proof.farkas_infeasible s

/-- Linear programming duality, with attainment. -/
theorem lp_duality : LPDuality := fun s w hne hb => Proof.lp_duality s w hne hb

/-- The nonnegative rank through factorizations. -/
theorem nonnegRank_spec : NonnegRankSpec := fun _ =>
  ⟨fun _ => nonnegRank_le_iff, fun _ _ h => h.nonnegRank_le⟩

/-- The LP rank through factorizations. -/
theorem lpRank_spec : LPRankSpec := fun _ =>
  ⟨fun _ => lpRank_le_iff, fun _ _ _ h => h.lpRank_le⟩

/-- LP rank and nonnegative rank differ by at most one. -/
theorem lpRank_bounds : LPRankBounds := fun M =>
  ⟨Proof.lpRank_le_nonnegRank M, Proof.nonnegRank_le_lpRank_add_one M⟩

/-- Two rows with zeros and constant sum absorb the shift of an LP factorization. -/
theorem absorb_shift : AbsorbShift := fun _ _ _ _ h _ _ _ hc hsum hz₁ hz₂ =>
  h.absorb hc hsum hz₁ hz₂

/-- Neither rank increases when rows and columns are selected. -/
theorem rank_submatrix : RankSubmatrix := fun M f g =>
  ⟨Proof.nonnegRank_submatrix_le M f g, Proof.lpRank_submatrix_le M f g⟩

/-- An LP formulation of a matrix gives an LP factorization of the same size. -/
theorem formulation_factorization : FormulationFactorization := fun M L s p w h =>
  Proof.formulation_factorization M L s p w h

/-- An LP factorization of a matrix is an LP formulation over the nonnegative orthant. -/
theorem factorization_formulation : FactorizationFormulation := fun M T U μ h =>
  Proof.factorization_formulation M T U μ h

/-- The LP rank is the least number of inequalities of an LP formulation. -/
theorem formulation_complexity : FormulationComplexity := fun M r =>
  Proof.formulation_complexity M r

/-- The extension complexity through extensions. -/
theorem xc_spec : XcSpec := fun _ => ⟨fun _ => xc_le_iff, fun _ _ _ h => h.xc_le⟩

/-- An extension between points and inequalities gives an LP factorization of the slack matrix. -/
theorem extension_factorization : ExtensionFactorization := fun _ _ _ _ h v hK hv hh =>
  Proof.extension_factorization hK h v hv hh

/-- An LP factorization of a slack matrix gives an extension between points and inequalities. -/
theorem factorization_extension : FactorizationExtension := fun h v T U μ hf =>
  Proof.factorization_extension h v T U μ hf

/-- The factorization theorem for pairs. -/
theorem sandwich_theorem : SandwichTheorem := fun h v => Proof.sandwich h v

/-- The LP rank of a slack matrix is a lower bound on the extension complexity. -/
theorem slack_lower_bound_lp : SlackLowerBoundLP := fun _ h v hv hh =>
  Proof.lpRank_slackMatrix_le_xc h v hv hh

/-- The nonnegative rank of a slack matrix is a lower bound on the extension complexity. -/
theorem slack_lower_bound : SlackLowerBound := fun h v hh hne =>
  Proof.nonnegRank_slackMatrix_le_xc h v hh hne

/-- Yannakakis' theorem with the LP rank. -/
theorem yannakakis_lp : YannakakisLP := fun h v hP => Proof.yannakakis_lp h v hP

/-- Yannakakis' theorem for polytopes with two distinct points. -/
theorem yannakakis_polytope : YannakakisPolytope := fun h v hP hne =>
  Proof.yannakakis_polytope h v hP hne

/-- The extension complexity does not increase under affine maps. -/
theorem xc_image : XcImage := fun g P => Proof.xc_image_le g P

/-- The extension complexity does not increase under slicing by an affine subspace. -/
theorem xc_slice : XcSlice := fun P A => Proof.xc_inter_affine_le P A

/-- Intersecting with a halfspace costs at most one inequality. -/
theorem xc_halfspace : XcHalfspace := fun P g => Proof.xc_inter_halfspace_le P g

/-- The extension complexity of a product is at most the sum. -/
theorem xc_product : XcProduct := fun P Q => Proof.xc_prod_le P Q

/-- The extension complexity of an intersection is at most the sum. -/
theorem xc_intersection : XcIntersection := fun P Q => Proof.xc_inter_le P Q

/-- A polyhedron with `m` inequalities has extension complexity at most `m`. -/
theorem xc_polyhedron : XcPolyhedron := fun h => Proof.xc_polyhedron_le h

/-- The convex hull of `n` points has extension complexity at most `n`. -/
theorem xc_convexHull : XcConvexHull := fun v => Proof.xc_convexHull_le v

/-- The faces of a convex hull are the convex hulls of the points on them. -/
theorem convexHull_face : ConvexHullFace := fun v g hg => Proof.convexHull_inter_zero v g hg

/-- The rank is at most the nonnegative rank. -/
theorem rank_le_nonnegRank : RankLeNonnegRank := fun M => Proof.rank_le_nonnegRank M

/-- The nonnegative rank is at most the number of rows and the number of columns. -/
theorem nonnegRank_le_card : NonnegRankLeCard := fun M hM =>
  ⟨Proof.nonnegRank_le_card_rows M hM, Proof.nonnegRank_le_card_cols M hM⟩

/-- A matrix and its transpose have the same nonnegative rank. -/
theorem nonnegRank_transpose : NonnegRankTranspose := fun M => Proof.nonnegRank_transpose M

/-- Both ranks are subadditive. -/
theorem rank_add : RankAdd := fun M N => ⟨Proof.nonnegRank_add_le M N, Proof.lpRank_add_le M N⟩

/-- Products with nonnegative matrices do not increase the nonnegative rank. -/
theorem nonnegRank_mul : NonnegRankMul := fun A M B hA hB =>
  ⟨Proof.nonnegRank_mul_left_le A hA M, Proof.nonnegRank_mul_right_le M B hB⟩

/-- Products with nonnegative matrices do not increase the LP rank, with unit column sums on the
right. -/
theorem lpRank_mul : LPRankMul := fun A M B hA hB hsum =>
  ⟨Proof.lpRank_mul_left_le A hA M, Proof.lpRank_mul_right_le M B hB hsum⟩

/-- The nonnegative rank is submultiplicative under the Kronecker product. -/
theorem nonnegRank_kronecker : NonnegRankKronecker := fun M N =>
  Proof.nonnegRank_kronecker_le M N

/-- The nonnegative rank is submultiplicative under the entrywise product. -/
theorem nonnegRank_hadamard : NonnegRankHadamard := fun M N => Proof.nonnegRank_hadamard_le M N

/-- Nonnegative scaling of rows and columns does not increase the nonnegative rank. -/
theorem nonnegRank_scale : NonnegRankScale := fun M d e hd he =>
  Proof.nonnegRank_scale_le M d e hd he

/-- Nonnegative rank zero and nonnegative rank at most one. -/
theorem nonnegRank_small : NonnegRankSmall := fun M =>
  ⟨nonnegRank_eq_zero_iff, Proof.nonnegRank_le_one_iff M⟩

/-- The rectangle covering number through covers. -/
theorem rectangleCover_spec : RectangleCoverSpec := fun _ =>
  ⟨fun _ => rectangleCoverNumber_le_iff, fun _ _ h => h.number_le⟩

/-- The rank-one terms of a nonnegative factorization cover the support by rectangles. -/
theorem factorization_cover : FactorizationCover := fun _ _ _ h =>
  Proof.rectangleCover_of_factorization h

/-- The rectangle covering number of the support is at most the nonnegative rank. -/
theorem rectangleCover_bound : RectangleCoverBound := fun M =>
  Proof.rectangleCoverNumber_le_nonnegRank M

/-- A fooling set bounds the rectangle covering number from below. -/
theorem foolingSet_bound : FoolingSetBound := fun _ _ hF =>
  Proof.foolingSet_le_rectangleCoverNumber hF

/-- Weights with light rectangles bound the size of a rectangle cover from below. -/
theorem weightedCover_bound : WeightedCoverBound := fun _ _ _ w c hc hw hrect =>
  Proof.weight_le_cover hc w hw c hrect

/-- The hyperplane separation bound. -/
theorem hyperplane_separation : HyperplaneSeparation := fun _ _ _ W _ _ h hm0 hm hW =>
  Proof.hyperplane_separation h W hm0 hm hW
-- DOCS_END_MAIN

end Lemmata.ExtendedFormulations

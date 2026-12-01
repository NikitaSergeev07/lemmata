module

public import Lemmata.XCLowerBounds.Statement
public import Lemmata.XCLowerBounds.Proof.Cut
public import Lemmata.XCLowerBounds.Proof.PSD

@[expose] public section

/-!
# Exponential lower bounds for polytopes in combinatorial optimization

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
/-- A valid set of pairs of disjoint subsets of an `n`-element set has at most `2 ^ n`
elements. -/
theorem disjoint_pairs_bound : DisjointPairsBound := fun R h1 h2 =>
  Proof.disjoint_pairs_bound R h1 h2

/-- The rectangle covering number of the support of `M` is at least `(3/2) ^ n`. -/
theorem rectangleCover_udisj : RectangleCoverUDISJ := fun k hk =>
  lt_of_forall_le_imp Proof.rectangleCoverNumber_udisj k hk

/-- The nonnegative rank of `M` is at least `(3/2) ^ n`. -/
theorem nonnegRank_udisj : NonnegRankUDISJ := fun k hk =>
  lt_of_forall_le_imp Proof.nonnegRank_udisj k hk

/-- The matrix `M` is a slack matrix of the correlation polytope. -/
theorem cor_slack : CorSlack := ⟨Proof.cor_slack, corPolytope_subset_corRelaxation⟩

/-- The extension complexity of the correlation polytope is between `(3/2) ^ n` and `2 ^ n`. -/
theorem xc_corPolytope : XcCorPolytope :=
  ⟨fun k hk => lt_of_forall_le_imp Proof.xc_corPolytope k hk, Proof.xc_corPolytope_le⟩

/-- The cut polytope on `n + 1` vertices and the correlation polytope of an `n`-element set
are linearly isomorphic. -/
theorem cut_correlation : CutCorrelation := Proof.cut_correlation

/-- The extension complexity of the cut polytope is monotone in the vertex set. -/
theorem xc_cut_mono : XcCutMono := fun f => Proof.xc_cut_mono f

/-- The extension complexity of the cut polytope on `n` vertices is at least
`(3/2) ^ (n - 1)`. -/
theorem xc_cutPolytope : XcCutPolytope :=
  ⟨Proof.xc_cutPolytope_option, fun hV k hk =>
    lt_of_forall_le_imp (Proof.xc_cutPolytope hV) k hk⟩

/-- The PSD rank of an entrywise square is at most the size of a factorization. -/
theorem psdRank_square : PSDRankSquare := fun M t u h => Proof.psdRank_square M t u h

/-- The PSD rank of an entrywise square is at most the rank. -/
theorem psdRank_square_rank : PSDRankSquareRank := fun M N h => Proof.psdRank_square_rank M N h

/-- The PSD rank of `M` is at most `n + 1`. -/
theorem psdRank_udisj : PSDRankUDISJ := Proof.psdRank_udisj

/-- A polytope with a 0/1 slack matrix has a small semidefinite extension. -/
theorem xcPSD_zero_one : XcPSDZeroOne := fun h v hP h01 => Proof.xcPSD_zero_one h v hP h01

/-- Between the correlation polytope and its relaxation: linear extensions are large, and a
semidefinite extension is small. -/
theorem cor_sandwich : CorSandwich :=
  ⟨fun k hk => not_le.mp fun hx => absurd (Proof.xcPair_cor k hx) (not_le.mpr hk),
    Proof.xcPSDPair_cor⟩
-- DOCS_END_MAIN

end Lemmata.XCLowerBounds

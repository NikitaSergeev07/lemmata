module

public import Lemmata.XCLowerBounds.Statement
public import Lemmata.XCLowerBounds.Proof.Cut
public import Lemmata.XCLowerBounds.Proof.PSD
public import Lemmata.XCLowerBounds.Proof.Stable
public import Lemmata.XCLowerBounds.Proof.TSP
public import Lemmata.XCLowerBounds.Proof.Quantum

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
  natCast_lt_of_forall_le Proof.rectangleCoverNumber_udisj k hk

/-- The nonnegative rank of `M` is at least `(3/2) ^ n`. -/
theorem nonnegRank_udisj : NonnegRankUDISJ := fun k hk =>
  natCast_lt_of_forall_le Proof.nonnegRank_udisj k hk

/-- The matrix `M` is a slack matrix of the correlation polytope. -/
theorem cor_slack : CorSlack := ⟨Proof.cor_slack, corPolytope_subset_corRelaxation⟩

/-- The extension complexity of the correlation polytope is between `(3/2) ^ n` and `2 ^ n`. -/
theorem xc_corPolytope : XcCorPolytope :=
  ⟨fun k hk => natCast_lt_of_forall_le Proof.xc_corPolytope k hk, Proof.xc_corPolytope_le⟩

/-- The cut polytope on `n + 1` vertices and the correlation polytope of an `n`-element set
are linearly isomorphic. -/
theorem cut_correlation : CutCorrelation := Proof.cut_correlation

/-- The extension complexity of the cut polytope is monotone in the vertex set. -/
theorem xc_cut_mono : XcCutMono := fun f => Proof.xc_cut_mono f

/-- The extension complexity of the cut polytope on `n` vertices is at least
`(3/2) ^ (n - 1)`. -/
theorem xc_cutPolytope : XcCutPolytope :=
  ⟨Proof.xc_cutPolytope_option, fun hV k hk =>
    natCast_lt_of_forall_le (Proof.xc_cutPolytope hV) k hk⟩

/-- A projection of a face has at most the extension complexity of the set. -/
theorem xc_face_extension : XcFaceExtension := fun P g π => Proof.xc_face_extension P g π

/-- The extension complexity of the stable set polytope is monotone under induced subgraphs. -/
theorem xc_stab_mono : XcStabMono := fun _ _ f => Proof.xc_stab_mono f

/-- The stable set polytope of the graph `H_n` has a face that projects onto the correlation
polytope. -/
theorem stab_face_cor : StabFaceCor := fun n =>
  ⟨StabVertex n, inferInstance, inferInstance, stabGadget n, stabFace n, stabProj n,
    card_stabVertex n, stabFace_nonneg, Proof.stab_face_cor n⟩

/-- There are graphs on `n` vertices whose stable set polytopes have extension complexity at
least `(3/2) ^ ⌊√(n/2)⌋`. -/
theorem xc_stabPolytope : XcStabPolytope := fun n hn => by
  obtain ⟨G, hG⟩ := Proof.xc_stabPolytope n hn
  exact ⟨G, fun k hk => natCast_lt_of_forall_le hG k hk⟩

/-- The extension complexity of the traveling salesman polytope is monotone in the number of
vertices. -/
theorem xc_tsp_mono : XcTSPMono := fun hV h => Proof.xc_tsp_mono hV h

/-- A traveling salesman polytope on `39 n ^ 2 - 15 n` vertices has a face that projects onto
the correlation polytope. -/
theorem tsp_face_cor : TSPFaceCor := fun n hn =>
  ⟨TNode n × Fin 3, inferInstance, (liftFace (TArc n)).toAffineMap, tspProj hn, by
    have h := card_tNode n
    rw [Fintype.card_prod, Fintype.card_fin]
    omega, liftFace_nonneg n, Proof.tsp_face_cor hn⟩

/-- The extension complexity of the traveling salesman polytope on `n` vertices is at least
`(3/2) ^ ⌊√(n/39)⌋`. -/
theorem xc_tspPolytope : XcTSPPolytope := fun hV k hk =>
  natCast_lt_of_forall_le (Proof.xc_tspPolytope hV) k hk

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
/-- A one-way quantum protocol that computes a matrix in expectation is a PSD factorization. -/
theorem quantumProtocol_factorization : QuantumProtocolFactorization :=
  fun M ρ E val hp hM => Proof.quantumProtocol_factorization M ρ E val hp hM

/-- A PSD factorization of size `r` gives a one-way quantum protocol with messages of dimension
`r + 1`. -/
theorem factorization_quantumProtocol : FactorizationQuantumProtocol :=
  fun M A B h => Proof.factorization_quantumProtocol M A B h

/-- One-way quantum protocols for a slack matrix and semidefinite extensions of the polytope. -/
theorem quantumProtocol_extension : QuantumProtocolExtension :=
  fun h v hP hne => Proof.quantumProtocol_extension h v hP hne

/-- The entrywise square of a matrix with a factorization of size `r` is computed by a protocol
with messages of dimension `r + 1`. -/
theorem quantumProtocol_square : QuantumProtocolSquare :=
  fun M t u h => Proof.quantumProtocol_square M t u h

/-- The matrix `M` is computed by a protocol with messages of dimension `n + 2`. -/
theorem quantumProtocol_udisj : QuantumProtocolUDISJ := Proof.quantumProtocol_udisj
-- DOCS_END_MAIN

end Lemmata.XCLowerBounds

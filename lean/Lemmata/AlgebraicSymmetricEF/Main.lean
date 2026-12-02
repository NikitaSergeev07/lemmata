module

public import Lemmata.AlgebraicSymmetricEF.Statement
public import Lemmata.AlgebraicSymmetricEF.Proof.Permutahedron

public section

namespace Lemmata.AlgebraicSymmetricEF

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem facet_orbits : FacetOrbits := fun hn hκ k =>
  ⟨Proof.stabilizer_eq_top_or_point hn hκ k, Proof.ncard_orbit hn hκ k⟩

theorem quadratic_lower_bound : QuadraticLowerBound :=
  fun _ _ _ _ _ _ J H ζ B v hn hsym hJ hH hζ hBconv hBext hBinv hv hvζ =>
    Proof.quadratic_lower_bound hn hsym J hJ H ζ B v hH hζ hBconv hBext hBinv hv hvζ

theorem quadratic_lower_bound_faces : QuadraticLowerBoundFaces :=
  fun _ _ _ _ _ _ J H ζ f v hn hsym hJ hH hζ hf hfinv hvP hv hvζ =>
    Proof.quadratic_lower_bound_faces hn hsym J hJ H ζ f v hH hζ hf hfinv hvP hv hvζ

theorem segment_choices : SegmentChoices := fun _ j hn =>
  ⟨Proof.hasSegmentOrbits_segmentGroup hn j, fun hj1 hjn => Proof.exists_isExchange hn hj1 hjn⟩

theorem permutahedron_bound : PermutahedronBound := fun _ _ _ _ hn hsym =>
  Proof.permutahedron_bound hn hsym
-- DOCS_END_MAIN

end Lemmata.AlgebraicSymmetricEF

module

public import Lemmata.VertexCoverLP.Statement
public import Lemmata.VertexCoverLP.Proof.VertexCover
public import Lemmata.VertexCoverLP.Proof.Count

public section

namespace Lemmata.VertexCoverLP

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem reduction_maxMin : ReductionMaxMin :=
  fun val₁ val₂ opt₂ inst sol μ ζ _ _ hc hs hζ hopt hval hexact =>
    fc_reduction_max_min val₁ val₂ opt₂ inst sol μ ζ hc hs hζ hopt hval hexact

theorem reduction_maxMax : ReductionMaxMax :=
  fun val₁ val₂ opt₂ inst sol μ ζ _ _ hc hs hζ hopt hval hexact =>
    fc_reduction_max_max val₁ val₂ opt₂ inst sol μ ζ hc hs hζ hopt hval hexact

theorem optimum_spec : OptimumSpec := fun G W =>
  ⟨⟨fun U hU => vertexCoverOpt_le G W ⟨U, hU⟩, exists_vertexCover_eq G W⟩,
    fun I hI => le_independentSetOpt G W ⟨I, hI⟩, exists_independentSet_eq G W⟩

theorem factor_monotone : FactorMonotone := fun G _ _ h =>
  ⟨fun hρ => fcVertexCover_anti G hρ h, fcIndependentSet_anti G h⟩

theorem hostGraph_card : HostGraphCard := card_hostVertex

theorem vertexCover_from_oneFreeBit : VertexCoverFromOneFreeBit := fun n k _ _ hc hs =>
  fcOneFreeBit_le_fcVertexCover n k hc hs

theorem independentSet_from_oneFreeBit : IndependentSetFromOneFreeBit := fun n k _ _ hc hs =>
  fcOneFreeBit_le_fcIndependentSet n k hc hs

theorem vertexCover_hardness : VertexCoverHardness := fun n k _ =>
  ⟨fun h0 h1 => fcOneFreeBit_le_fcVertexCover_eps n k h0 h1,
    fun h0 h1 => fcOneFreeBit_le_fcIndependentSet_eps n k h0 h1⟩
-- DOCS_END_MAIN

end Lemmata.VertexCoverLP

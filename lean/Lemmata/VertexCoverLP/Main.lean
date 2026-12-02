module

public import Lemmata.VertexCoverLP.Statement
public import Lemmata.VertexCoverLP.Proof.VertexCover
public import Lemmata.VertexCoverLP.Proof.Count
public import Lemmata.VertexCoverLP.Proof.Upper
public import Lemmata.VertexCoverLP.Proof.Hyper

public section

namespace Lemmata.VertexCoverLP

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem reduction_maxMin : ReductionMaxMin :=
  fun val₁ val₂ opt₂ inst sol μ ζ c s hc hs hζ hopt hval hexact =>
    (reduction_to_min val₁ val₂ opt₂ inst sol μ ζ c s hc hs hζ hopt hval hexact).1

theorem reduction_maxMax : ReductionMaxMax :=
  fun val₁ val₂ opt₂ inst sol μ ζ c s hc hs hζ hopt hval hexact =>
    (reduction_to_max val₁ val₂ opt₂ inst sol μ ζ c s hc hs hζ hopt hval hexact).1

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

theorem greedy_coloring : GreedyColoring := fun G => by
  classical
  refine ⟨colorOf G, fun v w hvw h => ?_, fun I hI => ?_⟩
  · have hw : w ∈ colorClass G (colorOf G v) := by
      rw [h]
      exact mem_colorClass_colorOf G w
    exact isIndependentSet_colorClass G _ v (mem_colorClass_colorOf G v) w hw hvw
  · have e : I.image (colorOf G) =
        Finset.univ.filter fun j : Fin (Fintype.card _) => (I ∩ colorClass G j).Nonempty := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, Finset.mem_inter.mpr ⟨hv, mem_colorClass_colorOf G v⟩⟩
      · rintro ⟨v, hv⟩
        rw [Finset.mem_inter] at hv
        exact ⟨v, hv.1, (mem_colorClass_iff G v j).mp hv.2⟩
    rw [e]
    exact sq_card_meeting_le G hI

theorem independentSet_upper : IndependentSetUpper := fun G => fcIndependentSet_le G

theorem hyperVertexCover_from_notEqual : HyperVertexCoverFromNotEqual :=
  fun n _ k _ _ hq hc hs => fcNotEqual_le_fcHyperVertexCover n k hq hc hs

theorem hyperVertexCover_hardness : HyperVertexCoverHardness := fun n _ k _ hq hε0 hε1 =>
  fcNotEqual_le_fcHyperVertexCover_eps n k hq hε0 hε1
-- DOCS_END_MAIN

end Lemmata.VertexCoverLP

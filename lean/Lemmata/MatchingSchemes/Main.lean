module

public import Lemmata.MatchingSchemes.Statement
public import Lemmata.MatchingSchemes.Proof.Formulation

public section

namespace Lemmata.MatchingSchemes

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem mutualInfo_sqrt : MutualInfoSqrt := fun P hP => mutualInfo_ge_sum_sq P hP

theorem twoIntersecting_triples : TwoIntersectingTriples := fun hk F h3 h2 =>
  card_le_of_two_intersecting hk F h3 h2

theorem crossing_parity : CrossingParity := fun _ hμ U => odd_crossing_iff hμ U

theorem matchingSlack_entries : MatchingSlackEntries := fun ε μ hμ U hU =>
  ⟨insideEdges_le hμ hU, slack_eq ε μ U⟩

theorem matchingSlack_rank : MatchingSlackRank := fun _ hε0 hε1 => by
  obtain ⟨c, hc, n₀, h⟩ := nonnegRank_matchingSlack_ge hε0 hε1
  exact ⟨c, hc, n₀, fun V _ _ hV hn => natCast_lt_of_forall_le fun r hr => h V hV hn r hr⟩

theorem matchingOddSets_lower : MatchingOddSetsLower := fun _ hε0 hε1 => by
  obtain ⟨c, hc, n₀, h⟩ := fcMatchingOddSets_ge hε0 hε1
  exact ⟨c, hc, n₀, fun V _ _ hV hn k hk => natCast_lt_of_forall_le
    (fun r hr => sub_le_iff_le_add.mpr (h V hV hn r hr)) k (lt_sub_iff_add_lt.mpr hk)⟩

theorem matchingOddSets_upper : MatchingOddSetsUpper := fun _ _ _ _ hε =>
  fcMatchingOddSets_le hε
-- DOCS_END_MAIN

end Lemmata.MatchingSchemes

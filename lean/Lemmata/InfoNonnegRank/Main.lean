module

public import Lemmata.InfoNonnegRank.Statement
public import Lemmata.InfoNonnegRank.Proof.Internal
public import Lemmata.InfoNonnegRank.Proof.Marginal
public import Lemmata.InfoNonnegRank.Proof.UDISJ

public section

namespace Lemmata.InfoNonnegRank

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

-- DOCS_BEGIN_MAIN
theorem external_internal : ExternalInternal := fun P A B S hP h =>
  Proof.external_internal P hP A B S h

theorem commonInfo_kronecker : CommonInfoKronecker := fun M N hM0 hN0 hM hN =>
  Proof.commonInfo_kronecker M N hM0 hN0 hM hN

theorem recoding_disjoint : RecodingDisjoint := fun p q hp hq h =>
  Proof.recoding_disjoint p q hp hq h

theorem commonInfoGiven_disjoint : CommonInfoGivenDisjoint := fun M hM0 h0 h1 =>
  Proof.commonInfo_disjoint M hM0 h0 h1

theorem nonnegRank_completion : NonnegRankCompletion := fun M hM0 h0 h1 =>
  lt_of_forall_le_imp fun r hr => Proof.nonnegRank_completion M hM0 h0 h1 r hr
-- DOCS_END_MAIN

end Lemmata.InfoNonnegRank

module

public import Lemmata.InfoNonnegRank.Statement
public import Lemmata.InfoNonnegRank.Proof.Internal
public import Lemmata.InfoNonnegRank.Proof.Marginal
public import Lemmata.InfoNonnegRank.Proof.UDISJ
public import Lemmata.InfoNonnegRank.Proof.Power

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
  natCast_lt_of_forall_le fun r hr => Proof.nonnegRank_completion M hM0 h0 h1 r hr

theorem seedInfo_formula : SeedInfoFormula := fun _ _ _ h hW => seedInfo_trivial_eq h hW

theorem dual_bound : DualBound := fun M L β hM0 hW hβ => Proof.dual_bound M L β hM0 hW hβ

theorem commonInfo_tensorPower : CommonInfoTensorPower := fun M hM0 hM n =>
  Proof.commonInfo_tensorPower M hM0 hM n

theorem commonInfo_disjMatrix : CommonInfoDisjointness := Proof.commonInfo_disjMatrix
-- DOCS_END_MAIN

end Lemmata.InfoNonnegRank

module

public import Lemmata.LPHardnessInP.Matching.Main
public import Lemmata.LPHardnessInP.Joins.Main
public import Lemmata.LPHardnessInP.Parity.Main
public import Lemmata.LPHardnessInP.ObjectiveReversal.Main
public import Lemmata.LPHardnessInP.ParityExtension.Main
public import Lemmata.LPHardnessInP.Unconditional.Main

@[expose] public section

namespace Lemmata.LPHardnessInP

-- DOCS_BEGIN_MAIN
/-
The four application theorems concern concrete combinatorial domains and
actual edge costs. Each concludes L ≤ m + 1 from an explicit shifted
nonnegative-rank lower bound and a formulation with affine certificates.
The parity extension below derives the rank bound from explicit JSY
partition and entropy hypotheses. For matching, joins and odd cuts the
last group removes both inputs: the rank bound is the theorem of the
entry `matching-relaxation-schemes`, and Farkas certificates exist by
the entry `extended-formulations-core`.
-/
export Matching (matching_lp_lower_bound oddCut_lp_lower_bound)
export Joins (vjoin_lp_lower_bound)
export Parity (parity_matching_lp_lower_bound)
export ParityExtension (parity_lp_lower_bound_from_jsy)
export Unconditional (shifted_crossing_rank exists_certifiedLP matching_lp_exponential
  vjoin_lp_exponential oddCut_lp_exponential)
-- DOCS_END_MAIN

end Lemmata.LPHardnessInP

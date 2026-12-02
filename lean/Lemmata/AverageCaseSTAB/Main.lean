module

public import Lemmata.AverageCaseSTAB.Statement
public import Lemmata.AverageCaseSTAB.Proof.Extras

public section

namespace Lemmata.AverageCaseSTAB

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
/-- The number of vertices of the gadget. -/
theorem gadget_card : GadgetCard := Proof.gadget_card

/-- The stability number of the gadget. -/
theorem gadget_stability : GadgetStability := Proof.gadget_stability

/-- Lemma 4.2: a graph that contains the gadget of `K_t` as an induced subgraph. -/
theorem gadget_lower_bound : GadgetLowerBound := fun G t ℓ hℓ h k hk =>
  Proof.gadget_lower_bound G t ℓ hℓ h k hk

/-- The formulation complexity is at most the number of stable sets. -/
theorem few_stable_sets : FewStableSets := fun G => Proof.fcIndependentSet_le_card G
-- DOCS_END_MAIN

end Lemmata.AverageCaseSTAB

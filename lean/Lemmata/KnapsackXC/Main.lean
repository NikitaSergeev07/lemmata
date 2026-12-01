module

public import Lemmata.KnapsackXC.Statement
public import Lemmata.KnapsackXC.Proof.Knapsack

@[expose] public section

/-!
# The extension complexity of the knapsack polytope

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.KnapsackXC

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

-- DOCS_BEGIN_MAIN
/-- There are positive real weights without integer relations. -/
theorem aggregation_weights : AggregationWeights := fun m => Proof.aggregation_weights m

/-- The knapsack inequality is valid for both knapsack polytopes. -/
theorem knapsack_valid : KnapsackValid := fun a b => Proof.knapsack_valid a b

/-- A knapsack polytope with `(3 n ^ 2 + n) / 2` items has a face that projects onto the
correlation polytope. -/
theorem knapsack_face_cor : KnapsackFaceCor := fun n hn => by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := Proof.knapsack_face_cor n hn
  exact ⟨KVar n, inferInstance, a, b, kProj n, Proof.card_kVar n, ha, hb, h1, h2⟩

/-- Adding items does not decrease the extension complexity of a knapsack polytope. -/
theorem xc_knapsack_mono : XcKnapsackMono := fun f a a' b ha ha' =>
  Proof.xc_knapsack_mono f a a' b ha ha'

/-- There are 0-1 knapsack polytopes with `N` items and extension complexity at least
`(3/2) ^ ⌊√(N/2)⌋`. -/
theorem xc_knapsack : XcKnapsack := fun N hN => by
  obtain ⟨a, b, ha, hb, h⟩ := Proof.xc_knapsack_lt N hN
  exact ⟨a, b, ha, hb, fun k hk => (h k hk).1⟩

/-- There are unbounded knapsack polytopes with `N` items and extension complexity at least
`(3/2) ^ ⌊√(N/2)⌋`. -/
theorem xc_unboundedKnapsack : XcUnboundedKnapsack := fun N hN => by
  obtain ⟨a, b, ha, hb, h⟩ := Proof.xc_knapsack_lt N hN
  exact ⟨a, b, ha, hb, fun k hk => (h k hk).2⟩
-- DOCS_END_MAIN

end Lemmata.KnapsackXC

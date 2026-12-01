module

public import Lemmata.DistributionalLowerBounds.Statement
public import Lemmata.DistributionalLowerBounds.Proof.Bounds
public import Lemmata.DistributionalLowerBounds.Proof.FrankWolfe

@[expose] public section

namespace Lemmata.DistributionalLowerBounds

-- DOCS_BEGIN_MAIN
/-- The feasible sets are compact, convex and `(α/2, 2)`-uniformly convex with diameter `D`. -/
theorem hard_sets : HardSets := Proof.hard_sets

/-- The objective is `L`-smooth and `L`-strongly convex; `x⋆_π` is its unique minimizer over the
feasible set, and the minimum value is common to all instances. -/
theorem hard_optimum : HardOptimum := Proof.hard_optimum

/-- The paired oracle answers with the value and the gradient of the objective and with a linear
minimization oracle of the feasible set. -/
theorem hard_oracle : HardOracle := Proof.hard_oracle

/-- Main expectation and same-threshold probability bounds (Theorems 2.7 and 2.9). -/
theorem distributional_lower_bounds : MainBounds := Proof.main_bounds

/-- Hard fixed instances, chosen before the independent random seed. -/
theorem fixed_instance_lower_bounds : FixedInstanceBounds := Proof.fixed_bounds

/-- First-return stopping-time tail (Corollary 2.10); nontermination is included in the tail. -/
theorem stopping_time_lower_bound : StoppingTailBound := Proof.stopping_bound

/-- Frank–Wolfe with any measurable step-size rule is a method of the model, so on some instance
its iterate after `T` steps has gap at least `b_T`. -/
theorem frank_wolfe_lower_bound : FrankWolfeLowerBound := Proof.frank_wolfe_bound
-- DOCS_END_MAIN

end Lemmata.DistributionalLowerBounds

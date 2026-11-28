module

public import Lemmata.GreedySharp.Extras

@[expose] public section

/-!
# Greedy adapts to sharpness

Each theorem proves the statement of the result named in its docstring, in the numbering of
arXiv:2002.04063.
-/

namespace Lemmata.GreedySharp

-- DOCS_BEGIN_MAIN
/-- Theorem 1: under `(c, θ)`-monotonic sharpness the greedy algorithm returns a
`1 - (1 - θ/c)^{1/θ}` approximation. -/
theorem monotonic_sharp_greedy : MonotonicSharpGreedy := Proof.monotonic_sharp_greedy

/-- Theorem 3: under `(c, θ)`-submodular sharpness the greedy algorithm returns a
`1 - (1 - θ/c)^{1/θ}` approximation. -/
theorem submodular_sharp_greedy : SubmodularSharpGreedy := Proof.submodular_sharp_greedy

/-- Corollary 1: the classical `1 - 1/e` guarantee for every monotone submodular function. -/
theorem greedy_classic : GreedyClassic := Proof.greedy_classic

/-- Lemma 2: the case `c = 1`, `θ = 0` holds for every monotone submodular function, and monotonic
sharpness implies submodular sharpness. -/
theorem submodular_sharp_facts : SubmodularSharpFacts := Proof.submodular_sharp_facts

/-- Lemmas 1 and 2: sharpness is preserved under increasing `c` and decreasing `θ`. -/
theorem sharpness_monotone : SharpnessMonotone := Proof.sharpness_monotone

/-- Theorem 2: under dynamic `(c, θ)`-monotonic sharpness the greedy algorithm returns a
`1 - G_k` approximation, for every `k`. -/
theorem dyn_monotonic_sharp_greedy : DynMonotonicSharpGreedy := Proof.dyn_monotonic_sharp_greedy

/-- Theorem 4: under dynamic `(c, θ)`-submodular sharpness the greedy algorithm returns a
`1 - G_k` approximation, for every `k`. -/
theorem dyn_submodular_sharp_greedy : DynSubmodularSharpGreedy :=
  Proof.dyn_submodular_sharp_greedy

/-- Observation 1: constant parameters give `G_j = (1 - θ j/(c k))^{1/θ}`. -/
theorem dyn_constant : DynConstant := Proof.dyn_constant

/-- The guarantee `1 - (1 - θ/c)^{1/θ}` is at least `1 - e^{-1/c}`, increases with `θ`, decreases
with `c`, equals `1/c` at `θ = 1` and tends to `1 - e^{-1/c}` as `θ → 0`. -/
theorem guarantee_properties : GuaranteeProperties := Proof.guarantee_properties

/-- Proposition 2: monotonic sharpness of a linear function is a condition on the subsets of
`S⋆`. -/
theorem linear_sharp : LinearSharp := Proof.linear_sharp

/-- Lemma 1 (3), corrected: with `|V \ S⋆| ≥ k`, only sets of size `k` need to be checked. -/
theorem size_k_suffices : SizeKSuffices := Proof.size_k_suffices

/-- Lemma 1 (3) fails without room outside `S⋆`. -/
theorem size_k_counterexample : SizeKCounterexample := Proof.size_k_counterexample

/-- Proposition 4 fails for `k = 2`: sharpness forces `c ≥ 2^θ`. -/
theorem coverage_counterexample : CoverageCounterexample := Proof.coverage_counterexample
-- DOCS_END_MAIN

end Lemmata.GreedySharp

module

public import Lemmata.GreedySharp.Greedy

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
-- DOCS_END_MAIN

end Lemmata.GreedySharp

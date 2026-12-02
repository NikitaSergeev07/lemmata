module

public import Lemmata.AverageCaseSTAB.Defs

@[expose] public section

/-!
# Average case polyhedral complexity of the stable set problem: statements

The statements of the entry, as propositions. The stable set problem of a graph `G` is the
independent set problem of the core with factor one: the feasible solutions are the stable sets
of `G`, and there is an objective function for every induced subgraph.
-/

namespace Lemmata.AverageCaseSTAB

open Lemmata.ExtendedFormulations

universe u

/-- **The size of the gadget.** The gadget of `K_t` has `t + (ℓ + 1) t (t - 1)` vertices. -/
def GadgetCard : Prop :=
  ∀ t ℓ : ℕ, Fintype.card (GadgetVertex t ℓ) = t + (ℓ + 1) * (t * (t - 1))

/-- **The stability number of the gadget.** For even `ℓ` and `t ≥ 1`, twice the stability number
of the gadget of `K_t` is `2 + (ℓ + 1) t (t - 1)`. -/
def GadgetStability : Prop :=
  ∀ t ℓ : ℕ, Even ℓ → 1 ≤ t →
    2 * independentSetOpt (gadget t ℓ) Finset.univ =
      2 + ((ℓ : ℝ) + 1) * ((t * (t - 1) : ℕ) : ℝ)

/-- **A gadget gives a lower bound.** If a graph `G` contains the gadget of `K_t`, for an even
`ℓ`, as an induced subgraph, then the formulation complexity of the stable set problem of `G` is
at least `(3/2) ^ t - 2`: every natural number below this bound is below the formulation
complexity. -/
def GadgetLowerBound : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) (t ℓ : ℕ), Even ℓ →
    Nonempty (gadget t ℓ ↪g G) →
      ∀ k : ℕ, (k : ℝ) < (3 / 2 : ℝ) ^ t - 2 → (k : ℕ∞) < fcIndependentSet G 1

/-- **Few stable sets.** The formulation complexity of the stable set problem of a finite graph
is at most the number of its stable sets. -/
def FewStableSets : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    fcIndependentSet G 1 ≤ Nat.card {I : Finset V // IsIndependentSet G I}

end Lemmata.AverageCaseSTAB

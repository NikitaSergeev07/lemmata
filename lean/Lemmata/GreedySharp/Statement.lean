module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Greedy adapts to sharpness: statements

A set function `f` on the finite subsets of a type is maximized over the subsets of a finite ground
set `V` with at most `k` elements. The greedy algorithm adds, `k` times, an element of largest
marginal value. Sharpness compares how much `f` can still gain near an optimal solution `S⋆` with
how far a set is from `S⋆`, as Hölderian error bounds do in continuous optimization. Runs of the
greedy algorithm are predicates: every tie-breaking rule is allowed.
-/

namespace Lemmata.GreedySharp

universe u

section Defs

variable {α : Type u} [DecidableEq α]

/-- The marginal value `f_S(e) = f(S + e) - f(S)`. -/
def marginal (f : Finset α → ℝ) (S : Finset α) (e : α) : ℝ := f (insert e S) - f S

/-- `f` is submodular: the marginal values have diminishing returns, `f_B(e) ≤ f_A(e)` for
`A ⊆ B` and `e ∉ B`. -/
def IsSubmodular (f : Finset α → ℝ) : Prop :=
  ∀ A B : Finset α, A ⊆ B → ∀ e, e ∉ B → marginal f B e ≤ marginal f A e

/-- `S⋆` is an optimal solution of `max {f(S) : S ⊆ V, |S| ≤ k}` (problem (P₁)). -/
def IsOptimal (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (Sstar : Finset α) : Prop :=
  Sstar ⊆ V ∧ Sstar.card ≤ k ∧ ∀ S ⊆ V, S.card ≤ k → f S ≤ f Sstar

/-- **Definition 1** (monotonic sharpness) with respect to the optimal solution `S⋆`:
`∑_{e ∈ S⋆ \ S} f_S(e) ≥ (|S⋆ \ S|/(kc))^{1/θ} f(S⋆)` for all `S ⊆ V` with `|S| ≤ k`. -/
def IsMonotonicSharp (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℝ) (Sstar : Finset α) :
    Prop :=
  ∀ S ⊆ V, S.card ≤ k →
    ((Sstar \ S).card / (k * c) : ℝ) ^ (1 / θ) * f Sstar ≤ ∑ e ∈ Sstar \ S, marginal f S e

/-- **Definition 3** (submodular sharpness) with respect to the optimal solution `S⋆`: every
`S ⊆ V` with `|S| ≤ k` and `f(S) < f(S⋆)` has an element `e ∈ S⋆ \ S` with
`f_S(e) ≥ (f(S⋆) - f(S))^{1-θ} f(S⋆)^θ/(kc)`. -/
def IsSubmodularSharp (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℝ) (Sstar : Finset α) :
    Prop :=
  ∀ S ⊆ V, S.card ≤ k → f S < f Sstar → ∃ e ∈ Sstar \ S,
    (f Sstar - f S) ^ (1 - θ) * f Sstar ^ θ / (k * c) ≤ marginal f S e

/-- A run of the greedy algorithm (Algorithm 1) for `k` steps: `S_0 = ∅`, and `S_{i+1}` adds to
`S_i` an element of `V \ S_i` of largest marginal value. -/
def IsGreedyRun (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (S : ℕ → Finset α) : Prop :=
  S 0 = ∅ ∧ ∀ i < k, ∃ e ∈ V \ S i, S (i + 1) = insert e (S i) ∧
    ∀ e' ∈ V \ S i, marginal f (S i) e' ≤ marginal f (S i) e

end Defs

/-- **Theorem 1.** For a monotone submodular function with `f(∅) ≥ 0` that is `(c, θ)`-monotonic
sharp, `c ≥ 1` and `θ ∈ (0, 1]`, the greedy algorithm returns a set with
`f(S^g) ≥ (1 - (1 - θ/c)^{1/θ}) f(S⋆)`. -/
def MonotonicSharpGreedy : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℝ)
    (Sstar : Finset α) (S : ℕ → Finset α),
    Monotone f → IsSubmodular f → 0 ≤ f ∅ → 1 ≤ k → 1 ≤ c → 0 < θ → θ ≤ 1 →
    IsOptimal V f k Sstar → IsMonotonicSharp V f k c θ Sstar → IsGreedyRun V f k S →
      (1 - (1 - θ / c) ^ (1 / θ)) * f Sstar ≤ f (S k)

/-- **Theorem 3.** For a monotone submodular function with `f(∅) ≥ 0` that is `(c, θ)`-submodular
sharp, `c ≥ 1` and `θ ∈ (0, 1]`, the greedy algorithm returns a set with
`f(S^g) ≥ (1 - (1 - θ/c)^{1/θ}) f(S⋆)`. -/
def SubmodularSharpGreedy : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℝ)
    (Sstar : Finset α) (S : ℕ → Finset α),
    Monotone f → 0 ≤ f ∅ → 1 ≤ k → 1 ≤ c → 0 < θ → θ ≤ 1 →
    IsSubmodularSharp V f k c θ Sstar → IsGreedyRun V f k S →
    Sstar ⊆ V → (1 - (1 - θ / c) ^ (1 / θ)) * f Sstar ≤ f (S k)

/-- **Corollary 1** (the classical guarantee). For every monotone submodular function with
`f(∅) ≥ 0`, the greedy algorithm returns a set with `f(S^g) ≥ (1 - 1/e) f(S⋆)`. -/
def GreedyClassic : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (Sstar : Finset α)
    (S : ℕ → Finset α),
    Monotone f → IsSubmodular f → 0 ≤ f ∅ → 1 ≤ k → IsOptimal V f k Sstar →
    IsGreedyRun V f k S → (1 - Real.exp (-1)) * f Sstar ≤ f (S k)

/-- **Lemma 2** (submodular sharpness). Every monotone submodular function satisfies the
inequality of Definition 3 with `c = 1` and `θ = 0`, `max_{e ∈ S⋆ \ S} f_S(e) ≥ (f(S⋆) - f(S))/k`,
and `(c, θ)`-monotonic sharpness implies `(c, θ)`-submodular sharpness. -/
def SubmodularSharpFacts : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (Sstar : Finset α),
    Monotone f → IsSubmodular f → 0 ≤ f ∅ → 1 ≤ k → IsOptimal V f k Sstar →
      (∀ S ⊆ V, S.card ≤ k → f S < f Sstar →
        ∃ e ∈ Sstar \ S, (f Sstar - f S) / k ≤ marginal f S e) ∧
      ∀ c θ : ℝ, 0 < c → 0 < θ → θ ≤ 1 → IsMonotonicSharp V f k c θ Sstar →
        IsSubmodularSharp V f k c θ Sstar

/-- **Lemmas 1 and 2** (monotonicity in the parameters). If `f` is `(c, θ)`-monotonic
(submodular) sharp, it is `(c', θ')`-monotonic (submodular) sharp for all `c' ≥ c` and
`0 < θ' ≤ θ`. -/
def SharpnessMonotone : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (Sstar : Finset α)
    (c θ c' θ' : ℝ),
    Monotone f → 0 ≤ f ∅ → IsOptimal V f k Sstar → 1 ≤ c → c ≤ c' → 0 < θ' → θ' ≤ θ → θ ≤ 1 →
      (IsMonotonicSharp V f k c θ Sstar → IsMonotonicSharp V f k c' θ' Sstar) ∧
      (IsSubmodularSharp V f k c θ Sstar → IsSubmodularSharp V f k c' θ' Sstar)

end Lemmata.GreedySharp

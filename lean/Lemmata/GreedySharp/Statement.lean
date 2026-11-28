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

/-- **Definition 2** (dynamic monotonic sharpness): monotonic sharpness with parameters
`(c_{|S|}, θ_{|S|})` that depend on the size of `S`, for all `S ⊆ V` with `|S| < k`. -/
def IsDynMonotonicSharp (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℕ → ℝ)
    (Sstar : Finset α) : Prop :=
  ∀ S ⊆ V, S.card < k →
    ((Sstar \ S).card / (k * c S.card) : ℝ) ^ (1 / θ S.card) * f Sstar ≤
      ∑ e ∈ Sstar \ S, marginal f S e

/-- **Definition 4** (dynamic submodular sharpness): submodular sharpness with parameters
`(c_{|S|}, θ_{|S|})`, for all `S ⊆ V` with `|S| < k` and `f(S) < f(S⋆)`. -/
def IsDynSubmodularSharp (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℕ → ℝ)
    (Sstar : Finset α) : Prop :=
  ∀ S ⊆ V, S.card < k → f S < f Sstar → ∃ e ∈ Sstar \ S,
    (f Sstar - f S) ^ (1 - θ S.card) * f Sstar ^ θ S.card / (k * c S.card) ≤ marginal f S e

end Defs

/-- The nested expression of Theorems 2 and 4: `G_0 = 1` and
`G_{j+1} = (G_j^{θ_j} - θ_j/(c_j k))^{1/θ_j}`, so that
`G_k = ((((1 - θ_0/(c_0 k))^{θ_1/θ_0} - θ_1/(c_1 k))^{θ_2/θ_1} - ⋯)`
`- θ_{k-1}/(c_{k-1} k))^{1/θ_{k-1}}`. -/
noncomputable def dynG (c θ : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (dynG c θ k j ^ θ j - θ j / (c j * k)) ^ (1 / θ j)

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

/-- **Theorem 2.** For a monotone submodular function with `f(∅) ≥ 0` that is dynamic
`(c, θ)`-monotonic sharp, `c_j ≥ 1` and `θ_j ∈ (0, 1]`, the greedy algorithm returns a set with
`f(S^g) ≥ (1 - G_k) f(S⋆)`. -/
def DynMonotonicSharpGreedy : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℕ → ℝ)
    (Sstar : Finset α) (S : ℕ → Finset α),
    Monotone f → IsSubmodular f → 0 ≤ f ∅ → 1 ≤ k → (∀ j, 1 ≤ c j) → (∀ j, 0 < θ j) →
    (∀ j, θ j ≤ 1) → IsOptimal V f k Sstar → IsDynMonotonicSharp V f k c θ Sstar →
    IsGreedyRun V f k S → (1 - dynG c θ k k) * f Sstar ≤ f (S k)

/-- **Theorem 4.** For a monotone function with `f(∅) ≥ 0` that is dynamic `(c, θ)`-submodular
sharp with respect to `S⋆ ⊆ V`, `c_j ≥ 1` and `θ_j ∈ (0, 1]`, the greedy algorithm returns a set
with `f(S^g) ≥ (1 - G_k) f(S⋆)`. -/
def DynSubmodularSharpGreedy : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℕ → ℝ)
    (Sstar : Finset α) (S : ℕ → Finset α),
    Monotone f → 0 ≤ f ∅ → 1 ≤ k → (∀ j, 1 ≤ c j) → (∀ j, 0 < θ j) → (∀ j, θ j ≤ 1) →
    IsDynSubmodularSharp V f k c θ Sstar → IsGreedyRun V f k S → Sstar ⊆ V →
      (1 - dynG c θ k k) * f Sstar ≤ f (S k)

/-- **Observation 1.** For constant parameters, `G_j = (1 - θ j/(c k))^{1/θ}`, so Theorems 2 and 4
recover Theorems 1 and 3. -/
def DynConstant : Prop :=
  ∀ (c θ : ℝ) (k : ℕ), 1 ≤ k → 1 ≤ c → 0 < θ → θ ≤ 1 → ∀ j ≤ k,
    dynG (fun _ => c) (fun _ => θ) k j = (1 - θ * j / (c * k)) ^ (1 / θ)

/-- **The guarantee as a function of the parameters.** For `c ≥ 1`, the guarantee
`1 - (1 - θ/c)^{1/θ}` is at least `1 - e^{-1/c}`, increases with `θ ∈ (0, 1]`, decreases with `c`,
equals `1/c` at `θ = 1`, and tends to `1 - e^{-1/c}` as `θ → 0`. -/
def GuaranteeProperties : Prop :=
  ∀ c : ℝ, 1 ≤ c →
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 → 1 - Real.exp (-(1 / c)) ≤ 1 - (1 - θ / c) ^ (1 / θ)) ∧
    (∀ θ θ' : ℝ, 0 < θ' → θ' ≤ θ → θ ≤ 1 →
      1 - (1 - θ' / c) ^ (1 / θ') ≤ 1 - (1 - θ / c) ^ (1 / θ)) ∧
    (∀ θ c' : ℝ, 0 < θ → θ ≤ 1 → c ≤ c' →
      1 - (1 - θ / c') ^ (1 / θ) ≤ 1 - (1 - θ / c) ^ (1 / θ)) ∧
    1 - (1 - 1 / c) ^ (1 / (1 : ℝ)) = 1 / c ∧
    Filter.Tendsto (fun θ : ℝ => 1 - (1 - θ / c) ^ (1 / θ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - Real.exp (-(1 / c))))

/-- **Proposition 2** (linear functions). A linear function `f(S) = ∑_{e ∈ S} w_e` is
`(c, θ)`-monotonic sharp with respect to `S⋆ ⊆ V` with `|S⋆| ≤ k` if and only if
`∑_{e ∈ T} w_e ≥ (|T|/(kc))^{1/θ} f(S⋆)` for every `T ⊆ S⋆`. -/
def LinearSharp : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (w : α → ℝ) (k : ℕ) (c θ : ℝ)
    (Sstar : Finset α), Sstar ⊆ V → Sstar.card ≤ k →
      (IsMonotonicSharp V (fun S => ∑ e ∈ S, w e) k c θ Sstar ↔
        ∀ T ⊆ Sstar, ((T.card : ℝ) / (k * c)) ^ (1 / θ) * ∑ e ∈ Sstar, w e ≤ ∑ e ∈ T, w e)

/-- **Lemma 1** (3), corrected. For a submodular function and `|V \ S⋆| ≥ k`, the inequality of
monotonic sharpness needs to be checked only for sets of size exactly `k`. -/
def SizeKSuffices : Prop :=
  ∀ {α : Type u} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℝ)
    (Sstar : Finset α), IsSubmodular f → Sstar ⊆ V → k ≤ (V \ Sstar).card →
    (∀ S ⊆ V, S.card = k → ((Sstar \ S).card / (k * c) : ℝ) ^ (1 / θ) * f Sstar ≤
      ∑ e ∈ Sstar \ S, marginal f S e) →
    IsMonotonicSharp V f k c θ Sstar

/-- **Lemma 1** (3) fails without room outside `S⋆`. For `V = {0, 1}`, `k = 2` and
`f(S) = min(|S|, 1)`, every set of size `2` satisfies the inequality of monotonic sharpness with
respect to the optimal solution `S⋆ = V`, for all parameters, but `f` is not `(c, θ)`-monotonic
sharp with respect to `S⋆` for any `c ≥ 1` and `θ > 0`. -/
def SizeKCounterexample : Prop :=
  IsOptimal Finset.univ (fun S : Finset (Fin 2) => min (S.card : ℝ) 1) 2 Finset.univ ∧
    Monotone (fun S : Finset (Fin 2) => min (S.card : ℝ) 1) ∧
    IsSubmodular (fun S : Finset (Fin 2) => min (S.card : ℝ) 1) ∧
    (∀ c θ : ℝ, 0 < θ → ∀ S : Finset (Fin 2), S.card = 2 →
      (((Finset.univ \ S).card : ℝ) / ((2 : ℕ) * c)) ^ (1 / θ) *
        min ((Finset.univ : Finset (Fin 2)).card : ℝ) 1 ≤
      ∑ e ∈ Finset.univ \ S, marginal (fun S : Finset (Fin 2) => min (S.card : ℝ) 1) S e) ∧
    ∀ c θ : ℝ, 1 ≤ c → 0 < θ →
      ¬ IsMonotonicSharp Finset.univ (fun S : Finset (Fin 2) => min (S.card : ℝ) 1) 2 c θ
        Finset.univ

/-- The sets of the coverage instance of Proposition 4 for `k = 2`: the points are `{1, 2}²`,
written `Fin 2 × Fin 2`, and the ground set `{A₁, B₁, B₂}` is `Fin 3`, with
`A₁ = {x : x₁ = 1}`, `B₁ = {x : x₂ = 1}` and `B₂ = {x : x₂ = 2}`. -/
def coverSet : Fin 3 → Finset (Fin 2 × Fin 2) :=
  ![Finset.univ.filter (fun x => x.1 = 0), Finset.univ.filter (fun x => x.2 = 0),
    Finset.univ.filter (fun x => x.2 = 1)]

/-- The coverage function `f(S) = |⋃_{U ∈ S} U|` of Proposition 4 for `k = 2`. -/
def coverFn (S : Finset (Fin 3)) : ℝ := ((S.biUnion coverSet).card : ℝ)

/-- **Proposition 4** fails for `k = 2`. The optimal solution `S⋆ = {B₁, B₂}` is unique, and if the
coverage function is `(c, θ)`-monotonic sharp with respect to it, then `c ≥ 2^θ`. So it is not
`(1, θ)`-monotonic sharp for any `θ > 0`, although Proposition 4 places `(1, 1/2)` in its sharpness
region. -/
def CoverageCounterexample : Prop :=
  IsOptimal Finset.univ coverFn 2 {1, 2} ∧
    (∀ S : Finset (Fin 3), S.card ≤ 2 → coverFn {1, 2} ≤ coverFn S → S = {1, 2}) ∧
    ∀ c θ : ℝ, 0 < c → 0 < θ → IsMonotonicSharp Finset.univ coverFn 2 c θ {1, 2} →
      (2 : ℝ) ^ θ ≤ c

end Lemmata.GreedySharp

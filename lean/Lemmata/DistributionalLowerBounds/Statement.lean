module

public import Lemmata.DistributionalLowerBounds.Proof.OriginalModelDefinitions
public import Lemmata.FrankWolfe.HilbertDefs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

/-!
# Paper-facing statements, without their proofs

The instances live in `ℝ^d` with the Euclidean norm, `d = 64(T + 1)`: the feasible sets
`S̃_π = α⁻¹ S_π` (`hardSet`), the common quadratic objective `f̃` (`hardObjective`) with its
minimizers `x⋆_π` (`hardMinimizer`), the linear minimization oracle of `S̃_π` (`hardLMO`), and the
paired oracle (`hardOracle`) that answers a query `(x, p)` with `f̃(x)`, `∇f̃(x)` and the answer of
the linear minimization oracle for `p`. The first three statements put the family into the
vocabulary of the shared entry Frank–Wolfe: the core: uniformly convex sets, smoothness, minimizers
and linear minimization oracles.

Methods are strategies acting on full query/answer histories (`FullFamilyStrategy`) with a stopping
rule; queries and outputs are vectors in coordinates, and `WithLp.toLp 2` makes them points of the
Euclidean space. The seed law is independent of the uniform permutation prior (the expectations
below are iterated product expectations). Final feasibility is pointwise on every instance and seed,
not merely almost surely. The gap of an output is its objective value minus the value at a
minimizer. The fixed-instance witnesses in the two conclusions need not coincide. In the stopping
statement, infinite call count is included in the tail and failures concern returned outputs only.
-/

namespace Lemmata.DistributionalLowerBounds

open MeasureTheory Proof Proof.DeterministicAdaptiveStrategy Lemmata.FrankWolfe
open scoped Gradient

section Instances

/-- The dimension `d = 64(T + 1)` of the instances for the budget `T`. -/
abbrev dim (T : ℕ) : ℕ := linearProofDimension T

/-- `ℝ^d` with the Euclidean norm. -/
abbrev Space (T : ℕ) : Type := EuclideanSpace ℝ (Fin (dim T))

/-- The feasible set `S̃_π = α⁻¹ S_π` of the instance `π`, where
`S_π = {x : ½‖x‖² + ∑ᵢ w_{π(i)} |xᵢ| ≤ C²}` with `C = (d² + d + 2)^{-1/2}` and `w_k = C √(2k)`. -/
def hardSet (T : ℕ) (alpha : ℝ) (π : Equiv.Perm (Fin (dim T))) : Set (Space T) :=
  scaledSet (weightedHardSet (hardC (dim T)) (permutedHardWeight (dim T) π)) alpha

/-- The diameter `D = 2C(2 - √2)/α` of the feasible sets. -/
noncomputable def hardDiam (T : ℕ) (alpha : ℝ) : ℝ :=
  2 * hardC (dim T) * (2 - Real.sqrt 2) / alpha

/-- The center `(M/α) 𝟏` of the objective, where `M = ρ w_d/(1 - ρ)` and `ρ` solves the boundary
equation of the family. -/
noncomputable def hardCenter (T : ℕ) (alpha : ℝ) : Space T :=
  WithLp.toLp 2 fun _ => objectiveCenter (hardRho T) (hardTopWeight (dim T)) / alpha

/-- The common objective `f̃(x) = (L/2) ‖x - (M/α) 𝟏‖²` of all instances. -/
noncomputable def hardObjective (T : ℕ) (L alpha : ℝ) (x : Space T) : ℝ :=
  L / 2 * ‖x - hardCenter T alpha‖ ^ 2

/-- The minimizer `x⋆_π` of `f̃` over `S̃_π`, with coordinates `ρ (w_d - w_{π(i)})/α`. -/
noncomputable def hardMinimizer (T : ℕ) (alpha : ℝ) (π : Equiv.Perm (Fin (dim T))) : Space T :=
  WithLp.toLp 2 (alpha⁻¹ • optimizerPoint (hardRho T) (hardTopWeight (dim T))
    (permutedHardWeight (dim T) π))

/-- The linear minimization oracle of `S̃_π`, which answers the direction `0` with `0`. -/
noncomputable def hardLMO (T : ℕ) (alpha : ℝ) (π : Equiv.Perm (Fin (dim T))) (p : Space T) :
    Space T :=
  WithLp.toLp 2 (alpha⁻¹ • concreteLMO (dim T) π (WithLp.ofLp p))

/-- The paired oracle of the instance `π`. A query `(x, p)` returns the value and the gradient of
`f̃` at `x` and the answer of the linear minimization oracle for `p`, in coordinates
(`HardOracle`). -/
noncomputable def hardOracle (T : ℕ) (L alpha : ℝ) :
    Equiv.Perm (Fin (dim T)) → PairedQuery (dim T) → PairedAnswer (dim T) :=
  scaledConcreteOracle (dim T) (hardRho T) L alpha

end Instances

/-- **The feasible sets** (Definition 2.1 and Lemmas 2.2 and 2.6 of the paper). For `α > 0`, every
`S̃_π` is compact, convex and `(α/2, 2)`-uniformly convex, which for convex sets is `α`-strong
convexity in the ball convention of the paper, and has diameter `D = 2C(2 - √2)/α`. -/
def HardSets : Prop :=
  ∀ (T : ℕ) (alpha : ℝ), 0 < alpha → ∀ π : Equiv.Perm (Fin (dim T)),
    IsCompact (hardSet T alpha π) ∧ Convex ℝ (hardSet T alpha π) ∧
      IsUniformlyConvexSet (hardSet T alpha π) (alpha / 2) 2 ∧
      Metric.diam (hardSet T alpha π) = hardDiam T alpha

/-- **The objective and its minimizers** (Lemmas 2.3 and 2.6 and Remark 2.4 of the paper). For
`L, α > 0`, the objective `f̃` is `L`-smooth and `L`-strongly convex, `x⋆_π` is its unique
minimizer over `S̃_π`, and the minimum value is the same for all instances. -/
def HardOptimum : Prop :=
  ∀ (T : ℕ) (L alpha : ℝ), 0 < L → 0 < alpha →
    IsSmooth (hardObjective T L alpha) L.toNNReal ∧
      StrongConvexOn Set.univ L (hardObjective T L alpha) ∧
      ∀ π π' : Equiv.Perm (Fin (dim T)),
        minimizers (hardSet T alpha π) (hardObjective T L alpha) = {hardMinimizer T alpha π} ∧
        hardObjective T L alpha (hardMinimizer T alpha π) =
          hardObjective T L alpha (hardMinimizer T alpha π')

/-- **The oracle** (Section 2.1 of the paper). For `α > 0`, `hardLMO T α π` is a linear
minimization oracle of `S̃_π`, with the answer `0` for the direction `0`, and the paired oracle
answers a query `(x, p)` with `f̃(x)`, `∇f̃(x)` and `hardLMO T α π p`. -/
def HardOracle : Prop :=
  ∀ (T : ℕ) (L alpha : ℝ), 0 < alpha → ∀ π : Equiv.Perm (Fin (dim T)),
    Hilbert.IsLinearMinimizationOracle (hardSet T alpha π) (hardLMO T alpha π) ∧
      hardLMO T alpha π 0 = 0 ∧
      ∀ q : PairedQuery (dim T), hardOracle T L alpha π q =
        (hardObjective T L alpha (WithLp.toLp 2 q.1),
          WithLp.ofLp (∇ (hardObjective T L alpha) (WithLp.toLp 2 q.1)),
          WithLp.ofLp (hardLMO T alpha π (WithLp.toLp 2 q.2)))

/-- **Theorems 2.7 and 2.9 of the paper**, expected error and same-threshold probability for at
most `T` actual paired calls, in the original full-history oracle model. For every method whose
returned outputs are feasible on every instance and seed, and every choice of minimizers `x⋆_π`,
the gap `f̃(x) - f̃(x⋆_π)` of the returned point `x` is at least `b_T = c L D²/(T + 1)²` in
expectation over the uniform prior and the seed, and with probability at least `3/4`. -/
def MainBounds : Prop :=
  ∀ {Seed : Type} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]
    (T : ℕ) (L alpha : ℝ), 0 < L → 0 < alpha →
    ∀ (s : Seed → FullFamilyStrategy (dim T))
      (r : Seed → StopRule (PairedQuery (dim T) × PairedAnswer (dim T))),
      MeasurableStoppingStrategy s r T →
      (∀ seed π, (s seed).callCount (r seed) (recordedOracle (hardOracle T L alpha)) π ≤
        (T : WithTop ℕ)) →
      (∀ seed π, WithLp.toLp 2 ((s seed).stoppedRun (r seed)
        (recordedOracle (hardOracle T L alpha)) π) ∈ hardSet T alpha π) →
    ∀ xStar : Equiv.Perm (Fin (dim T)) → Space T,
      (∀ π, xStar π ∈ minimizers (hardSet T alpha π) (hardObjective T L alpha)) →
    let P := FinitePMF.uniform (Equiv.Perm (Fin (dim T)))
    let gap := fun seed π => hardObjective T L alpha (WithLp.toLp 2 ((s seed).stoppedRun (r seed)
      (recordedOracle (hardOracle T L alpha)) π)) - hardObjective T L alpha (xStar π)
    let b := sharpConstant * L * hardDiam T alpha ^ 2 / (T + 1 : ℝ) ^ 2
    b ≤ P.expect (fun π => ∫ seed, gap seed π ∂μ) ∧
      (3 : ℝ) / 4 ≤ P.expect (fun π => μ.real {seed | b ≤ gap seed π})

/-- **Hard fixed instances**, the fixed-instance conclusions of Theorems 2.7 and 2.9: in the
setting of `MainBounds`, there is an instance for the expected gap and a (possibly different)
instance for the same-threshold probability. Neither depends on the realized seed. -/
def FixedInstanceBounds : Prop :=
  ∀ {Seed : Type} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]
    (T : ℕ) (L alpha : ℝ), 0 < L → 0 < alpha →
    ∀ (s : Seed → FullFamilyStrategy (dim T))
      (r : Seed → StopRule (PairedQuery (dim T) × PairedAnswer (dim T))),
      MeasurableStoppingStrategy s r T →
      (∀ seed π, (s seed).callCount (r seed) (recordedOracle (hardOracle T L alpha)) π ≤
        (T : WithTop ℕ)) →
      (∀ seed π, WithLp.toLp 2 ((s seed).stoppedRun (r seed)
        (recordedOracle (hardOracle T L alpha)) π) ∈ hardSet T alpha π) →
    ∀ xStar : Equiv.Perm (Fin (dim T)) → Space T,
      (∀ π, xStar π ∈ minimizers (hardSet T alpha π) (hardObjective T L alpha)) →
    let gap := fun seed π => hardObjective T L alpha (WithLp.toLp 2 ((s seed).stoppedRun (r seed)
      (recordedOracle (hardOracle T L alpha)) π)) - hardObjective T L alpha (xStar π)
    let b := sharpConstant * L * hardDiam T alpha ^ 2 / (T + 1 : ℝ) ^ 2
    (∃ π, b ≤ ∫ seed, gap seed π ∂μ) ∧ (∃ π, (3 : ℝ) / 4 ≤ μ.real {seed | b ≤ gap seed π})

/-- **Corollary 2.10 of the paper**, the first-return stopping-time tail, permitting
nontermination. For a method without a call cap, measurable at every finite horizon, whose returned
outputs are feasible: if for every instance the probability to return with gap at least `b_T` is at
most `η`, then for some instance more than `T` calls are needed with probability at least
`3/4 - η`. -/
def StoppingTailBound : Prop :=
  ∀ {Seed : Type} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]
    (T : ℕ) (L alpha : ℝ), 0 < L → 0 < alpha →
    ∀ (s : Seed → FullFamilyStrategy (dim T))
      (r : Seed → StopRule (PairedQuery (dim T) × PairedAnswer (dim T))),
      (∀ n, MeasurableStoppingStrategy s r n) →
      (∀ seed π, WithLp.toLp 2 ((s seed).stoppedRun (r seed)
        (recordedOracle (hardOracle T L alpha)) π) ∈ hardSet T alpha π) →
    ∀ xStar : Equiv.Perm (Fin (dim T)) → Space T,
      (∀ π, xStar π ∈ minimizers (hardSet T alpha π) (hardObjective T L alpha)) →
    ∀ eta : ℝ,
    let gap := fun seed π => hardObjective T L alpha (WithLp.toLp 2 ((s seed).stoppedRun (r seed)
      (recordedOracle (hardOracle T L alpha)) π)) - hardObjective T L alpha (xStar π)
    let b := sharpConstant * L * hardDiam T alpha ^ 2 / (T + 1 : ℝ) ^ 2
    (∀ π, μ.real {seed | (s seed).callCount (r seed) (recordedOracle (hardOracle T L alpha)) π < ⊤ ∧
      b ≤ gap seed π} ≤ eta) →
    ∃ π, (3 : ℝ) / 4 - eta ≤ μ.real {seed | (T : WithTop ℕ) < (s seed).callCount (r seed)
      (recordedOracle (hardOracle T L alpha)) π}

/-- **Frank–Wolfe is a method of the model.** Let `Γ_t(x, v) ∈ [0, 1]` be a step-size rule that is
measurable in `(x, v)` for every `t`, as the open-loop rule `2/(t + 2)`, short steps or exact line
search for `f̃` are. Frank–Wolfe started at `0`, with `v_t` the answer of the linear minimization
oracle for `∇f̃(x_t)` and `x_{t+1} = x_t + Γ_t(x_t, v_t)(v_t - x_t)`, makes a Frank–Wolfe run on
every instance (`IsFWRun` of the core), and on some instance its iterate after `T` steps has gap at
least `b_T`. -/
def FrankWolfeLowerBound : Prop :=
  ∀ (T : ℕ) (L alpha : ℝ), 0 < L → 0 < alpha →
    ∀ Γ : ℕ → Space T → Space T → ℝ, (∀ t, Measurable fun z : Space T × Space T => Γ t z.1 z.2) →
      (∀ t x v, Γ t x v ∈ Set.Icc (0 : ℝ) 1) →
    ∀ x v : Equiv.Perm (Fin (dim T)) → ℕ → Space T, (∀ π, x π 0 = 0) →
      (∀ π t, v π t = hardLMO T alpha π (∇ (hardObjective T L alpha) (x π t))) →
      (∀ π t, x π (t + 1) = x π t + Γ t (x π t) (v π t) • (v π t - x π t)) →
      (∀ π, IsFWRun (hardSet T alpha π) (fderiv ℝ (hardObjective T L alpha)) (x π) (v π)
        (fun t => Γ t (x π t) (v π t))) ∧
      ∀ xStar : Equiv.Perm (Fin (dim T)) → Space T,
        (∀ π, xStar π ∈ minimizers (hardSet T alpha π) (hardObjective T L alpha)) →
        ∃ π, sharpConstant * L * hardDiam T alpha ^ 2 / (T + 1 : ℝ) ^ 2 ≤
          hardObjective T L alpha (x π T) - hardObjective T L alpha (xStar π)

end Lemmata.DistributionalLowerBounds

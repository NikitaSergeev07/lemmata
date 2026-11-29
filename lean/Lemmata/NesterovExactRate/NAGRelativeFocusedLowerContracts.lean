module

public import Lemmata.NesterovExactRate.NAGRelativeFocusedLowerData

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Fifteen UNPROVED producer statements. Each declaration has type exactly Prop.
No inhabitant of any statement is asserted here. Ordinary modular premises below
have the project producers recorded in the accompanying lower report, never a
classical-field discharge. Data definitions are in FocusedLowerData. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Classical
namespace NAGRelative.FocusedLower

/-- D04-H: finite Gram realization, all samples, exact interpolant and free-history updates.
Producer: NAGRelative.finite_history_interpolation_bridge. -/
def FiniteHistoryInterpolation : Prop :=
  ∀ s q : ℝ, 1 < s → 0 < q → q < 1 →
  ∀ ν : ProbabilityMeasure Angle, ∀ φ : ℝ, allLags s q ν φ → ∀ T : ℕ,
  ∃ V : HistoryVectors T, ∃ F : Space (2 * T + 2) → ℝ,
    HistoryGram s q ν V ∧ ObjectiveAtOrigin s F ∧
    (∀ i : Option (Fin T), Matches F (finiteSample s q φ V i)) ∧
    (∀ i j : Option (Fin T), residual s (finiteSample s q φ V i)
      (finiteSample s q φ V j) ≤ 0) ∧
    (∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ i : Option (Fin T),
      ‖dualSlope s (finiteSample s q φ V i)‖ ≤ R ∧
      dualIntercept s (finiteSample s q φ V i) ≤ C) ∧
    (∀ k : Fin T,
      (historySample s q φ V k).y =
        historyX s V ⟨k.val + 1, by omega⟩ + beta (s ^ 2) •
          (historyX s V ⟨k.val + 1, by omega⟩ - historyX s V ⟨k.val, by omega⟩) ∧
      historyX s V ⟨k.val + 2, by omega⟩ =
        (historySample s q φ V k).y - (1 / s ^ 2) •
          gradient F (historySample s q φ V k).y) ∧
    (∀ k : Fin (T + 2), ‖historyX s V k‖ ^ 2 =
      (iterateFactor s) ^ 2 * q ^ ((k.val : ℤ) - 2))

/-- D04-H: the same V and F, with a constant fixed before T,V,F, and all terminal norms.
HistoryGram and ObjectiveAtOrigin are outputs of FiniteHistoryInterpolation. -/
def FiniteHistoryUniformInitialEnergy : Prop :=
  ∀ s q : ℝ, 1 < s → 0 < q → q < 1 →
    0 ≤ initialEnergyCap s q ∧
    ∀ T : ℕ, ∀ ν : ProbabilityMeasure Angle, ∀ V : HistoryVectors T,
    HistoryGram s q ν V → ∀ F : Space (2 * T + 2) → ℝ, ObjectiveAtOrigin s F →
      historyEnergy s V F ⟨0, by omega⟩ ≤ initialEnergyCap s q ∧
      (iterateFactor s) ^ 2 * q ^ ((T : ℤ) - 1) / 2 ≤
        historyEnergy s V F ⟨T, by omega⟩

/-- D04-N, only on a compact strict-gap q interval; not at q=qZero. -/
def NormalizedCycleCommonStrip : Prop :=
  ∀ s lo hi : ℝ, 1 < s → qZero s < lo → lo < hi → hi < 1 →
    ∃ δ d0 M : ℝ, CycleBounds s lo hi δ d0 M ∧
      IsOpen (strip (δ / 2)) ∧ IsConnected (strip (δ / 2)) ∧
      ∀ θ : Angle, (θ.val : ℂ) ∈ strip (δ / 2)

/-- The identical δ and normalized family, including the derivative of the normalizer. -/
def NormalizedCycleUniformQDerivative : Prop :=
  ∀ s lo hi δ d0 M : ℝ, 1 < s → qZero s < lo → lo < hi → hi < 1 →
    CycleBounds s lo hi δ d0 M → ∃ L : ℝ, QControl s lo hi δ L

/-- D03 supplies separators; D04-N and P-HOLO supply their common-domain extraction.
The output relation fixes the same convex coefficients at q_n and at qStar. -/
def NormalizedSeparatorNonzeroLimit : Prop :=
  ∀ s lo hi δ d0 M L : ℝ, 1 < s → qZero s < lo → lo < qStar s →
    qStar s < hi → hi < 1 → CycleBounds s lo hi δ d0 M → QControl s lo hi δ L →
    (∀ n, qStar s < trialQ s hi n ∧ trialQ s hi n ∈ Set.Icc lo hi) ∧
    Tendsto (trialQ s hi) atTop (nhds (qStar s)) ∧
    ∃ W : ℕ → CycleMixture, ∃ sub : ℕ → ℕ, ∃ Φ : ℂ → ℂ,
      SeparatorLimit s hi δ W sub Φ

/-- The measure and limiting sequence are universally fixed, not re-chosen.
allLags is produced by variational_optimum_attained; SeparatorLimit by the preceding producer. -/
def OptimalSupportContact : Prop :=
  ∀ s lo hi δ d0 M : ℝ, 1 < s → qZero s < lo → lo < qStar s →
    qStar s < hi → hi < 1 → CycleBounds s lo hi δ d0 M →
    ∀ ν : ProbabilityMeasure Angle, ∀ φ : ℝ, allLags s (qStar s) ν φ →
    ∀ W : ℕ → CycleMixture, ∀ sub : ℕ → ℕ, ∀ Φ : ℂ → ℂ,
      SeparatorLimit s hi δ W sub Φ →
      Integrable (fun θ : Angle ↦ (Φ (θ.val : ℂ)).re) (ν : Measure Angle) ∧
      (∫ θ : Angle, (Φ (θ.val : ℂ)).re ∂(ν : Measure Angle)) = 0 ∧
      (ν : Measure Angle).support ⊆ {θ : Angle | Φ (θ.val : ℂ) = 0} ∧
      ∀ᵐ θ ∂(ν : Measure Angle), Φ (θ.val : ℂ) = 0

/-- D05: finite concentration -> positive atoms, followed by explicit real-block identities
for EVERY such atomization. The finite-concentration premise is a D04-F output. -/
def SpectralRealBlocks : Prop :=
  ∀ s q : ℝ, 1 < s → 0 < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
    (∀ N : ℕ, ∀ θ : Fin N → Angle, (∀ᵐ x ∂(ν : Measure Angle), x ∈ Set.range θ) →
      ∃ A : Atoms, AtomicData ν A) ∧
    (∀ A : Atoms, AtomicData ν A →
      1 ≤ modeDimension A ∧
      (∀ v w : Fin A.count → ℂ, BoundaryReal A v → BoundaryReal A w →
        inner ℝ (pack A v) (pack A w) = ∑ j, (star (v j) * w j).re) ∧
      (∀ t : ℤ, BoundaryReal A (complexR q A t) ∧
        BoundaryReal A (complexSigma s q A t) ∧ ‖tailR q A t‖ ^ 2 = q ^ t) ∧
      (∀ i j : ℤ, inner ℝ (tailR q A i) (tailSigma s q A j) =
        ∫ θ, (star (z q θ ^ i) * nagIterateCoefficient (s : ℂ) (z q θ) *
          z q θ ^ j).re ∂(ν : Measure Angle)))

/-- Exact recurrence/dual coordinates; no interpolant or actual-trajectory premise. -/
def SpectralTailNAGIdentities : Prop :=
  ∀ s q φ : ℝ, 1 < s → 0 < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
  ∀ A : Atoms, AtomicData ν A → beta (s ^ 2) = momentum s ∧
    ∀ t : ℤ,
      (tailSample s q φ A t).y = tailX s q A t + momentum s •
        (tailX s q A t - tailX s q A (t - 1)) ∧
      tailX s q A (t + 1) = (tailSample s q φ A t).y -
        (1 / s ^ 2) • (tailSample s q φ A t).g ∧
      ‖tailX s q A (t + 1)‖ ^ 2 = (iterateFactor s) ^ 2 * q ^ t ∧
      dualPoint (tailSample s q φ A t) = tailSigma s q A t ∧
      dualSlope s (tailSample s q φ A t) = tailR q A t ∧
      dualValue s (tailSample s q φ A t) = q ^ t * φ

/-- Both ordered lag orientations and all origin pairs are conclusions. -/
def SpectralAllPairResiduals : Prop :=
  ∀ s q φ : ℝ, 1 < s → 0 < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
  allLags s q ν φ → ∀ A : Atoms, AtomicData ν A →
    ∀ i j : ℕ, residual s (tailSamples s q φ A i) (tailSamples s q φ A j) ≤ 0

/-- Exact two dual-data bounds of countableSmoothStronglyConvexInterpolate;
the additional geometric envelope is used to control both prefix residuals. -/
def SpectralDualBounds : Prop :=
  ∀ s q φ : ℝ, 1 < s → 0 < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
  allLags s q ν φ → ∀ A : Atoms, AtomicData ν A →
    (∀ i : ℕ, ‖dualSlope s (tailSamples s q φ A i)‖ ≤ 1 ∧
      dualIntercept s (tailSamples s q φ A i) ≤ 0) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t →
      ‖(tailSample s q φ A t).y‖ + ‖(tailSample s q φ A t).g‖ ≤ K * Real.sqrt q ^ t ∧
      |(tailSample s q φ A t).value| ≤ K * q ^ t

/-- Deterministic faster buffer: weak u1=a, strict later query margin, both residual
orientations including the origin, and a genuine geometric envelope. -/
def BufferQueryUniformMargin : Prop :=
  ∀ s : ℝ, 1 < s →
    0 < bufferA s ∧ bufferA s < 1 - 1 / s ^ 2 ∧
    bufferA s < 4 * momentum s / (1 + momentum s) ^ 2 ∧
    bufferA s < 1 / (1 + 2 * momentum s) ∧
    1 < bufferCurvature s ∧ bufferCurvature s < s ^ 2 ∧
    0 < bufferA s * momentum s ∧ bufferA s * momentum s < qZero s ∧
    bufferState s 0 = (1, 1) ∧ bufferU s 1 = bufferA s ∧
    0 < bufferDelta s ∧ 0 < bufferMargin s ∧
    (∀ n : ℕ, 1 ≤ n → |bufferU s n| ≤ bufferA s ∧ |bufferY s n| ≤ bufferMax s) ∧
    (∀ v w : ℝ, residual s (scalarSample s v) (scalarSample s w) =
      bufferChi s * (v - w) ^ 2) ∧
    (∀ i : ℕ, bufferDelta s ≤ |1 - bufferTailQuery s i| ∧
      residual s (scalarSample s 1) (scalarSample s (bufferTailQuery s i)) ≤ -bufferMargin s ∧
      residual s (scalarSample s (bufferTailQuery s i)) (scalarSample s 1) ≤ -bufferMargin s) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |bufferU s n| + |bufferY s n| ≤ C * Real.sqrt (bufferA s * momentum s) ^ n

/-- One fixed prefix, one common upper bound for forward/reverse comparisons,
including the origin (i=0). This does not assume interpolation of the prefix. -/
def PrefixBothResidualsBounded : Prop :=
  ∀ s q φ : ℝ, 1 < s → 0 < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
  allLags s q ν φ → ∀ A : Atoms, AtomicData ν A →
    (prefixSample s q A).y - (1 / s ^ 2) • (prefixSample s q A).g = tailX s q A 1 ∧
    (tailSample s q φ A 1).y = (1 + momentum s) • tailX s q A 1 -
      momentum s • prefixX s q A ∧
    ∃ B : ℝ, PrefixBound s q φ A B

/-- D06: same B, deterministic positive scale, all ordered combined inequalities,
combined dual bounds, and one objective for the entire countable sample list. -/
def SpliceCountableInterpolant : Prop :=
  ∀ s q φ : ℝ, 1 < s → qZero s < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
  allLags s q ν φ → ∀ A : Atoms, AtomicData ν A →
  ∀ B : ℝ, PrefixBound s q φ A B →
    0 < spliceScale s B ∧ (spliceScale s B) ^ 2 * B < bufferMargin s ∧
    spliceX s q B A 0 ≠ 0 ∧
    (∀ i j : ℕ, residual s (spliceSamples s q φ B A i) (spliceSamples s q φ B A j) ≤ 0) ∧
    (∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ i : ℕ,
      ‖dualSlope s (spliceSamples s q φ B A i)‖ ≤ R ∧
      dualIntercept s (spliceSamples s q φ B A i) ≤ C) ∧
    ∃ F : Space (modeDimension A + 1) → ℝ, Interpolates s (spliceSamples s q φ B A) F

/-- Universal over the interpolant already chosen above, with its actual gradient.
No trajectory is hidden inside Interpolates. -/
def SpliceIsActualTrajectory : Prop :=
  ∀ s q φ : ℝ, 1 < s → qZero s < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
  allLags s q ν φ → ∀ A : Atoms, AtomicData ν A →
  ∀ B : ℝ, PrefixBound s q φ A B →
  ∀ F : Space (modeDimension A + 1) → ℝ,
  ∀ hF : Interpolates s (spliceSamples s q φ B A) F,
  ∀ hX : spliceX s q B A 0 ≠ 0,
    let a := spliceInstance s q φ B A F hF hX
    (∀ n : ℕ, iterate a n = spliceX s q B A n) ∧
    (∀ n : ℕ, (state a n).2 + beta (s ^ 2) • ((state a n).2 - (state a n).1) =
      (spliceSamples s q φ B A (n + 1)).y)

/-- Same fixed objective, same positive scale and actual standard-start trajectory.
The last premise is produced by SpliceIsActualTrajectory, not a final lower-rate premise. -/
def SplicePersistentLimsup : Prop :=
  ∀ s q φ : ℝ, 1 < s → qZero s < q → q < 1 → ∀ ν : ProbabilityMeasure Angle,
  allLags s q ν φ → ∀ A : Atoms, AtomicData ν A →
  ∀ B : ℝ, PrefixBound s q φ A B →
  ∀ F : Space (modeDimension A + 1) → ℝ,
  ∀ hF : Interpolates s (spliceSamples s q φ B A) F,
  ∀ hX : spliceX s q B A 0 ≠ 0,
    let a := spliceInstance s q φ B A F hF hX
    (∀ n : ℕ, iterate a n = spliceX s q B A n) →
      (∀ n : ℕ, 1 ≤ n → ‖iterate a n‖ ^ 2 = bufferU s n ^ 2 +
        spliceScale s B ^ 2 * iterateFactor s ^ 2 * q ^ ((n : ℤ) - 1)) ∧
      persistentRate a = ENNReal.ofReal q

end NAGRelative.FocusedLower

end

end Lemmata.NesterovExactRate

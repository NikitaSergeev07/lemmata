module

public import Lemmata.NesterovExactRate.NAGRelativeCycleSlice

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Concrete data for the focused lower contracts. No theorem-producing fields.
All predicates below are transparent project relations, not external inputs.
The fifteen future producers are statements only; see contracts.json and the report. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Classical
namespace NAGRelative.FocusedLower

abbrev momentum (s : ℝ) : ℝ := (s - 1) / (s + 1)
def iterateFactor (s : ℝ) : ℝ := (s ^ 2 - 1) / s ^ 2

structure Sample (d : ℕ) where
  y : Space d
  g : Space d
  value : ℝ

def origin (d : ℕ) : Sample d := ⟨0, 0, 0⟩
def residual (s : ℝ) {d : ℕ} (a b : Sample d) : ℝ :=
  scInterpolationResidual 1 (s ^ 2) a.y a.g a.value b.y b.g b.value

def dualPoint {d : ℕ} (a : Sample d) : Space d := a.g - a.y
def dualSlope (s : ℝ) {d : ℕ} (a : Sample d) : Space d :=
  a.y - (1 / (s ^ 2 - 1)) • dualPoint a
def dualValue (s : ℝ) {d : ℕ} (a : Sample d) : ℝ :=
  inner ℝ (dualPoint a) a.y - (a.value - ‖a.y‖ ^ 2 / 2) -
    ‖dualPoint a‖ ^ 2 / (2 * (s ^ 2 - 1))
def dualIntercept (s : ℝ) {d : ℕ} (a : Sample d) : ℝ :=
  dualValue s a - inner ℝ (dualSlope s a) (dualPoint a)

def ObjectiveAtOrigin (s : ℝ) {d : ℕ} (F : Space d → ℝ) : Prop :=
  Differentiable ℝ F ∧ StrongConvexOn Set.univ 1 F ∧
  LipschitzWith (s ^ 2).toNNReal (gradient F) ∧
  F 0 = 0 ∧ gradient F 0 = 0 ∧ IsMinOn F Set.univ 0

def Matches {d : ℕ} (F : Space d → ℝ) (a : Sample d) : Prop :=
  F a.y = a.value ∧ gradient F a.y = a.g

def Interpolates (s : ℝ) {d : ℕ} (S : ℕ → Sample d) (F : Space d → ℝ) : Prop :=
  ObjectiveAtOrigin s F ∧ ∀ i, Matches F (S i)

/- Finite histories use all r indices -2,...,T-1, not truncated Nat subtraction. -/
abbrev HistoryLabel (T : ℕ) := Fin (T + 2) ⊕ Fin T
abbrev HistoryVectors (T : ℕ) := HistoryLabel T → Space (2 * T + 2)
def historySymbol (s q : ℝ) {T : ℕ} (i : HistoryLabel T) (θ : Angle) : ℂ :=
  match i with
  | .inl k => z q θ ^ ((k.val : ℤ) - 2)
  | .inr k => nagIterateCoefficient (s : ℂ) (z q θ) * z q θ ^ k.val

def HistoryGram (s q : ℝ) (ν : ProbabilityMeasure Angle) {T : ℕ}
    (V : HistoryVectors T) : Prop :=
  ∀ i j, inner ℝ (V i) (V j) =
    ∫ θ, (star (historySymbol s q i θ) * historySymbol s q j θ).re ∂(ν : Measure Angle)

def historyX (s : ℝ) {T : ℕ} (V : HistoryVectors T) (k : Fin (T + 2)) :
    Space (2 * T + 2) := iterateFactor s • V (.inl k)

def historySample (s q φ : ℝ) {T : ℕ} (V : HistoryVectors T) (k : Fin T) :
    Sample (2 * T + 2) :=
  let r := V (.inl ⟨k.val + 2, by omega⟩)
  let σ := V (.inr k)
  let y := r + (1 / (s ^ 2 - 1)) • σ
  ⟨y, y + σ, inner ℝ σ y - q ^ k.val * φ -
    ‖σ‖ ^ 2 / (2 * (s ^ 2 - 1)) + ‖y‖ ^ 2 / 2⟩

def finiteSample (s q φ : ℝ) {T : ℕ} (V : HistoryVectors T) :
    Option (Fin T) → Sample (2 * T + 2)
  | none => origin _
  | some k => historySample s q φ V k

def historyEnergy (s : ℝ) {T : ℕ} (V : HistoryVectors T)
    (F : Space (2 * T + 2) → ℝ) (k : Fin (T + 1)) : ℝ :=
  let prev := historyX s V ⟨k.val, by omega⟩
  let curr := historyX s V ⟨k.val + 1, by omega⟩
  F curr - F 0 + ‖s • curr - (s - 1) • prev‖ ^ 2 / 2

def initialEnergyCap (s q : ℝ) : ℝ :=
  s ^ 2 * (iterateFactor s) ^ 2 / (2 * q) +
    (s * iterateFactor s / Real.sqrt q + (s - 1) * iterateFactor s / q) ^ 2 / 2

/- Analytic data contain raw finite cycles and coefficients, never analytic proofs. -/
def SimpleAtZero (γ : Cycle) : Prop :=
  1 ≤ γ.1 ∧ Function.Injective γ.2 ∧ ∃ k, γ.2 k = 0

def phaseZ (q : ℝ) (ζ : ℂ) : ℂ := (Real.sqrt q : ℂ) * Complex.exp (Complex.I * ζ)
def cycleA (q : ℝ) (γ : Cycle) (ζ : ℂ) : ℂ :=
  ∑ k : Fin (γ.1 + 1), phaseZ q ζ ^ (γ.2 k) *
    (phaseZ q (-ζ) ^ (γ.2 (k + 1)) - phaseZ q (-ζ) ^ (γ.2 k))
def complexCycle (s q : ℝ) (γ : Cycle) (ζ : ℂ) : ℂ :=
  -(nagIterateCoefficient (s : ℂ) (phaseZ q (-ζ)) * cycleA q γ ζ +
    nagIterateCoefficient (s : ℂ) (phaseZ q ζ) * cycleA q γ (-ζ)) / 2

def normalizer (s q : ℝ) (γ : Cycle) : ℝ := -(complexCycle s q γ 0).re
def normalizedCycle (s q : ℝ) (γ : Cycle) (ζ : ℂ) : ℂ :=
  complexCycle s q γ ζ / (normalizer s q γ : ℂ)
def strip (δ : ℝ) : Set ℂ := {ζ | |ζ.im| < δ}
def StripGeometry (s lo hi δ : ℝ) : Prop :=
  0 < δ ∧ 1 - 1 / s < Real.sqrt lo * Real.exp (-δ) ∧
    Real.sqrt hi * Real.exp δ < 1

/-- Produced by normalized_cycle_common_strip, not assumed by a classical interface. -/
def CycleBounds (s lo hi δ d0 M : ℝ) : Prop :=
  StripGeometry s lo hi δ ∧ 0 < d0 ∧ 0 ≤ M ∧
  ∀ q ∈ Set.Icc lo hi, ∀ γ : Cycle, SimpleAtZero γ →
    d0 ≤ normalizer s q γ ∧
    ‖nagIterateCoefficient (s : ℂ) (Real.sqrt q : ℂ)‖ * (1 - Real.sqrt q) ^ 2 ≤
      normalizer s q γ ∧
    normalizedCycle s q γ 0 = -1 ∧
    DifferentiableOn ℂ (normalizedCycle s q γ) (strip δ) ∧
    (∀ ζ ∈ strip δ, ‖normalizedCycle s q γ ζ‖ ≤ M) ∧
    (∀ θ : Angle, complexCycle s q γ (θ.val : ℂ) =
      (cycleCost s q γ.1 γ.2 θ : ℂ))

/-- The first real q derivative, including the normalizer, on the same smaller strip. -/
def QControl (s lo hi δ L : ℝ) : Prop :=
  0 ≤ L ∧
  (∀ q ∈ Set.Icc lo hi, ∀ γ : Cycle, SimpleAtZero γ → ∀ ζ ∈ strip (δ / 2),
    ∃ D : ℂ, HasDerivAt (fun p : ℝ ↦ normalizedCycle s p γ ζ) D q ∧ ‖D‖ ≤ L) ∧
  (∀ q ∈ Set.Icc lo hi, ∀ p ∈ Set.Icc lo hi, ∀ γ : Cycle, SimpleAtZero γ →
    ∀ ζ ∈ strip (δ / 2),
      ‖normalizedCycle s q γ ζ - normalizedCycle s p γ ζ‖ ≤ L * |q - p|)

structure CycleMixture where
  count : ℕ
  cycles : Fin count → Cycle
  weight : Fin count → ℝ

def ConvexCycles (W : CycleMixture) : Prop :=
  (∀ j, SimpleAtZero (W.cycles j)) ∧ (∀ j, 0 ≤ W.weight j) ∧ ∑ j, W.weight j = 1

def mixture (s q : ℝ) (W : CycleMixture) (ζ : ℂ) : ℂ :=
  ∑ j, (W.weight j : ℂ) * normalizedCycle s q (W.cycles j) ζ

def trialQ (s hi : ℝ) (n : ℕ) : ℝ := qStar s + (hi - qStar s) / (n + 2)

/-- Explicit output relation of normalized_separator_nonzero_limit. -/
def SeparatorLimit (s hi δ : ℝ) (W : ℕ → CycleMixture) (sub : ℕ → ℕ)
    (Φ : ℂ → ℂ) : Prop :=
  (∀ n, ConvexCycles (W n)) ∧
  (∀ n, ∀ θ : Angle, (mixture s (trialQ s hi n) (W n) (θ.val : ℂ)).re < 0) ∧
  StrictMono sub ∧ DifferentiableOn ℂ Φ (strip (δ / 2)) ∧
  TendstoLocallyUniformlyOn
    (fun n ζ ↦ mixture s (qStar s) (W (sub n)) ζ) Φ atTop (strip (δ / 2)) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : Angle,
    ‖mixture s (qStar s) (W (sub n)) (θ.val : ℂ) - Φ (θ.val : ℂ)‖ < ε) ∧
  Φ 0 = -1 ∧ (∀ θ : Angle, (Φ (θ.val : ℂ)).im = 0 ∧ (Φ (θ.val : ℂ)).re ≤ 0)

/- Real scalar/planar modes. Boundary angles get exactly one real coordinate. -/
structure Atoms where
  count : ℕ
  angle : Fin count → Angle
  weight : Fin count → ℝ

def AtomicData (ν : ProbabilityMeasure Angle) (A : Atoms) : Prop :=
  (∀ j, 0 < A.weight j) ∧ ∑ j, A.weight j = 1 ∧
  (ν : Measure Angle) = ∑ j, ENNReal.ofReal (A.weight j) • Measure.dirac (A.angle j)

def width (θ : Angle) : ℕ := if θ.val = 0 ∨ θ.val = Real.pi then 1 else 2
abbrev ModeIndex (A : Atoms) := Σ j : Fin A.count, Fin (width (A.angle j))
abbrev modeDimension (A : Atoms) := Fintype.card (ModeIndex A)

def pack (A : Atoms) (v : Fin A.count → ℂ) : Space (modeDimension A) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (ModeIndex A))
    (WithLp.toLp 2 (fun k : ModeIndex A ↦ if k.2.val = 0 then (v k.1).re else (v k.1).im))

def BoundaryReal (A : Atoms) (v : Fin A.count → ℂ) : Prop :=
  ∀ j, width (A.angle j) = 1 → (v j).im = 0

def complexR (q : ℝ) (A : Atoms) (t : ℤ) (j : Fin A.count) : ℂ :=
  (Real.sqrt (A.weight j) : ℂ) * z q (A.angle j) ^ t
def complexSigma (s q : ℝ) (A : Atoms) (t : ℤ) (j : Fin A.count) : ℂ :=
  nagIterateCoefficient (s : ℂ) (z q (A.angle j)) * complexR q A t j

def tailR (q : ℝ) (A : Atoms) (t : ℤ) : Space (modeDimension A) := pack A (complexR q A t)
def tailSigma (s q : ℝ) (A : Atoms) (t : ℤ) : Space (modeDimension A) :=
  pack A (complexSigma s q A t)
def tailX (s q : ℝ) (A : Atoms) (t : ℤ) : Space (modeDimension A) :=
  iterateFactor s • tailR q A (t - 1)
def tailSample (s q φ : ℝ) (A : Atoms) (t : ℤ) : Sample (modeDimension A) :=
  let σ := tailSigma s q A t
  let y := tailR q A t + (1 / (s ^ 2 - 1)) • σ
  ⟨y, y + σ, inner ℝ σ y - q ^ t * φ - ‖σ‖ ^ 2 / (2 * (s ^ 2 - 1)) + ‖y‖ ^ 2 / 2⟩

/-- Index zero is the optimum; index n+1 is the physical query n+1. -/
def tailSamples (s q φ : ℝ) (A : Atoms) : ℕ → Sample (modeDimension A)
  | 0 => origin _
  | n + 1 => tailSample s q φ A (n + 1)

def prefixX (s q : ℝ) (A : Atoms) : Space (modeDimension A) :=
  (1 / momentum s) • ((1 + momentum s) • tailX s q A 1 - (tailSample s q 0 A 1).y)
def prefixSample (s q : ℝ) (A : Atoms) : Sample (modeDimension A) :=
  ⟨prefixX s q A, s ^ 2 • (prefixX s q A - tailX s q A 1), 0⟩

def PrefixBound (s q φ : ℝ) (A : Atoms) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ i, residual s (prefixSample s q A) (tailSamples s q φ A i) ≤ B ∧
    residual s (tailSamples s q φ A i) (prefixSample s q A) ≤ B

def bufferA (s : ℝ) : ℝ :=
  min (1 - 1 / s ^ 2)
    (min (4 * momentum s / (1 + momentum s) ^ 2) (1 / (1 + 2 * momentum s))) / 2

def bufferCurvature (s : ℝ) : ℝ := s ^ 2 * (1 - bufferA s)
def bufferState (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 =>
    let p := bufferState s n
    (p.2, bufferA s * ((1 + momentum s) * p.2 - momentum s * p.1))
def bufferU (s : ℝ) (n : ℕ) : ℝ := (bufferState s n).2
def bufferY (s : ℝ) (n : ℕ) : ℝ :=
  (1 + momentum s) * (bufferState s n).2 - momentum s * (bufferState s n).1

def bufferMax (s : ℝ) : ℝ :=
  max (|(1 + momentum s) * bufferA s - momentum s|) (bufferA s * (1 + 2 * momentum s))
def bufferDelta (s : ℝ) : ℝ := 1 - bufferMax s
def bufferChi (s : ℝ) : ℝ :=
  (bufferCurvature s - 1) * (bufferCurvature s - s ^ 2) / (2 * (s ^ 2 - 1))
def bufferMargin (s : ℝ) : ℝ := -bufferChi s * bufferDelta s ^ 2

def scalarSample (s v : ℝ) : Sample 1 :=
  ⟨WithLp.toLp 2 (fun _ ↦ v), WithLp.toLp 2 (fun _ ↦ bufferCurvature s * v),
    bufferCurvature s * v ^ 2 / 2⟩
def bufferTailQuery (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => bufferY s (n + 1)

/-- One fixed scale for all ordered constraints; B is chosen before any sample index. -/
def spliceScale (s B : ℝ) : ℝ := Real.sqrt (bufferMargin s / (2 * (B + 1)))
def join {d : ℕ} (u : ℝ) (v : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases u (fun j ↦ v j))
def productSample (s ε v : ℝ) {d : ℕ} (a : Sample d) : Sample (d + 1) :=
  ⟨join v (ε • a.y), join (bufferCurvature s * v) (ε • a.g),
    bufferCurvature s * v ^ 2 / 2 + ε ^ 2 * a.value⟩

/-- The single countable sample list: optimum, prefix, then physical queries 1,2,... . -/
def spliceSamples (s q φ B : ℝ) (A : Atoms) : ℕ → Sample (modeDimension A + 1)
  | 0 => origin _
  | 1 => productSample s (spliceScale s B) 1 (prefixSample s q A)
  | n + 2 => productSample s (spliceScale s B) (bufferY s (n + 1))
      (tailSample s q φ A (n + 1))

def spliceX (s q B : ℝ) (A : Atoms) (n : ℕ) : Space (modeDimension A + 1) :=
  join (bufferU s n) (spliceScale s B •
    (if n = 0 then prefixX s q A else tailX s q A (n : ℤ)))

/-- Same objective and same standard start; hypotheses are produced by the splice contracts. -/
def spliceInstance (s q φ B : ℝ) (A : Atoms) (F : Space (modeDimension A + 1) → ℝ)
    (hF : Interpolates s (spliceSamples s q φ B A) F)
    (hX : spliceX s q B A 0 ≠ 0) : Instance (s ^ 2) where
  d := modeDimension A + 1
  dimension_pos := by omega
  objective := F
  differentiable := hF.1.1
  stronglyConvex := hF.1.2.1
  lipschitz := hF.1.2.2.1
  minimizer := 0
  isMin := hF.1.2.2.2.2.2
  initial := spliceX s q B A 0
  nonoptimal := hX

end NAGRelative.FocusedLower

end

end Lemmata.NesterovExactRate

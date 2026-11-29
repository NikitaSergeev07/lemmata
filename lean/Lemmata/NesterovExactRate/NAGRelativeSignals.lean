module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Coordinate signals, responses, and the finite Fourier supply used in the
strict-factor bound. The gain estimate is proved in the Fourier and induction
modules; no classical stability theorem is assumed. -/
noncomputable section
open scoped BigOperators Topology

namespace NAGRelative.SignalAnalysis

abbrev Vector (d : ℕ) := Fin d → ℝ
abbrev Signal (d : ℕ) := ℕ → Vector d
abbrev Operator (d : ℕ) := Signal d → Signal d
abbrev CVector (d : ℕ) := Fin d → ℂ
abbrev BlockIndex (d : ℕ) := Fin d ⊕ Fin d
abbrev Multiplier (d : ℕ) := ℂ → Matrix (BlockIndex d) (BlockIndex d) ℂ

def energy {d : ℕ} (u : Signal d) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ∑ i, (u n i) ^ 2

def InL2 {d : ℕ} (u : Signal d) : Prop :=
  Summable (fun n => ∑ i, (u n i) ^ 2)

def Causal {d : ℕ} (op : Operator d) : Prop :=
  ∀ u v n, (∀ k ≤ n, u k = v k) → op u n = op v n

def Bounded {d : ℕ} (op : Operator d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u N, energy (op u) N ≤ C ^ 2 * energy u N

/-- The explicit finite-prefix gain premise really maps square-summable
inputs to square-summable outputs; this implication is proved, not imported. -/
theorem bounded_maps_l2 {d : ℕ} {op : Operator d} (hb : Bounded op)
    {u : Signal d} (hu : InL2 u) : InL2 (op u) := by
  obtain ⟨C, hC, hgain⟩ := hb
  apply summable_of_sum_range_le
    (fun n => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (c := C ^ 2 * ∑' n, ∑ i, (u n i) ^ 2)
  intro N
  calc
    energy (op u) N ≤ C ^ 2 * energy u N := hgain u N
    _ ≤ C ^ 2 * ∑' n, ∑ i, (u n i) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      exact hu.sum_le_tsum _ (fun n _ => Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The constant tail in the nonstrict-feedback stress case is not in L2. -/
theorem constant_scalar_signal_not_l2 :
    ¬ InL2 (fun _ : ℕ => fun _ : Fin 1 => (1 : ℝ)) := by
  simp [InL2, summable_const_iff]

def scaled {d : ℕ} (tau : ℝ) (op : Operator d) : Operator d :=
  fun u n i => tau * op u n i

def circlePoint (theta : ℝ) : ℂ := Complex.exp (Complex.I * (theta : ℂ))

/-- Data and mathematical hypotheses specifying a stable proper real-rational
scalar convolution operator. Application proofs must construct this record;
it is not an external assumption already specialized to any algorithm. -/
structure StableRationalKernel where
  impulse : ℕ → ℝ
  summable_impulse : Summable (fun n => |impulse n|)
  numerator : Polynomial ℝ
  denominator : Polynomial ℝ
  denominator_ne_zero : denominator ≠ 0
  proper : numerator.natDegree ≤ denominator.natDegree
  poles_stable : ∀ z : ℂ, Polynomial.aeval z denominator = 0 → ‖z‖ < 1
  frequency_agrees : ∀ theta : ℝ,
    HasSum (fun n => (impulse n : ℂ) * (circlePoint (-theta)) ^ n)
      (Polynomial.aeval (circlePoint theta) numerator /
        Polynomial.aeval (circlePoint theta) denominator)

def transfer (G : StableRationalKernel) (z : ℂ) : ℂ :=
  Polynomial.aeval z G.numerator / Polynomial.aeval z G.denominator

def response {d : ℕ} (G : StableRationalKernel) : Operator d :=
  fun u n i => ∑ k ∈ Finset.range (n + 1), G.impulse k * u (n-k) i

def Feedback {d : ℕ} (G : StableRationalKernel) (op : Operator d)
    (forcing : Signal d × Signal d) (internal : Signal d × Signal d) : Prop :=
  (∀ n i, internal.1 n i = response G internal.2 n i + forcing.1 n i) ∧
  (∀ n i, internal.2 n i = op internal.1 n i + forcing.2 n i)

def PairCausal {d : ℕ}
    (solve : (Signal d × Signal d) → (Signal d × Signal d)) : Prop :=
  ∀ a b n, (∀ k ≤ n, a.1 k = b.1 k ∧ a.2 k = b.2 k) →
    (solve a).1 n = (solve b).1 n ∧ (solve a).2 n = (solve b).2 n

def WellPosed {d : ℕ} (G : StableRationalKernel) (op : Operator d) : Prop :=
  ∃ solve : (Signal d × Signal d) → (Signal d × Signal d),
    PairCausal solve ∧ ∀ forcing,
      Feedback G op forcing (solve forcing) ∧
      ∀ internal, Feedback G op forcing internal → internal = solve forcing

def fourierPolynomial {d : ℕ} (u : Signal d) (N : ℕ) (theta : ℝ) : CVector d :=
  fun i => ∑ n ∈ Finset.range N, (u n i : ℂ) * (circlePoint (-theta)) ^ n

def stack {d : ℕ} (v w : CVector d) : BlockIndex d → ℂ := Sum.elim v w

def quadraticForm {d : ℕ} (Pi : Multiplier d) (z : ℂ)
    (v w : CVector d) : ℝ :=
  (∑ i, ∑ j, star (stack v w i) * Pi z i j * stack v w j).re

def AdmissibleMultiplier {d : ℕ} (Pi : Multiplier d) : Prop :=
  (∀ i j, Measurable (fun z => Pi z i j)) ∧
  (∀ z : ℂ, ‖z‖ = 1 → (Pi z).conjTranspose = Pi z) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ i j, ‖Pi z i j‖ ≤ M

/-- A concrete finite-Fourier-limit representation of the soft IQC. Approval
requires a reviewed justification of equivalence to the source convention.
No truncation/hard-IQC premise is inserted. -/
def SatisfiesIQC {d : ℕ} (op : Operator d) (Pi : Multiplier d) : Prop :=
  ∀ u : Signal d, InL2 u → InL2 (op u) →
    ∃ value : ℝ, 0 ≤ value ∧
      Filter.Tendsto
        (fun N : ℕ =>
          (1 / (2 * Real.pi)) *
            ∫ theta in (0 : ℝ)..(2 * Real.pi),
              quadraticForm Pi (circlePoint theta)
                (fourierPolynomial u N theta) (fourierPolynomial (op u) N theta))
        Filter.atTop (nhds value)

def StrictFrequencyInequality {d : ℕ}
    (G : StableRationalKernel) (Pi : Multiplier d) : Prop :=
  ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ w : CVector d,
    quadraticForm Pi z (fun i => transfer G z * w i) w ≤
      -epsilon * (∑ i, ‖w i‖ ^ 2)

end NAGRelative.SignalAnalysis

end

end Lemmata.NesterovExactRate

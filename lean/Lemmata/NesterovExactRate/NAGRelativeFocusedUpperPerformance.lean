module

public import Lemmata.NesterovExactRate.NAGRelativeFocusedUpperIQC

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Exactly four separate D08 contracts. Their proof bodies remain OPEN.
No ClassicalInputs premise occurs here. Internal membership is explicitly an
antecedent of the integrated estimate, to be produced by D07, never inferred
by applying Parseval to arbitrary extended signals. All constants are scalar.
-/
noncomputable section
open scoped BigOperators Topology
namespace NAGRelative.FocusedUpper
open SignalAnalysis

/-- Producer of a quantitative scalar FDI, separate from qualitative stability.
A,B,D are the exact blocks of T*Pi*T for T=[G,1;1,0]; Young's inequality gives
these explicit alpha and gamma from the scaled margin and entry/transfer bounds. -/
def scalar_performance_fdi : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → qZero s < q → q < 1 →
    ∀ S : SeparatorData, Separates s q S →
    ∀ G : StableRationalKernel, KernelMatches s q G →
      0 < alpha s q S ∧ 0 ≤ gamma s q S ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        scalarA s q S G ζ + alpha s q S * (‖transfer G ζ‖ ^ 2 + 1) ≤
          -3 * strictMargin s q S / 4 ∧
        ‖scalarB s q S G ζ + (alpha s q S : ℂ) * star (transfer G ζ)‖ ≤
          crossBound s q S ∧
        scalarD s q S ζ + alpha s q S ≤ entryBound s q S + alpha s q S ∧
        (∀ w e : ℂ,
          quadraticForm (multiplier s q S 1) ζ
            (fun _ => transfer G ζ * w + e) (fun _ => w) =
            scalarA s q S G ζ * ‖w‖ ^ 2 +
              2 * (star w * scalarB s q S G ζ * e).re + scalarD s q S ζ * ‖e‖ ^ 2) ∧
        ∀ w e : ℂ,
          quadraticForm (multiplier s q S 1) ζ
            (fun _ => transfer G ζ * w + e) (fun _ => w) +
            alpha s q S * (‖transfer G ζ * w + e‖ ^ 2 + ‖w‖ ^ 2) ≤
              -strictMargin s q S / 4 * ‖w‖ ^ 2 + gamma s q S * ‖e‖ ^ 2

/-- Exact coordinate identity and scalar constants; no d-dependent matrix norm.
The same alpha,gamma are fixed before EVERY finite dimension and vector. -/
def tensor_identity_dimension_free_bound : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → qZero s < q → q < 1 →
    ∀ S : SeparatorData, Separates s q S →
    ∀ G : StableRationalKernel, KernelMatches s q G →
      0 < alpha s q S ∧ 0 ≤ gamma s q S ∧
      ∀ d : ℕ, ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ v w : CVector d,
        quadraticForm (multiplier s q S d) ζ v w =
          ∑ i, quadraticForm (multiplier s q S 1) ζ (fun _ => v i) (fun _ => w i) ∧
        ∀ e : CVector d,
          quadraticForm (multiplier s q S d) ζ (fun i => transfer G ζ * w i + e i) w +
            alpha s q S * (∑ i, (‖transfer G ζ * w i + e i‖ ^ 2 + ‖w i‖ ^ 2)) ≤
              -strictMargin s q S / 4 * (∑ i, ‖w i‖ ^ 2) +
                gamma s q S * (∑ i, ‖e i‖ ^ 2)

/-- Producer dependencies: D07 strict_iqc_membership supplies BOTH internal L2
premises; finite_delay_cycle_multiplier supplies the actual IQC; generic Fourier
and supply-identification producers justify integration. The classical field
alone supplies no bound. Quantifiers fix the finite gain before all instances. -/
def parseval_loop_gain : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → qZero s < q → q < 1 →
    ∀ S : SeparatorData, Separates s q S →
    ∀ G : StableRationalKernel, KernelMatches s q G →
      0 < alpha s q S ∧ 0 ≤ gamma s q S ∧
      ∀ a : Instance (s ^ 2), ∀ e : Seq a.d, ∀ v w : Seq a.d,
        InL2 e → InL2 v → InL2 w →
        Feedback G (centeredScaledGradient a q) (e, fun _ _ => 0) (v,w) →
          alpha s q S * (totalEnergy v + totalEnergy w) ≤ gamma s q S * totalEnergy e ∧
          ∀ N : ℕ, energy v N + energy w N ≤
            (gamma s q S / alpha s q S) * totalEnergy e

/-- Producer of the exact standard-start forcing, its scalar energy, and the
iterate/output identity. No free-history eigenvector or lower witness is used.
The displayed D is chosen before all instances/horizons and fixed to an explicit
real expression. The D08 assembly constant is rateConstant, not a hidden field. -/
def standard_start_free_response_bound : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → qZero s < q → q < 1 →
    ∃ D : ℝ, D = freeEnergy s q ∧ 0 ≤ D ∧
      Summable (fun n => freeCoefficient s q n ^ 2) ∧
      (∑' n, freeCoefficient s q n ^ 2) = D ∧
      (∀ S : SeparatorData, Separates s q S → 1 ≤ rateConstant s q S) ∧
      ∀ G : StableRationalKernel, KernelMatches s q G →
      ∀ a : Instance (s ^ 2),
        InL2 (freeResponse s q a) ∧
        totalEnergy (freeResponse s q a) = D * ‖a.initial - a.minimizer‖ ^ 2 ∧
        Feedback G (centeredScaledGradient a q) (freeResponse s q a, fun _ _ => 0)
          (barredQuery s q a, barredSigma s q a) ∧
        errorReal a 0 = 1 ∧
        (∀ n i,
          barredSigma s q a n i =
            (((Real.sqrt q) ^ n)⁻¹ •
              shiftedGradient a (queryAt a n - a.minimizer)) i) ∧
        (∀ n i,
          (((Real.sqrt q) ^ (n+1))⁻¹ • (iterate a (n+1) - a.minimizer)) i =
            (s^2-1) / (s^2 * Real.sqrt q) *
              (barredQuery s q a n i - c s * barredSigma s q a n i)) ∧
        ∀ n : ℕ,
          ‖iterate a (n+1) - a.minimizer‖ ^ 2 ≤
            ((s^2-1)/s^2)^2 * q^n * (1 + c s ^ 2) *
              (∑ i, ((barredQuery s q a n i)^2 + (barredSigma s q a n i)^2))

end NAGRelative.FocusedUpper

end

end Lemmata.NesterovExactRate

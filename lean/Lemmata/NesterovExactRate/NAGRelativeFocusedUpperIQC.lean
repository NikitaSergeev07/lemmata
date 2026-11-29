module

public import Lemmata.NesterovExactRate.NAGRelativeFocusedUpperData

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Exactly six universal IQC-application contracts, all still OPEN proof bodies.
Definitions of Prop are not proofs and are not added to ClassicalInputs.
All data are shared with the performance contracts through FocusedUpperData.
-/
noncomputable section
open scoped BigOperators Topology
namespace NAGRelative.FocusedUpper
open SignalAnalysis

/-- D07-I producer. Sharp shifted smoothness and necessary interpolation must be
proved for the actual objective (not inferred from zero-input/causality). -/
def actual_function_cyclic_supply : Prop :=
  ∀ s : ℝ, 1 < s → ∀ a : Instance (s ^ 2),
    (∀ γ : Cycle, ∀ y : Fin (γ.1 + 1) → Space a.d,
      0 ≤ cycleSupply s γ y (fun j => shiftedGradient a (y j))) ∧
    ∀ γ : Cycle, ∀ u : Seq a.d, ∀ t : ℤ,
      0 ≤ localSupply s 1 γ u (centeredScaledGradient a 1 u) t

/-- D07-I producer. Vector algebra plus exponential scaling at arbitrary integer
window offsets; negative samples are the equilibrium of the same objective. -/
def vector_cycle_homotopy : Prop :=
  ∀ s : ℝ, 1 < s →
    (∀ d : ℕ, ∀ γ : Cycle, ∀ y w : Fin (γ.1 + 1) → Space d, ∀ tau : ℝ,
      cycleSupply s γ y (fun j => tau • w j) =
        tau * cycleSupply s γ y w + tau * (1-tau) * c s / 2 *
          ∑ j : Fin (γ.1 + 1), ‖w (j+1) - w j‖ ^ 2) ∧
    (∀ d : ℕ, ∀ γ : Cycle, ∀ u w : Seq d, ∀ t : ℤ, ∀ tau : ℝ,
      localSupply s 1 γ u (fun n i => tau * w n i) t =
        tau * localSupply s 1 γ u w t +
          tau * (1-tau) * c s / 2 * differenceEnergy γ w t) ∧
    ∀ q : ℝ, 0 < q → ∀ a : Instance (s ^ 2), ∀ u : Seq a.d,
      ∀ γ : Cycle, ∀ t : ℤ, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ localSupply s q γ u (scaled tau (centeredScaledGradient a q) u) t

/-- D07/P-FOURIER producer. The very same FIR rows give crossing-window hard
supplies, the Hermitian multiplier and its identified finite-Fourier limit.
No positive storage or hard-IQC assumption is passed to the classical field. -/
def finite_delay_cycle_multiplier : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → ∀ S : SeparatorData,
    (∀ γ, 0 ≤ S.weight γ) →
    0 ≤ entryBound s q S ∧
    (∀ d : ℕ, AdmissibleMultiplier (multiplier s q S d) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ i j,
        ‖multiplier s q S d ζ i j‖ ≤ entryBound s q S) ∧
      (∀ ζ : ℂ, ∀ v w : CVector d,
        quadraticForm (multiplier s q S d) ζ v w =
          ∑ γ : S.cycles, S.weight γ * frequencySupply s q γ.val ζ v w) ∧
      (∀ γ : Cycle, ∀ u w : Seq d, ∀ k : ℕ,
        firSupply s q γ u w k = localSupply s q γ u w ((k : ℤ) - radius γ)) ∧
      (∀ γ : Cycle, ∀ u w u' w' : Seq d, ∀ k : ℕ,
        (∀ n ≤ k, u n = u' n ∧ w n = w' n) →
          firRows q γ u w k = firRows q γ u' w' k) ∧
      ∀ u w : Seq d, InL2 u → InL2 w →
        Summable (fun k => |weightedSupply s q S u w k|) ∧
        Filter.Tendsto (SourceFourier.prefixSupply (multiplier s q S d) u w)
          Filter.atTop (nhds (∑' k, weightedSupply s q S u w k))) ∧
    ∀ a : Instance (s ^ 2), ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      (∀ u : Seq a.d, ∀ N : ℕ,
        0 ≤ ∑ k ∈ Finset.range N,
          weightedSupply s q S u (scaled tau (centeredScaledGradient a q) u) k) ∧
      SatisfiesIQC (scaled tau (centeredScaledGradient a q)) (multiplier s q S a.d)

/-- D07 producer. Construct the exact scalar plant; every coordinate has the
same impulse, monic denominator and numerator. No objective enters this choice. -/
def scaled_recurrence_stable : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → qZero s < q → q < 1 →
    0 < pole s q ∧ pole s q < 1 ∧
    ∃ G : StableRationalKernel, KernelMatches s q G ∧
      G.impulse 0 = 0 ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 →
        transfer G ζ = reciprocalCoefficient s q ζ + (c s : ℂ)) ∧
      ∀ d : ℕ, ∀ u : Seq d,
        (∀ i, response G u 0 i = 0) ∧
        (∀ i, response G u 1 i = -2 * c s * pole s q * u 0 i) ∧
        ∀ n i,
          response G u (n+2) i - 2 * pole s q * response G u (n+1) i +
            pole s q ^ 2 * response G u n i =
            -2 * c s * pole s q * u (n+1) i + c s * pole s q ^ 2 * u n i

/-- D07 producer. Explicit causal inverse on ALL forcing signals; not an L2-only
existence assertion. KernelMatches is produced by scaled_recurrence_stable. -/
def forced_homotopy_well_posed : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → qZero s < q → q < 1 →
    ∀ G : StableRationalKernel, KernelMatches s q G →
    ∀ a : Instance (s ^ 2), ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      PairCausal (forcedSolve s q a tau) ∧
      (∀ e : Seq a.d × Seq a.d,
        Feedback G (scaled tau (centeredScaledGradient a q)) e (forcedSolve s q a tau e) ∧
        ∀ internal : Seq a.d × Seq a.d,
          Feedback G (scaled tau (centeredScaledGradient a q)) e internal →
            internal = forcedSolve s q a tau e) ∧
      WellPosed G (scaled tau (centeredScaledGradient a q))

/-- D07 producer. Half-circle separation is converted to a FULL-circle identity
and strict inequality, with the necessary positive |p|^2 scaling bound. -/
def cycle_full_circle_frequency_identity : Prop :=
  ∀ s : ℝ, 1 < s → ∀ q : ℝ, 0 < q → qZero s < q → q < 1 →
    ∀ S : SeparatorData, Separates s q S →
    ∀ G : StableRationalKernel, KernelMatches s q G →
      0 < pLower s q ∧ 0 < strictMargin s q S ∧ 0 ≤ transferBound s q ∧
      (∀ θ : Angle, symbol s q S (circlePoint θ.val) =
        ∑ γ : S.cycles, S.weight γ * cycleCost s q γ.val.1 γ.val.2 θ) ∧
      (∀ ζ : ℂ, symbol s q S (star ζ) = symbol s q S ζ ∧
        laurent q S (star ζ) = star (laurent q S ζ)) ∧
      (∀ θ : ℝ, symbol s q S (circlePoint (θ + 2 * Real.pi)) =
        symbol s q S (circlePoint θ)) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 →
        0 < 1 - pole s q ∧ 1 - pole s q ≤ ‖ζ - (pole s q : ℂ)‖ ∧
        nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ) * ζ) ≠ 0 ∧
        pLower s q ≤ ‖reciprocalCoefficient s q ζ‖ ^ 2 ∧
        ‖transfer G ζ‖ ≤ transferBound s q ∧
        symbol s q S ζ ≤ -S.margin ∧
        ∀ d : ℕ, ∀ w : CVector d,
          quadraticForm (multiplier s q S d) ζ (fun i => transfer G ζ * w i) w =
            ‖reciprocalCoefficient s q ζ‖ ^ 2 * symbol s q S ζ *
              (∑ i, ‖w i‖ ^ 2) ∧
          quadraticForm (multiplier s q S d) ζ (fun i => transfer G ζ * w i) w ≤
            -strictMargin s q S * (∑ i, ‖w i‖ ^ 2)) ∧
      ∀ d : ℕ, StrictFrequencyInequality G (multiplier s q S d)

end NAGRelative.FocusedUpper

end

end Lemmata.NesterovExactRate

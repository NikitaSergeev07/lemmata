module

public import Lemmata.NesterovExactRate.NAGRelativeSignals
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

namespace Lemmata.NesterovExactRate

/-!
Generic source-representation contracts, not extra classical fields.
The two proposition definitions Existence and SupplyIdentification have no asserted
inhabitants. Their scheduled project producers must precede source-interface approval.
The conditional implication below is proved and makes its two producer premises explicit.
This module deliberately does not import objective, rate, or coordinate-bridge definitions.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace NAGRelative.SourceFourier
open SignalAnalysis

/-- Positive normalized angular measure, not a complex contour differential. -/
def angularMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Ioc 0 (2 * Real.pi))

/-- One-sided real signals are zero-extended before the bilateral Fourier transform. -/
def zeroExtend {d : ℕ} (u : Signal d) (n : ℤ) (i : Fin d) : ℂ :=
  if 0 ≤ n then (u n.toNat i : ℂ) else 0

/-- Measurable coordinate representatives of the normalized-circle L2 transform.
No pointwise convergence of an infinite Fourier series is asserted. -/
def Represents {d : ℕ} (u : Signal d) (F : ℝ → CVector d) : Prop :=
  (∀ i, AEStronglyMeasurable (fun θ ↦ F θ i) angularMeasure) ∧
  (∀ i, MemLp (fun θ ↦ F θ i) 2 angularMeasure) ∧
  (∀ i, Tendsto
    (fun N : ℕ ↦ ∫ θ, ‖fourierPolynomial u N θ i - F θ i‖ ^ 2 ∂angularMeasure)
    atTop (nhds 0)) ∧
  (∀ n : ℤ, ∀ i, (∫ θ, F θ i * circlePoint θ ^ n ∂angularMeasure) =
    zeroExtend u n i) ∧
  (∫ θ, ∑ i, ‖F θ i‖ ^ 2 ∂angularMeasure) = ∑' n, ∑ i, (u n i) ^ 2

/-- Exact finite supply appearing in the unchanged candidate field. -/
def prefixSupply {d : ℕ} (Pi : Multiplier d) (u w : Signal d) (N : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    quadraticForm Pi (circlePoint θ) (fourierPolynomial u N θ) (fourierPolynomial w N θ)

/-- Standard soft supply in positive angular L2 coordinates. -/
def sourceSupply {d : ℕ} (Pi : Multiplier d) (U W : ℝ → CVector d) : ℝ :=
  ∫ θ, quadraticForm Pi (circlePoint θ) (U θ) (W θ) ∂angularMeasure

/-- Project producer: L2 Fourier existence, coefficient sign, zero extension and isometry. -/
def Existence : Prop :=
  ∀ d : ℕ, ∀ u : Signal d, InL2 u → ∃ F : ℝ → CVector d, Represents u F

/-- Project producer: convergence to the identified source integral, not merely some limit.
Integrability is explicit, so the totalized Bochner integral cannot mask a bad supply. -/
def SupplyIdentification : Prop :=
  ∀ d : ℕ, ∀ Pi : Multiplier d, AdmissibleMultiplier Pi →
    ∀ u w : Signal d, InL2 u → InL2 w → ∀ U W : ℝ → CVector d,
      Represents u U → Represents w W →
      Integrable (fun θ ↦ quadraticForm Pi (circlePoint θ) (U θ) (W θ)) angularMeasure ∧
      Tendsto (prefixSupply Pi u w) atTop (nhds (sourceSupply Pi U W))

/-- Every representative gives the same nonnegative soft supply; input membership only.
Output membership and existence of its representation are conclusions, not antecedents. -/
def SourceSatisfiesIQC {d : ℕ} (op : Operator d) (Pi : Multiplier d) : Prop :=
  ∀ u : Signal d, InL2 u → InL2 (op u) ∧
    (∃ U W : ℝ → CVector d, Represents u U ∧ Represents (op u) W) ∧
    ∀ U W : ℝ → CVector d, Represents u U → Represents (op u) W →
      Integrable (fun θ ↦ quadraticForm Pi (circlePoint θ) (U θ) (W θ)) angularMeasure ∧
      0 ≤ sourceSupply Pi U W

/-- The two generic project producers give the actual source-premise implication.
No existence or supply-identification proof is hidden in the classical field. -/
theorem candidate_implies_source (hex : Existence) (hid : SupplyIdentification)
    {d : ℕ} {op : Operator d} {Pi : Multiplier d}
    (hb : Bounded op) (hp : AdmissibleMultiplier Pi) (hi : SatisfiesIQC op Pi) :
    SourceSatisfiesIQC op Pi := by
  intro u hu
  have hw := bounded_maps_l2 hb hu
  obtain ⟨U, hU⟩ := hex d u hu
  obtain ⟨W, hW⟩ := hex d (op u) hw
  refine ⟨hw, ⟨U, W, hU, hW⟩, ?_⟩
  intro U' W' hU' hW'
  obtain ⟨hint, hlim⟩ := hid d Pi hp u (op u) hu hw U' W' hU' hW'
  obtain ⟨value, hv, hvalue⟩ := hi u hu hw
  have heq : value = sourceSupply Pi U' W' :=
    tendsto_nhds_unique hvalue hlim
  exact ⟨hint, heq ▸ hv⟩

/-- Application homotopies do not lose output membership at any scalar parameter. -/
theorem scaled_bounded {d : ℕ} {op : Operator d} (hb : Bounded op) (tau : ℝ) :
    Bounded (scaled tau op) := by
  obtain ⟨C, hC, hgain⟩ := hb
  refine ⟨|tau| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
  intro u N
  have he : energy (scaled tau op u) N = tau ^ 2 * energy (op u) N := by
    simp only [energy, scaled, mul_pow, Finset.mul_sum]
  rw [he]
  calc
    tau ^ 2 * energy (op u) N ≤ tau ^ 2 * (C ^ 2 * energy u N) :=
      mul_le_mul_of_nonneg_left (hgain u N) (sq_nonneg tau)
    _ = (|tau| * C) ^ 2 * energy u N := by rw [mul_pow, sq_abs]; ring

theorem homotopy_candidate_implies_source (hex : Existence) (hid : SupplyIdentification)
    {d : ℕ} {op : Operator d} {Pi : Multiplier d}
    (hb : Bounded op) (hp : AdmissibleMultiplier Pi)
    (hi : ∀ tau ∈ Icc (0 : ℝ) 1, SatisfiesIQC (scaled tau op) Pi) :
    ∀ tau ∈ Icc (0 : ℝ) 1, SourceSatisfiesIQC (scaled tau op) Pi := by
  intro tau ht
  exact candidate_implies_source hex hid (scaled_bounded hb tau) hp (hi tau ht)

end NAGRelative.SourceFourier

end

end Lemmata.NesterovExactRate

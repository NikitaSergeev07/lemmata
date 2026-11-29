module

public import Lemmata.NesterovExactRate.NAG
public import Lemmata.NesterovExactRate.Statement
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Generic cycle algebra, initialization and rate-quantifier lemmas. -/
noncomputable section
open scoped BigOperators

section GenericCycles

/-- The new coefficient satisfies the NAG momentum recurrence. -/
theorem nagIterateCoefficient_recurrence (s z : ℂ)
    (hs : s ≠ 0) (hz : z ≠ 0) (hg : s ^ 2 - 1 ≠ 0)
    (hp : s + 1 ≠ 0) :
    (1 + nagIterateCoefficient s z / (s ^ 2 - 1)) * z ^ 2 =
      (s ^ 2 - 1) / s ^ 2 *
        ((1 + (s - 1) / (s + 1)) * z - (s - 1) / (s + 1)) := by
  unfold nagIterateCoefficient
  field_simp
  ring

/-- The quadratic endpoint has zero transformed-gradient amplitude. -/
theorem nagIterateCoefficient_endpoint (s : ℂ) (hs : s ≠ 0) :
    nagIterateCoefficient s ((s - 1) / s) = 0 := by
  unfold nagIterateCoefficient
  have h : s * ((s - 1) / s) - (s - 1) = 0 := by
    field_simp
    ring
  rw [h]
  simp

/-- Multiplying by the old inverse coefficient recovers unit amplitude. -/
theorem nagIterateCoefficient_inverse (s z : ℂ)
    (hs : s ≠ 0) (hz : z ≠ 0) (hg : s ^ 2 - 1 ≠ 0)
    (hr : s * z - (s - 1) ≠ 0) :
    nagIterateCoefficient s z *
      (-(s ^ 2 * z ^ 2) / ((s ^ 2 - 1) * (s * z - (s - 1)) ^ 2)) = 1 := by
  unfold nagIterateCoefficient
  field_simp


/-- The real-frequency identity used to normalize every finite cyclic
monotonicity inequality.  It holds for an arbitrary finite closed walk,
represented by a permutation of its sites. -/
theorem closedWalkEnergyIdentity {I : Type*} [Fintype I]
    (next : I ≃ I) (a : I → ℝ) :
    (∑ i, a i * (a (next i) - a i)) =
      -(1 / 2 : ℝ) * ∑ i, (a (next i) - a i) ^ 2 := by
  have hsum :
      2 * (∑ i, a i * (a (next i) - a i)) +
          (∑ i, (a (next i) - a i) ^ 2) = 0 := by
    calc
      2 * (∑ i, a i * (a (next i) - a i)) +
          (∑ i, (a (next i) - a i) ^ 2) =
          ∑ i, (2 * a i * (a (next i) - a i) +
            (a (next i) - a i) ^ 2) := by
              rw [Finset.mul_sum, Finset.sum_add_distrib]
              ring_nf
      _ = ∑ i, ((a (next i)) ^ 2 - (a i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        have hperm : (∑ i, (a (next i)) ^ 2) = ∑ i, (a i) ^ 2 :=
          next.sum_comp (fun i => (a i) ^ 2)
        rw [Finset.sum_sub_distrib, hperm]
        ring
  linarith

/-- Exact homotopy identity for a transformed cyclic-monotonicity IQC.  The
homotopy adds a nonnegative squared-edge term to `tau` times the original
cycle cost. -/
theorem cycleHomotopyIdentity {I : Type*} [Fintype I]
    (next : I ≃ I) (sigma slope : I → ℝ) (tau c : ℝ) :
    (∑ i, (slope i + (1 - tau) * c * sigma i) *
      (tau * sigma i - tau * sigma (next i))) =
      tau * (∑ i, slope i * (sigma i - sigma (next i))) +
        tau * (1 - tau) * c / 2 *
          ∑ i, (sigma (next i) - sigma i) ^ 2 := by
  have hEnergy := closedWalkEnergyIdentity next sigma
  have hSelf :
      (∑ i, sigma i * (sigma i - sigma (next i))) =
        (1 / 2 : ℝ) * ∑ i, (sigma (next i) - sigma i) ^ 2 := by
    have hNeg :
        (∑ i, sigma i * (sigma i - sigma (next i))) =
          -(∑ i, sigma i * (sigma (next i) - sigma i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hNeg, hEnergy]
    ring
  calc
    (∑ i, (slope i + (1 - tau) * c * sigma i) *
      (tau * sigma i - tau * sigma (next i))) =
        tau * (∑ i, slope i * (sigma i - sigma (next i))) +
          tau * (1 - tau) * c *
            ∑ i, sigma i * (sigma i - sigma (next i)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
    _ = _ := by rw [hSelf]; ring

/-- Cyclic monotonicity is preserved by the NAG IQC homotopy for
`0 ≤ tau ≤ 1` and nonnegative inverse curvature `c`. -/
theorem cycleHomotopy_nonneg {I : Type*} [Fintype I]
    (next : I ≃ I) (sigma slope : I → ℝ) (tau c : ℝ)
    (hTau0 : 0 ≤ tau) (hTau1 : tau ≤ 1) (hc : 0 ≤ c)
    (hCycle : 0 ≤ ∑ i, slope i * (sigma i - sigma (next i))) :
    0 ≤ ∑ i, (slope i + (1 - tau) * c * sigma i) *
      (tau * sigma i - tau * sigma (next i)) := by
  rw [cycleHomotopyIdentity]
  apply add_nonneg (mul_nonneg hTau0 hCycle)
  have hCoefficient : 0 ≤ tau * (1 - tau) * c / 2 := by positivity
  exact mul_nonneg hCoefficient (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end GenericCycles

section GenericColdBuffer

/-- The exact identity comparing the cold quadratic buffer with the
curvature-one NAG mode. Here s is sqrt kappa and the displayed quotient is
the standard momentum. -/
theorem nagBufferRateIdentity (s : ℝ) (hs0 : s ≠ 0) (hsNeg : s ≠ -1) :
    (1 - 1 / s ^ 2) * ((s - 1) / (s + 1)) =
      (1 - 1 / s) ^ 2 := by
  have hsPlus : s + 1 ≠ 0 := by
    intro hZero
    apply hsNeg
    linarith
  field_simp [hs0, hsPlus]
  ring

/-- For the standard NAG momentum, the curvature-one mode is exactly the
transition between real and conjugate characteristic roots. -/
theorem nagStandardDiscriminantThreshold (s : ℝ)
    (hs0 : s ≠ 0) (hsNeg : s ≠ -1) :
    1 - 1 / s ^ 2 =
      4 * ((s - 1) / (s + 1)) /
        (1 + (s - 1) / (s + 1)) ^ 2 := by
  have hsPlus : s + 1 ≠ 0 := by
    intro hZero
    apply hsNeg
    linarith
  field_simp [hs0, hsPlus]
  ring

/-- Every Hessian eigenmode of standard NAG has nonpositive characteristic
discriminant.  This is the exact scalar core of the second-order-regularity
boundary in R054. -/
theorem nagStandardModeDiscriminant_nonpos (s t : ℝ)
    (hs : 1 < s) (ht0 : 0 ≤ t) (ht : t ≤ 1 - 1 / s ^ 2) :
    t ^ 2 * (1 + (s - 1) / (s + 1)) ^ 2 -
      4 * t * ((s - 1) / (s + 1)) ≤ 0 := by
  let beta := (s - 1) / (s + 1)
  have hBeta : 0 < beta := by
    dsimp [beta]
    exact div_pos (sub_pos.mpr hs) (by linarith)
  have hDen : 0 < (1 + beta) ^ 2 := by positivity
  have hThreshold : 1 - 1 / s ^ 2 = 4 * beta / (1 + beta) ^ 2 := by
    simpa [beta] using
      nagStandardDiscriminantThreshold s (by linarith) (by linarith)
  have hScaled : t * (1 + beta) ^ 2 ≤ 4 * beta := by
    apply (le_div_iff₀ hDen).mp
    rw [← hThreshold]
    exact ht
  have hProduct := mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hScaled)
  dsimp [beta] at hProduct ⊢
  nlinarith

/-- Choosing the quadratic buffer strictly inside the class makes its
squared spectral factor strictly faster than the curvature-one NAG mode. -/
theorem nagBufferRate_lt_curvatureOne (s a : ℝ) (hs : 1 < s)
    (ha : a < 1 - 1 / s ^ 2) :
    a * ((s - 1) / (s + 1)) < (1 - 1 / s) ^ 2 := by
  have hBeta : 0 < (s - 1) / (s + 1) := by
    exact div_pos (sub_pos.mpr hs) (by linarith)
  have hProduct :=
    mul_lt_mul_of_pos_right ha hBeta
  rw [nagBufferRateIdentity s (by linarith) (by linarith)] at hProduct
  exact hProduct

/-- The discriminant of the scalar quadratic-buffer recurrence is negative
under the strict conjugate-root condition used in the generic construction. -/
theorem nagBufferDiscriminant_neg (a beta : ℝ)
    (ha0 : 0 < a) (hBeta0 : 0 < beta)
    (ha : a < 4 * beta / (1 + beta) ^ 2) :
    a ^ 2 * (1 + beta) ^ 2 - 4 * a * beta < 0 := by
  have hDen : 0 < (1 + beta) ^ 2 := by positivity
  have hBase : a * (1 + beta) ^ 2 < 4 * beta :=
    (lt_div_iff₀ hDen).mp ha
  have hScaled := mul_lt_mul_of_pos_left hBase ha0
  nlinarith

/-- One induction step for the auxiliary cold-start quadratic. If two
consecutive iterates lie strictly in (-a,a), the next extrapolation lies in
(-1,1). -/
theorem nagBufferEvaluation_abs_lt_one (a beta x xPrev : ℝ)
    (hBeta0 : 0 ≤ beta)
    (hSmall : a * (1 + 2 * beta) < 1)
    (hxLower : -a < x) (hxUpper : x < a)
    (hPrevLower : -a < xPrev) (hPrevUpper : xPrev < a) :
    |(1 + beta) * x - beta * xPrev| < 1 := by
  have hOneBeta : 0 < 1 + beta := by linarith
  have hUpperX :
      (1 + beta) * x < (1 + beta) * a :=
    mul_lt_mul_of_pos_left hxUpper hOneBeta
  have hUpperPrev : -beta * xPrev ≤ beta * a := by
    by_cases hBeta : beta = 0
    · simp [hBeta]
    · have hBetaPos : 0 < beta := lt_of_le_of_ne hBeta0 (Ne.symm hBeta)
      have h := mul_lt_mul_of_pos_left hPrevLower hBetaPos
      linarith
  have hUpper :
      (1 + beta) * x - beta * xPrev < 1 := by
    nlinarith
  have hLowerX :
      -(1 + beta) * a < (1 + beta) * x := by
    have h := mul_lt_mul_of_pos_left hxLower hOneBeta
    nlinarith
  have hLowerPrev : -beta * a ≤ -beta * xPrev := by
    simpa only [neg_mul] using
      neg_le_neg (mul_le_mul_of_nonneg_left hPrevUpper.le hBeta0)
  have hLower :
      -1 < (1 + beta) * x - beta * xPrev := by
    nlinarith
  exact abs_lt.mpr ⟨hLower, hUpper⟩

/-- A strict quadratic margin dominates every uniformly bounded prefix
violation after one fixed orthogonal spectral scaling. -/
theorem coldStartResidualSplice_nonpos
    (base spectral epsilon margin bound : ℝ)
    (hBase : base ≤ -margin)
    (hSpectral : spectral ≤ bound)
    (hDominates : epsilon ^ 2 * bound ≤ margin) :
    base + epsilon ^ 2 * spectral ≤ 0 := by
  have hScale : 0 ≤ epsilon ^ 2 := sq_nonneg epsilon
  have hScaledSpectral :
      epsilon ^ 2 * spectral ≤ epsilon ^ 2 * bound :=
    mul_le_mul_of_nonneg_left hSpectral hScale
  linarith

/-- The interpolation residual of an interior scalar quadratic is strictly
negative away from the diagonal. -/
theorem interiorQuadraticResidual_neg (kappa h yi yj : ℝ)
    (hKappa : 1 < kappa) (hLower : 1 < h) (hUpper : h < kappa)
    (hDistinct : yi ≠ yj) :
    ((h - 1) * (h - kappa) / (2 * (kappa - 1))) *
      (yi - yj) ^ 2 < 0 := by
  have hFirst : 0 < h - 1 := sub_pos.mpr hLower
  have hSecond : h - kappa < 0 := sub_neg.mpr hUpper
  have hKappaSub : 0 < kappa - 1 := sub_pos.mpr hKappa
  have hDen : 0 < 2 * (kappa - 1) := by positivity
  have hCoefficient :
      (h - 1) * (h - kappa) / (2 * (kappa - 1)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hFirst hSecond) hDen
  have hSquare : 0 < (yi - yj) ^ 2 := by
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hDistinct)
  exact mul_neg_of_neg_of_pos hCoefficient hSquare

end GenericColdBuffer

section RateQuantifiers

open Filter
open scoped ENNReal

/-- At each horizon, choose the worst objective/initialization index, then
take the asymptotic squared-distance factor. -/
def horizonDependentRate {I : Type*} (error : I → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun n => ⨆ i, asymptoticRoot (error i n) n) atTop

/-- The fixed-objective quantifier order can only lower the worst rate. -/
theorem fixedObjectiveRate_le_horizonDependentRate
    {I : Type*} (error : I → ℕ → ℝ≥0∞) :
    fixedObjectiveRate error ≤ horizonDependentRate error := by
  apply iSup_le
  intro i
  apply limsup_le_limsup
      (hu := IsCoboundedUnder.of_frequently_ge
        (show ∃ᶠ n : ℕ in atTop,
          (0 : ℝ≥0∞) ≤ asymptoticRoot (error i n) n from
          (Eventually.of_forall fun n : ℕ =>
            show (0 : ℝ≥0∞) ≤ asymptoticRoot (error i n) n from bot_le).frequently))
      (hv := ⟨∞, Eventually.of_forall fun _ => le_top⟩)
  exact Eventually.of_forall fun n => le_iSup (fun j => asymptoticRoot (error j n) n) i

/-- An eventually uniform geometric envelope gives the same upper bound on
the horizon-dependent asymptotic factor.  The finite history-fill prefix is
irrelevant, and the finite prefactor disappears under the `n`th root.  This
is the precise bridge needed by a finite-memory certificate. -/
theorem horizonDependentRate_le_of_eventually_geometric
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (C q : ℝ≥0∞)
    (hC : C ≠ ∞)
    (hGeometric : ∀ᶠ n : ℕ in atTop, ∀ i, error i n ≤ C * q ^ n) :
    horizonDependentRate error ≤ q := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun epsilon hEpsilon => ?_
  by_cases hEpsilonZero : epsilon = 0
  · simp [hEpsilonZero]
  have hEpsilonTop : epsilon ≠ ∞ := by
    exact ne_top_of_lt (hEpsilon.trans ENNReal.one_lt_top)
  have hConstantRoot :
      ∀ᶠ n : ℕ in atTop, C ^ (1 / n : ℝ) ≤ epsilon⁻¹ :=
    ENNReal.eventually_pow_one_div_le hC
      (ENNReal.one_lt_inv.mpr hEpsilon)
  have hRootBound :
      ∀ᶠ n : ℕ in atTop,
        (⨆ i, asymptoticRoot (error i n) n) ≤ epsilon⁻¹ * q := by
    filter_upwards [hConstantRoot, eventually_ge_atTop (1 : ℕ), hGeometric]
      with n hCn hn hGn
    apply iSup_le
    intro i
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    calc
      asymptoticRoot (error i n) n ≤
          asymptoticRoot (C * q ^ n) n :=
        ENNReal.rpow_le_rpow (hGn i)
          (one_div_nonneg.mpr (Nat.cast_nonneg n))
      _ = C ^ (1 / n : ℝ) * q := by
        simp only [asymptoticRoot]
        rw [ENNReal.mul_rpow_of_nonneg C (q ^ n)
          (one_div_nonneg.mpr (Nat.cast_nonneg n))]
        rw [one_div, ENNReal.pow_rpow_inv_natCast hn0 q]
      _ ≤ epsilon⁻¹ * q := by gcongr
  have hRate : horizonDependentRate error ≤ epsilon⁻¹ * q := by
    apply limsup_le_of_le
    · exact IsCoboundedUnder.of_frequently_ge
        (show ∃ᶠ n : ℕ in atTop,
          (0 : ℝ≥0∞) ≤ (⨆ i, asymptoticRoot (error i n) n) from
          (Eventually.of_forall fun n : ℕ =>
            show (0 : ℝ≥0∞) ≤
              (⨆ i, asymptoticRoot (error i n) n) from bot_le).frequently)
    · exact hRootBound
  calc
    epsilon * horizonDependentRate error ≤
        epsilon * (epsilon⁻¹ * q) := by gcongr
    _ = q := ENNReal.mul_inv_cancel_left hEpsilonZero hEpsilonTop

/-- A certificate whose geometric clock starts after a fixed history-fill
length has the same asymptotic rate.  The rescaled prefactor is finite when
`q` is nonzero and finite. -/
theorem horizonDependentRate_le_of_shifted_geometric
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (C q : ℝ≥0∞) (shift : ℕ)
    (hC : C ≠ ∞) (hq0 : q ≠ 0) (hqTop : q ≠ ∞)
    (hGeometric : ∀ i n, error i (n + shift) ≤ C * q ^ n) :
    horizonDependentRate error ≤ q := by
  let Cshift := C * (q ^ shift)⁻¹
  have hqPow0 : q ^ shift ≠ 0 := pow_ne_zero shift hq0
  have hqPowTop : q ^ shift ≠ ∞ := ENNReal.pow_ne_top hqTop
  have hCshift : Cshift ≠ ∞ := by
    exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr hqPow0)
  apply horizonDependentRate_le_of_eventually_geometric
    error Cshift q hCshift
  filter_upwards [eventually_ge_atTop shift] with n hn
  intro i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk := hGeometric i k
  calc
    error i (shift + k) ≤ C * q ^ k := by
      simpa [Nat.add_comm] using hk
    _ = Cshift * q ^ (shift + k) := by
      dsimp [Cshift]
      rw [pow_add]
      rw [mul_assoc C (q ^ shift)⁻¹ (q ^ shift * q ^ k)]
      rw [ENNReal.inv_mul_cancel_left hqPow0 hqPowTop]

/-- A horizon-uniform geometric envelope is, in particular, an eventually
uniform one. -/
theorem horizonDependentRate_le_of_geometric
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (C q : ℝ≥0∞)
    (hC : C ≠ ∞) (hGeometric : ∀ i n, error i n ≤ C * q ^ n) :
    horizonDependentRate error ≤ q :=
  horizonDependentRate_le_of_eventually_geometric error C q hC
    (Eventually.of_forall fun n i => hGeometric i n)

/-- One fixed trajectory with normalized error exactly `q^n` supplies the
matching lower bound for the fixed-objective quantifier order. -/
theorem le_fixedObjectiveRate_of_exact_geometric
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (i0 : I) (q : ℝ≥0∞)
    (hExact : ∀ n, error i0 n = q ^ n) :
    q ≤ fixedObjectiveRate error := by
  have hEventually :
      ∀ᶠ n : ℕ in atTop,
        asymptoticRoot (error i0 n) n = q := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hExact]
    simp only [asymptoticRoot, one_div]
    exact ENNReal.pow_rpow_inv_natCast (Nat.ne_of_gt hn) q
  have hLimsup :
      limsup (fun n => asymptoticRoot (error i0 n) n) atTop = q := by
    rw [limsup_congr hEventually, limsup_const]
  rw [← hLimsup]
  exact le_iSup
    (fun i => limsup (fun n => asymptoticRoot (error i n) n) atTop) i0

/-- Abstract matching-certificate theorem.  A uniform geometric Lyapunov
bound and one exact fixed geometric trajectory force both quantifier orders
to equal the same endpoint. -/
theorem exact_rates_of_matching_geometric_certificates
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (C q : ℝ≥0∞) (i0 : I)
    (hC : C ≠ ∞) (hUpper : ∀ i n, error i n ≤ C * q ^ n)
    (hLower : ∀ n, error i0 n = q ^ n) :
    fixedObjectiveRate error = q ∧ horizonDependentRate error = q := by
  have hFixedHorizon := fixedObjectiveRate_le_horizonDependentRate error
  have hHorizonUpper :=
    horizonDependentRate_le_of_geometric error C q hC hUpper
  have hLowerFixed :=
    le_fixedObjectiveRate_of_exact_geometric error i0 q hLower
  constructor
  · exact le_antisymm (hFixedHorizon.trans hHorizonUpper) hLowerFixed
  · exact le_antisymm hHorizonUpper (hLowerFixed.trans hFixedHorizon)

/-- Matching rates need the geometric upper envelope only after a finite
history-fill prefix.  This is the quantifier-level theorem used by the
memory-18 endpoint certificate. -/
theorem exact_rates_of_matching_eventual_geometric_certificates
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (C q : ℝ≥0∞) (i0 : I)
    (hC : C ≠ ∞)
    (hUpper : ∀ᶠ n : ℕ in atTop, ∀ i, error i n ≤ C * q ^ n)
    (hLower : ∀ n, error i0 n = q ^ n) :
    fixedObjectiveRate error = q ∧ horizonDependentRate error = q := by
  have hFixedHorizon := fixedObjectiveRate_le_horizonDependentRate error
  have hHorizonUpper :=
    horizonDependentRate_le_of_eventually_geometric error C q hC hUpper
  have hLowerFixed :=
    le_fixedObjectiveRate_of_exact_geometric error i0 q hLower
  constructor
  · exact le_antisymm (hFixedHorizon.trans hHorizonUpper) hLowerFixed
  · exact le_antisymm hHorizonUpper (hLowerFixed.trans hFixedHorizon)

/-- A shifted finite-memory upper certificate and one exact fixed geometric
trajectory force equality of both asymptotic rate quantifiers. -/
theorem exact_rates_of_matching_shifted_geometric_certificates
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (C q : ℝ≥0∞)
    (shift : ℕ) (i0 : I)
    (hC : C ≠ ∞) (hq0 : q ≠ 0) (hqTop : q ≠ ∞)
    (hUpper : ∀ i n, error i (n + shift) ≤ C * q ^ n)
    (hLower : ∀ n, error i0 n = q ^ n) :
    fixedObjectiveRate error = q ∧ horizonDependentRate error = q := by
  have hFixedHorizon := fixedObjectiveRate_le_horizonDependentRate error
  have hHorizonUpper :=
    horizonDependentRate_le_of_shifted_geometric
      error C q shift hC hq0 hqTop hUpper
  have hLowerFixed :=
    le_fixedObjectiveRate_of_exact_geometric error i0 q hLower
  constructor
  · exact le_antisymm (hFixedHorizon.trans hHorizonUpper) hLowerFixed
  · exact le_antisymm hHorizonUpper (hLowerFixed.trans hFixedHorizon)

/-- One fixed trajectory whose normalized error has limsup `q` supplies the
lower bound needed by the generic spectral construction.  Exact equality at
every time is unnecessary, which permits a faster cold-start buffer block. -/
theorem le_fixedObjectiveRate_of_limsup
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (i0 : I) (q : ℝ≥0∞)
    (hLimsup :
      limsup (fun n => asymptoticRoot (error i0 n) n) atTop = q) :
    q ≤ fixedObjectiveRate error := by
  rw [← hLimsup]
  exact le_iSup
    (fun i => limsup (fun n => asymptoticRoot (error i n) n) atTop) i0

/-- If every strictly larger factor admits an eventually uniform geometric
envelope, then the horizon-dependent rate is at most the endpoint.  This is
the exact limiting step used by strict frequency certificates; no singular
endpoint Lyapunov matrix is required. -/
theorem horizonDependentRate_le_of_all_strict_geometric
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (q : ℝ≥0∞)
    (hUpper : ∀ r, q < r → ∃ C : ℝ≥0∞,
      C ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ i, error i n ≤ C * r ^ n) :
    horizonDependentRate error ≤ q := by
  by_contra hNot
  have hStrict : q < horizonDependentRate error := lt_of_not_ge hNot
  obtain ⟨r, hqr, hrRate⟩ := exists_between hStrict
  obtain ⟨C, hC, hGeometric⟩ := hUpper r hqr
  have hRateLe : horizonDependentRate error ≤ r :=
    horizonDependentRate_le_of_eventually_geometric
      error C r hC hGeometric
  exact (not_lt_of_ge hRateLe) hrRate

/-- Generic endpoint matching theorem.  One fixed asymptotic witness and
uniform geometric estimates at every strictly larger factor force both
quantifier orders to equal the endpoint. -/
theorem exact_rates_of_limsup_and_all_strict_geometric
    {I : Type*} (error : I → ℕ → ℝ≥0∞) (q : ℝ≥0∞) (i0 : I)
    (hLower :
      limsup (fun n => asymptoticRoot (error i0 n) n) atTop = q)
    (hUpper : ∀ r, q < r → ∃ C : ℝ≥0∞,
      C ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ i, error i n ≤ C * r ^ n) :
    fixedObjectiveRate error = q ∧ horizonDependentRate error = q := by
  have hFixedHorizon := fixedObjectiveRate_le_horizonDependentRate error
  have hHorizonUpper :=
    horizonDependentRate_le_of_all_strict_geometric error q hUpper
  have hLowerFixed := le_fixedObjectiveRate_of_limsup error i0 q hLower
  constructor
  · exact le_antisymm (hFixedHorizon.trans hHorizonUpper) hLowerFixed
  · exact le_antisymm hHorizonUpper (hLowerFixed.trans hFixedHorizon)

end RateQuantifiers

end

end Lemmata.NesterovExactRate

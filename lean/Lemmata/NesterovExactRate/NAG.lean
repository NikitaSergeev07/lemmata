module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Interpolation, Fenchel regularity, and the unit-condition endpoint. -/
noncomputable section

section KappaOneEndpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map that is simultaneously one-Lipschitz and one-strongly monotone
has identity displacement between any two samples.  This is the rigidity
behind the exact `kappa = 1` endpoint. -/
theorem displacement_eq_of_oneLipschitz_oneStrongMonotone
    (x y gx gy : E)
    (hLipschitz : ‖gx - gy‖ ≤ ‖x - y‖)
    (hStrong : ‖x - y‖ ^ 2 ≤ inner ℝ (gx - gy) (x - y)) :
    gx - gy = x - y := by
  let dg := gx - gy
  let dx := x - y
  have hLipschitz' : ‖dg‖ ≤ ‖dx‖ := by simpa [dg, dx] using hLipschitz
  have hStrong' : ‖dx‖ ^ 2 ≤ inner ℝ dg dx := by simpa [dg, dx] using hStrong
  have hLipschitzSq : ‖dg‖ ^ 2 ≤ ‖dx‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg dg) (norm_nonneg dx)).mpr hLipschitz'
  have hStrongSymm : ‖dx‖ ^ 2 ≤ inner ℝ dx dg := by
    rw [real_inner_comm]
    exact hStrong'
  have hDifferenceNonpos : inner ℝ (dg - dx) (dg - dx) ≤ 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm,
      real_inner_self_eq_norm_sq]
    nlinarith
  have hDifferenceZero : inner ℝ (dg - dx) (dg - dx) = 0 :=
    le_antisymm hDifferenceNonpos real_inner_self_nonneg
  have hVectorZero : dg - dx = 0 :=
    inner_self_eq_zero.mp hDifferenceZero
  exact sub_eq_zero.mp hVectorZero

/-- With a zero gradient at the minimizer, one unit gradient step reaches it
exactly when `mu = L = 1`.  Standard NAG has zero momentum at this endpoint,
so every later iterate remains at the minimizer. -/
theorem nagKappaOneStep
    (x xStar gx gStar : E) (hStar : gStar = 0)
    (hLipschitz : ‖gx - gStar‖ ≤ ‖x - xStar‖)
    (hStrong : ‖x - xStar‖ ^ 2 ≤
      inner ℝ (gx - gStar) (x - xStar)) :
    x - gx = xStar := by
  have hDisplacement :=
    displacement_eq_of_oneLipschitz_oneStrongMonotone
      x xStar gx gStar hLipschitz hStrong
  rw [hStar, sub_zero] at hDisplacement
  rw [hDisplacement]
  abel

end KappaOneEndpoint

section InterpolationScaling

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ordered Taylor--Hendrickx--Glineur interpolation residual, written
with inner products so that scaled-isometry homogeneity is explicit. -/
def scInterpolationResidual (mu L : ℝ) (yi gi : E) (fi : ℝ)
    (yj gj : E) (fj : ℝ) : ℝ :=
  fj - fi + inner ℝ gj (yi - yj)
    + (1 / (2 * L)) * inner ℝ (gi - gj) (gi - gj)
    + (mu * L / (2 * (L - mu))) *
      inner ℝ ((yi - yj) - (1 / L) • (gi - gj))
        ((yi - yj) - (1 / L) • (gi - gj))

/-- The ordered interpolation residual is affine with slope `-1` in the
function value of its first sample. -/
theorem scInterpolationResidual_firstValue (mu L : ℝ)
    (yi gi : E) (fi fi' : ℝ) (yj gj : E) (fj : ℝ) :
    scInterpolationResidual mu L yi gi fi' yj gj fj =
      scInterpolationResidual mu L yi gi fi yj gj fj + fi - fi' := by
  simp only [scInterpolationResidual]
  ring

/-- The ordered interpolation residual is affine with slope `1` in the
function value of its second sample. -/
theorem scInterpolationResidual_secondValue (mu L : ℝ)
    (yi gi : E) (fi : ℝ) (yj gj : E) (fj fj' : ℝ) :
    scInterpolationResidual mu L yi gi fi yj gj fj' =
      scInterpolationResidual mu L yi gi fi yj gj fj + fj' - fj := by
  simp only [scInterpolationResidual]
  ring

/-- To certify both ordered interpolation inequalities for every first-sample
value in `[lo, hi]`, it is enough to check `lo` when that sample appears first
and `hi` when it appears second. -/
theorem scInterpolationResidual_nonpos_for_firstValue_band (mu L : ℝ)
    (yi gi : E) (yj gj : E) (fj lo hi fi : ℝ)
    (hlo : lo ≤ fi) (hhi : fi ≤ hi)
    (hForward : scInterpolationResidual mu L yi gi lo yj gj fj ≤ 0)
    (hReverse : scInterpolationResidual mu L yj gj fj yi gi hi ≤ 0) :
    scInterpolationResidual mu L yi gi fi yj gj fj ≤ 0 ∧
      scInterpolationResidual mu L yj gj fj yi gi fi ≤ 0 := by
  constructor
  · rw [scInterpolationResidual_firstValue mu L yi gi lo fi]
    linarith
  · rw [scInterpolationResidual_secondValue mu L yj gj fj yi gi hi fi]
    linarith

/-- After subtracting the `mu`-quadratic, conjugating, and subtracting the
`1 / (L - mu)`-quadratic, a smooth strongly convex interpolation residual is
exactly the violation of the corresponding affine-minorant inequality. The
reversed residual orientation is intentional: the minorant indexed by `j` is
evaluated at the dual sample indexed by `i`. -/
theorem scInterpolationResidual_eq_dualMinorantGap (mu L : ℝ)
    (hL : L ≠ 0) (hLmu : L - mu ≠ 0)
    (yi gi : E) (fi : ℝ) (yj gj : E) (fj : ℝ) :
    let si := gi - mu • yi
    let sj := gj - mu • yj
    let hi := fi - (mu / 2) * inner ℝ yi yi
    let hj := fj - (mu / 2) * inner ℝ yj yj
    let rj := yj - (1 / (L - mu)) • sj
    let vi := inner ℝ si yi - hi
      - (1 / (2 * (L - mu))) * inner ℝ si si
    let vj := inner ℝ sj yj - hj
      - (1 / (2 * (L - mu))) * inner ℝ sj sj
    scInterpolationResidual mu L yj gj fj yi gi fi =
      vj + inner ℝ rj (si - sj) - vi := by
  dsimp [scInterpolationResidual]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_comm]
  field_simp
  ring

/-- Ordered interpolation inequalities imply every transformed affine
minorant lies below every transformed sample value. This is the hypothesis
consumed by `countableSupremumInterpolatesSamples`. -/
theorem scInterpolationResiduals_imply_dualMinorantBounds (mu L : ℝ)
    (hL : L ≠ 0) (hLmu : L - mu ≠ 0)
    (y g : ℕ → E) (f : ℕ → ℝ)
    (hResidual : ∀ i j,
      scInterpolationResidual mu L (y i) (g i) (f i)
        (y j) (g j) (f j) ≤ 0) :
    let s : ℕ → E := fun i => g i - mu • y i
    let h : ℕ → ℝ := fun i =>
      f i - (mu / 2) * inner ℝ (y i) (y i)
    let r : ℕ → E := fun i => y i - (1 / (L - mu)) • s i
    let v : ℕ → ℝ := fun i => inner ℝ (s i) (y i) - h i
      - (1 / (2 * (L - mu))) * inner ℝ (s i) (s i)
    ∀ i j, v j + inner ℝ (r j) (s i - s j) ≤ v i := by
  dsimp
  intro i j
  have hij := hResidual j i
  rw [scInterpolationResidual_eq_dualMinorantGap mu L hL hLmu] at hij
  exact sub_nonpos.mp hij

/-- The transformed dual slope and value recover the original primal sample
and its value after the Fenchel and quadratic shifts. -/
theorem scDualSampleCoordinates (mu L : ℝ) (_hLmu : L - mu ≠ 0)
    (y g : E) (f : ℝ) :
    let s := g - mu • y
    let h := f - (mu / 2) * inner ℝ y y
    let r := y - (1 / (L - mu)) • s
    let v := inner ℝ s y - h -
      (1 / (2 * (L - mu))) * inner ℝ s s
    r + (1 / (L - mu)) • s = y ∧
      inner ℝ s (r + (1 / (L - mu)) • s) -
        (v + (1 / (2 * (L - mu))) * inner ℝ s s) = h := by
  dsimp
  constructor
  · abel
  · rw [sub_add_cancel]
    ring

/-- A `rho`-scaled isometry multiplies every ordered interpolation residual
by `rho` when the function values are scaled by the same factor. -/
theorem spiralInterpolationScaling (S : E →ₗ[ℝ] E) (rho mu L : ℝ)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (yi gi : E) (fi : ℝ) (yj gj : E) (fj : ℝ) :
    scInterpolationResidual mu L (S yi) (S gi) (rho * fi)
        (S yj) (S gj) (rho * fj) =
      rho * scInterpolationResidual mu L yi gi fi yj gj fj := by
  simp only [scInterpolationResidual, ← S.map_sub, ← S.map_smul]
  rw [hS, hS, hS]
  ring

/-- Shifting both sample indices by `k` multiplies their interpolation
residual by `rho^k` along an exact scaled-isometry orbit. -/
theorem spiralInterpolation_shift (S : E →ₗ[ℝ] E) (rho mu L : ℝ)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (y g : ℕ → E) (f : ℕ → ℝ)
    (hY : ∀ n, y (n + 1) = S (y n))
    (hG : ∀ n, g (n + 1) = S (g n))
    (hF : ∀ n, f (n + 1) = rho * f n) :
    ∀ i j k,
      scInterpolationResidual mu L
          (y (i + k)) (g (i + k)) (f (i + k))
          (y (j + k)) (g (j + k)) (f (j + k)) =
        rho ^ k * scInterpolationResidual mu L
          (y i) (g i) (f i) (y j) (g j) (f j) := by
  intro i j k
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [Nat.add_succ]
      rw [hY, hG, hF, hY, hG, hF]
      rw [spiralInterpolationScaling S rho mu L hS]
      rw [ih]
      rw [pow_succ]
      ring

/-- Along a scaled-isometry orbit, the ordered interpolation residual from an
orbit sample to the fixed zero sample scales by `rho^k`. -/
theorem spiralInterpolation_to_origin_shift
    (S : E →ₗ[ℝ] E) (rho mu L : ℝ)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (y g : ℕ → E) (f : ℕ → ℝ)
    (hY : ∀ n, y (n + 1) = S (y n))
    (hG : ∀ n, g (n + 1) = S (g n))
    (hF : ∀ n, f (n + 1) = rho * f n) :
    ∀ k,
      scInterpolationResidual mu L
          (y k) (g k) (f k) 0 0 0 =
        rho ^ k * scInterpolationResidual mu L
          (y 0) (g 0) (f 0) 0 0 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [hY, hG, hF]
      have hScale :=
        spiralInterpolationScaling S rho mu L hS
          (y k) (g k) (f k) 0 0 0
      simp only [map_zero, mul_zero] at hScale
      rw [hScale, ih, pow_succ]
      ring

/-- The reversed residual, from the fixed zero sample to an orbit sample,
obeys the same scaling law. -/
theorem spiralInterpolation_from_origin_shift
    (S : E →ₗ[ℝ] E) (rho mu L : ℝ)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (y g : ℕ → E) (f : ℕ → ℝ)
    (hY : ∀ n, y (n + 1) = S (y n))
    (hG : ∀ n, g (n + 1) = S (g n))
    (hF : ∀ n, f (n + 1) = rho * f n) :
    ∀ k,
      scInterpolationResidual mu L
          0 0 0 (y k) (g k) (f k) =
        rho ^ k * scInterpolationResidual mu L
          0 0 0 (y 0) (g 0) (f 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [hY, hG, hF]
      have hScale :=
        spiralInterpolationScaling S rho mu L hS
          0 0 0 (y k) (g k) (f k)
      simp only [map_zero, mul_zero] at hScale
      rw [hScale, ih, pow_succ]
      ring

/-- The two base inequalities against the optimum sample `(0,0,0)` imply
all optimum/orbit inequalities on a nonnegatively scaled spiral. -/
theorem spiralInterpolation_origin_nonpos
    (S : E →ₗ[ℝ] E) (rho mu L : ℝ) (hRho : 0 ≤ rho)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (y g : ℕ → E) (f : ℕ → ℝ)
    (hY : ∀ n, y (n + 1) = S (y n))
    (hG : ∀ n, g (n + 1) = S (g n))
    (hF : ∀ n, f (n + 1) = rho * f n)
    (hToOrigin : scInterpolationResidual mu L
      (y 0) (g 0) (f 0) 0 0 0 ≤ 0)
    (hFromOrigin : scInterpolationResidual mu L
      0 0 0 (y 0) (g 0) (f 0) ≤ 0) :
    (∀ k, scInterpolationResidual mu L
        (y k) (g k) (f k) 0 0 0 ≤ 0) ∧
      ∀ k, scInterpolationResidual mu L
        0 0 0 (y k) (g k) (f k) ≤ 0 := by
  constructor
  · intro k
    rw [spiralInterpolation_to_origin_shift S rho mu L hS y g f hY hG hF]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hRho k) hToOrigin
  · intro k
    rw [spiralInterpolation_from_origin_shift S rho mu L hS y g f hY hG hF]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hRho k) hFromOrigin

/-- Forward and reverse base-lag inequalities imply every ordered
interpolation inequality on a nonnegatively scaled spiral. -/
theorem spiralInterpolation_nonpos_of_base
    (S : E →ₗ[ℝ] E) (rho mu L : ℝ) (hRho : 0 ≤ rho)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (y g : ℕ → E) (f : ℕ → ℝ)
    (hY : ∀ n, y (n + 1) = S (y n))
    (hG : ∀ n, g (n + 1) = S (g n))
    (hF : ∀ n, f (n + 1) = rho * f n)
    (hForward : ∀ lag,
      scInterpolationResidual mu L
        (y 0) (g 0) (f 0) (y lag) (g lag) (f lag) ≤ 0)
    (hReverse : ∀ lag,
      scInterpolationResidual mu L
        (y lag) (g lag) (f lag) (y 0) (g 0) (f 0) ≤ 0) :
    ∀ i j,
      scInterpolationResidual mu L
        (y i) (g i) (f i) (y j) (g j) (f j) ≤ 0 := by
  intro i j
  rcases le_total i j with hij | hji
  · obtain ⟨lag, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [show i + lag = lag + i by omega]
    have hShift :=
      spiralInterpolation_shift S rho mu L hS y g f hY hG hF 0 lag i
    simp only [Nat.zero_add] at hShift
    rw [hShift]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hRho i) (hForward lag)
  · obtain ⟨lag, rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [show j + lag = lag + j by omega]
    have hShift :=
      spiralInterpolation_shift S rho mu L hS y g f hY hG hF lag 0 j
    simp only [Nat.zero_add] at hShift
    rw [hShift]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hRho j) (hReverse lag)

/-- A negative anchor and a uniform error bound smaller than its margin make
every member of the bounded tail strictly negative. -/
theorem strict_negative_tail_of_anchor_bound
    (residual : ℕ → ℝ) (anchor bound : ℝ) (start : ℕ)
    (hMargin : bound < -anchor)
    (hError : ∀ k, start ≤ k → |residual k - anchor| ≤ bound) :
    ∀ k, start ≤ k → residual k < 0 := by
  intro k hk
  have hUpper : residual k - anchor ≤ bound :=
    (le_abs_self (residual k - anchor)).trans (hError k hk)
  linarith

/-- The same scaled-isometry hypothesis gives the one-step squared-norm
contraction used to read the spiral's convergence factor. -/
theorem spiralNormSqScaling (S : E →ₗ[ℝ] E) (rho : ℝ)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y) (x : E) :
    ‖S x‖ ^ 2 = rho * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hS, real_inner_self_eq_norm_sq]

/-- Iterating a `rho`-scaled isometry gives an exact `rho^n` squared-norm
profile.  This packages the lower witness after its cold-start step without
any limiting argument. -/
theorem spiralTrajectoryNormSq (S : E →ₗ[ℝ] E) (rho : ℝ)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (x : ℕ → E) (hStep : ∀ n, x (n + 1) = S (x n)) :
    ∀ n, ‖x n‖ ^ 2 = rho ^ n * ‖x 0‖ ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hStep, spiralNormSqScaling S rho hS, ih]
      ring

/-- If the initial point is nonzero, the same trajectory has normalized
squared error exactly `rho^n` at every time, including the prefix time zero. -/
theorem spiralTrajectoryNormalizedNormSq (S : E →ₗ[ℝ] E) (rho : ℝ)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (x : ℕ → E) (hStep : ∀ n, x (n + 1) = S (x n))
    (hInitial : ‖x 0‖ ≠ 0) :
    ∀ n, ‖x n‖ ^ 2 / ‖x 0‖ ^ 2 = rho ^ n := by
  intro n
  rw [spiralTrajectoryNormSq S rho hS x hStep]
  field_simp

/-- The normalized spiral error, embedded in `ℝ≥0∞`, is exactly the
geometric sequence consumed by the asymptotic lower-bound theorem. -/
theorem spiralTrajectoryENNRealError (S : E →ₗ[ℝ] E) (rho : ℝ)
    (hRho : 0 ≤ rho)
    (hS : ∀ x y, inner ℝ (S x) (S y) = rho * inner ℝ x y)
    (x : ℕ → E) (hStep : ∀ n, x (n + 1) = S (x n))
    (hInitial : ‖x 0‖ ≠ 0) :
    ∀ n, ENNReal.ofReal (‖x n‖ ^ 2 / ‖x 0‖ ^ 2) =
      ENNReal.ofReal rho ^ n := by
  intro n
  rw [spiralTrajectoryNormalizedNormSq S rho hS x hStep hInitial]
  exact ENNReal.ofReal_pow hRho n

end InterpolationScaling

section CountableInterpolation

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The enumeration `0 = optimum`, `1 = cold-start prefix`, and
`k + 2 = orbit sample k` has no hidden pair category.  This packages the
case split used when feeding the checked NAG data to countable interpolation. -/
theorem pairwise_of_optimum_prefix_orbit (R : ℕ → ℕ → Prop)
    (h00 : R 0 0) (h01 : R 0 1) (h10 : R 1 0) (h11 : R 1 1)
    (h0o : ∀ k, R 0 (k + 2)) (ho0 : ∀ k, R (k + 2) 0)
    (h1o : ∀ k, R 1 (k + 2)) (ho1 : ∀ k, R (k + 2) 1)
    (hoo : ∀ k l, R (k + 2) (l + 2)) :
    ∀ i j, R i j := by
  have classify (n : ℕ) : n = 0 ∨ n = 1 ∨ ∃ k, n = k + 2 := by
    by_cases h0 : n = 0
    · exact Or.inl h0
    by_cases h1 : n = 1
    · exact Or.inr (Or.inl h1)
    · right
      right
      refine ⟨n - 2, ?_⟩
      omega
  intro i j
  rcases classify i with rfl | rfl | ⟨k, rfl⟩
  · rcases classify j with rfl | rfl | ⟨l, rfl⟩
    · exact h00
    · exact h01
    · exact h0o l
  · rcases classify j with rfl | rfl | ⟨l, rfl⟩
    · exact h10
    · exact h11
    · exact h1o l
  · rcases classify j with rfl | rfl | ⟨l, rfl⟩
    · exact ho0 k
    · exact ho1 k
    · exact hoo k l

/-- Uniform bounds on the slopes and intercepts make a countable family of
affine minorants pointwise bounded above. -/
theorem affineMinorantsBddAbove (z r : ℕ → E) (v : ℕ → ℝ) (R C : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (x : E) :
    BddAbove (Set.range fun j => v j + inner ℝ (r j) (x - z j)) := by
  refine ⟨C + R * ‖x‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  calc
    v j + inner ℝ (r j) (x - z j) =
        (v j - inner ℝ (r j) (z j)) + inner ℝ (r j) x := by
          rw [inner_sub_right]
          ring
    _ ≤ C + ‖r j‖ * ‖x‖ :=
      add_le_add (hC j) (real_inner_le_norm (r j) x)
    _ ≤ C + R * ‖x‖ :=
      add_le_add (le_refl C)
        (mul_le_mul_of_nonneg_right (hR j) (norm_nonneg x))

/-- The countable supremum of a pointwise bounded family of continuous affine
minorants is lower semicontinuous. -/
theorem affineMinorantSupLowerSemicontinuous
    (z r : ℕ → E) (v : ℕ → ℝ) (R C : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C) :
    LowerSemicontinuous
      (fun x => ⨆ j, v j + inner ℝ (r j) (x - z j)) := by
  apply lowerSemicontinuous_ciSup
    (affineMinorantsBddAbove z r v R C hR hC)
  intro j
  apply Continuous.lowerSemicontinuous
  fun_prop

/-- The pointwise bounded countable supremum of affine minorants is convex on
the whole space. -/
theorem affineMinorantSupConvexOn
    (z r : ℕ → E) (v : ℕ → ℝ) (R C : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C) :
    ConvexOn ℝ Set.univ
      (fun x => ⨆ j, v j + inner ℝ (r j) (x - z j)) := by
  let hBound := affineMinorantsBddAbove z r v R C hR hC
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply ciSup_le
  intro j
  calc
    v j + inner ℝ (r j) (a • x + b • y - z j) =
        a * (v j + inner ℝ (r j) (x - z j))
          + b * (v j + inner ℝ (r j) (y - z j)) := by
            have hb_eq : b = 1 - a := by linarith
            rw [hb_eq]
            simp only [inner_sub_right, inner_add_right, inner_smul_right]
            ring
    _ ≤ a * (⨆ j, v j + inner ℝ (r j) (x - z j))
          + b * (⨆ j, v j + inner ℝ (r j) (y - z j)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (le_ciSup (hBound x) j) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (hBound y) j) hb)

/-- Every member of a pointwise bounded affine family lies below its
countable supremum. At an interpolated sample this is the supporting-affine
inequality that represents the prescribed subgradient. -/
theorem affineMinorant_le_sup
    (z r : ℕ → E) (v : ℕ → ℝ) (R C : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (i : ℕ) (x : E) :
    v i + inner ℝ (r i) (x - z i) ≤
      (⨆ j, v j + inner ℝ (r j) (x - z j)) :=
  le_ciSup (affineMinorantsBddAbove z r v R C hR hC x) i

end CountableInterpolation

section CountableSupremum

variable {E : Type*}

/-- If every affine minorant lies below the prescribed value at every sample,
and the sample's own minorant attains that value, their countable supremum
interpolates all samples exactly. -/
theorem countableSupremumInterpolatesSamples
    (a : ℕ → E → ℝ) (z : ℕ → E) (v : ℕ → ℝ)
    (hBounded : ∀ x, BddAbove (Set.range fun j => a j x))
    (hUpper : ∀ i j, a j (z i) ≤ v i)
    (hExact : ∀ i, a i (z i) = v i) :
    ∀ i, (⨆ j, a j (z i)) = v i := by
  intro i
  apply le_antisymm
  · exact ciSup_le fun j => hUpper i j
  · rw [← hExact i]
    exact le_ciSup (hBounded (z i)) i

end CountableSupremum

section CountableAffineInterpolation

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniformly bounded affine minorants that satisfy all pairwise sample
inequalities interpolate the samples through their countable supremum. -/
theorem countableAffineMinorantsInterpolate
    (z r : ℕ → E) (v : ℕ → ℝ) (R C : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hUpper : ∀ i j,
      v j + inner ℝ (r j) (z i - z j) ≤ v i) :
    ∀ i,
      (⨆ j, v j + inner ℝ (r j) (z i - z j)) = v i := by
  apply countableSupremumInterpolatesSamples
    (fun j x => v j + inner ℝ (r j) (x - z j)) z v
    (affineMinorantsBddAbove z r v R C hR hC)
    hUpper
  intro i
  simp

end CountableAffineInterpolation

section ConjugateBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology

/-- One affine lower minorant plus a positive quadratic makes every
real-valued Fenchel family bounded above. This is the coercivity step needed
before taking the real supremum in `realFenchelSupremumInterpolatesSamples`. -/
theorem fenchelFamilyBddAboveOfQuadraticMinorant
    (hstar : E → ℝ) (D : ℝ) (hD : 0 < D) (v : ℝ) (r z0 : E)
    (hLower : ∀ z,
      v + inner ℝ r (z - z0) +
        (1 / (2 * D)) * inner ℝ z z ≤ hstar z)
    (x : E) :
    BddAbove (Set.range fun z : E => inner ℝ z x - hstar z) := by
  let w := x - r
  refine ⟨-v + inner ℝ r z0 + (D / 2) * inner ℝ w w, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hComplete :
      inner ℝ z w - (1 / (2 * D)) * inner ℝ z z =
        (D / 2) * inner ℝ w w -
          (1 / (2 * D)) * inner ℝ (z - D • w) (z - D • w) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial, real_inner_comm]
    field_simp
    ring
  have hCoefficient : 0 ≤ 1 / (2 * D) := by positivity
  have hSquare : 0 ≤ inner ℝ (z - D • w) (z - D • w) := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  calc
    inner ℝ z x - hstar z ≤
        inner ℝ z x -
          (v + inner ℝ r (z - z0) +
            (1 / (2 * D)) * inner ℝ z z) :=
      sub_le_sub_left (hLower z) _
    _ = -v + inner ℝ r z0 +
        (inner ℝ z w - (1 / (2 * D)) * inner ℝ z z) := by
      simp only [w, inner_sub_right]
      rw [real_inner_comm r z]
      ring
    _ = -v + inner ℝ r z0 +
        ((D / 2) * inner ℝ w w -
          (1 / (2 * D)) * inner ℝ (z - D • w) (z - D • w)) := by
      rw [hComplete]
    _ ≤ -v + inner ℝ r z0 + (D / 2) * inner ℝ w w := by
      nlinarith [mul_nonneg hCoefficient hSquare]

/-- The bounded countable affine supremum, after adding a positive quadratic,
has a finite real-valued Fenchel supremum at every primal point. -/
theorem countableQuadraticFenchelFamilyBddAbove
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hD : 0 < D) :
    ∀ x,
      BddAbove (Set.range fun w : E =>
        inner ℝ w x -
          ((⨆ j, v j + inner ℝ (r j) (w - z j)) +
            (1 / (2 * D)) * inner ℝ w w)) := by
  intro x
  apply fenchelFamilyBddAboveOfQuadraticMinorant
    (hstar := fun w =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w)
    D hD (v 0) (r 0) (z 0)
  intro w
  simpa [add_comm] using
    add_le_add_right
      (affineMinorant_le_sup z r v R C hR hC 0 w)
      ((1 / (2 * D)) * inner ℝ w w)

/-- If a real-valued Fenchel supremum is bounded above and a prescribed dual
sample attains the common upper bound, then the conjugate interpolates the
corresponding primal sample value exactly. -/
theorem realFenchelSupremumInterpolatesSamples
    (hstar : E → ℝ) (y z : ℕ → E) (h : ℕ → ℝ)
    (hBounded : ∀ x,
      BddAbove (Set.range fun w : E => inner ℝ w x - hstar w))
    (hUpper : ∀ i w, inner ℝ w (y i) - hstar w ≤ h i)
    (hExact : ∀ i,
      inner ℝ (z i) (y i) - hstar (z i) = h i) :
    ∀ i,
      sSup (Set.range fun w : E => inner ℝ w (y i) - hstar w) = h i := by
  intro i
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨w, rfl⟩
    exact hUpper i w
  · rw [← hExact i]
    exact le_csSup (hBounded (y i)) ⟨z i, rfl⟩

/-- If the real-valued Fenchel supremum is attained at `z` for the primal
point `y`, then the affine function with slope `z` supports the conjugate at
`y`. Thus, once differentiability of the conjugate is supplied, its gradient
at `y` is forced to be `z`. -/
theorem realFenchelSupremumSupportsAtAttainer
    (hstar : E → ℝ) (y z : E)
    (hBounded : ∀ x,
      BddAbove (Set.range fun w : E => inner ℝ w x - hstar w))
    (hExact :
      sSup (Set.range fun w : E => inner ℝ w y - hstar w) =
        inner ℝ z y - hstar z) :
    ∀ x,
      sSup (Set.range fun w : E => inner ℝ w y - hstar w) +
          inner ℝ z (x - y) ≤
        sSup (Set.range fun w : E => inner ℝ w x - hstar w) := by
  intro x
  rw [hExact]
  calc
    (inner ℝ z y - hstar z) + inner ℝ z (x - y) =
        inner ℝ z x - hstar z := by
      rw [inner_sub_right]
      ring
    _ ≤ sSup (Set.range fun w : E => inner ℝ w x - hstar w) :=
      le_csSup (hBounded x) ⟨z, rfl⟩

/-- A pointwise finite real Fenchel supremum is convex. This records directly
the convexity fact needed when the primal `mu`-quadratic is restored. -/
theorem realFenchelSupremumConvexOn
    (hstar : E → ℝ)
    (hBounded : ∀ x,
      BddAbove (Set.range fun w : E ↦ inner ℝ w x - hstar w)) :
    ConvexOn ℝ Set.univ
      (fun x ↦ sSup (Set.range fun w : E ↦ inner ℝ w x - hstar w)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  have hx := le_csSup (hBounded x) ⟨w, rfl⟩
  have hy := le_csSup (hBounded y) ⟨w, rfl⟩
  have hid :
      inner ℝ w (a • x + b • y) - hstar w =
        a * (inner ℝ w x - hstar w) +
          b * (inner ℝ w y - hstar w) := by
    simp only [inner_add_right, inner_smul_right]
    calc
      a * inner ℝ w x + b * inner ℝ w y - hstar w =
          a * inner ℝ w x + b * inner ℝ w y -
            (a + b) * hstar w := by rw [hab]; ring
      _ = a * (inner ℝ w x - hstar w) +
          b * (inner ℝ w y - hstar w) := by ring
  change inner ℝ w (a • x + b • y) - hstar w ≤ _
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)

/-- A supporting slope of a differentiable real-valued function is its
gradient. This is Fermat's theorem applied to the function after subtracting
the supporting affine form. -/
theorem supportSlope_eq_gradient
    [CompleteSpace E]
    (f : E → ℝ) (y z grad : E)
    (hsupport : ∀ x, f y + inner ℝ z (x - y) ≤ f x)
    (hgrad : HasGradientAt f grad y) :
    z = grad := by
  let g := fun x : E => f x - inner ℝ z (x - y)
  have ha : HasFDerivAt (fun x : E => inner ℝ z (x - y)) (innerSL ℝ z) y := by
    simpa only [inner_sub_right, innerSL_apply_apply] using
      (innerSL ℝ z).hasFDerivAt.sub_const (inner ℝ z y)
  have hg : HasFDerivAt g (innerSL ℝ grad - innerSL ℝ z) y :=
    hgrad.hasFDerivAt.sub ha
  have hmin : IsLocalMin g y := by
    apply ((isMinOn_univ_iff).2 ?_).isLocalMin
      (isOpen_univ.mem_nhds (Set.mem_univ y))
    intro x
    dsimp [g]
    rw [sub_self, inner_zero_right, sub_zero]
    exact (le_sub_iff_add_le).2 (hsupport x)
  have hz : innerSL ℝ grad - innerSL ℝ z = 0 :=
    hmin.hasFDerivAt_eq_zero hg
  exact (innerSL_inj.mp (sub_eq_zero.mp hz)).symm

open Asymptotics in
/-- A selector of globally strongly supporting points is `1 / m`-Lipschitz.
This is the strong monotonicity argument for the inverse subgradient map. -/
theorem strongSupportMap_lipschitz
    (h : E → ℝ) (m : ℝ) (arg : E → E) (hm : 0 < m)
    (hsupport : ∀ x w,
      h (arg x) + inner ℝ x (w - arg x) +
          (m / 2) * ‖w - arg x‖ ^ 2 ≤ h w) :
    LipschitzWith (Real.toNNReal (1 / m)) arg := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal (1 / m) (one_div_pos.mpr hm).le]
  simp only [dist_eq_norm]
  have hx := hsupport x (arg y)
  have hy := hsupport y (arg x)
  have hnorm : ‖arg y - arg x‖ = ‖arg x - arg y‖ := norm_sub_rev _ _
  have hmono :
      m * ‖arg x - arg y‖ ^ 2 ≤
        inner ℝ (x - y) (arg x - arg y) := by
    rw [hnorm] at hx
    simp only [inner_sub_left, inner_sub_right] at hx hy ⊢
    nlinarith
  have hcs := real_inner_le_norm (x - y) (arg x - arg y)
  have hproduct :
      m * ‖arg x - arg y‖ ^ 2 ≤
        ‖x - y‖ * ‖arg x - arg y‖ := hmono.trans hcs
  by_cases hz : ‖arg x - arg y‖ = 0
  · rw [hz]
    positivity
  · have ha : 0 < ‖arg x - arg y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hlinear : m * ‖arg x - arg y‖ ≤ ‖x - y‖ := by
      by_contra hnot
      have hpos :
          0 < (m * ‖arg x - arg y‖ - ‖x - y‖) *
            ‖arg x - arg y‖ :=
        mul_pos (sub_pos.mpr (lt_of_not_ge hnot)) ha
      nlinarith
    have hdiv : ‖arg x - arg y‖ ≤ ‖x - y‖ / m :=
      (le_div_iff₀ hm).2 (by simpa [mul_comm] using hlinear)
    simpa [div_eq_mul_inv, one_div, mul_comm] using hdiv

open Asymptotics in
/-- A globally strongly supporting selector is the gradient of its attained
Fenchel-value function. Together with `strongSupportMap_lipschitz`, this proves
the differentiability and Lipschitz-gradient part of the conjugacy theorem
once existence of a support point for every slope is supplied. -/
theorem strongSupportMap_hasGradientAt
    [CompleteSpace E]
    (h : E → ℝ) (m : ℝ) (arg : E → E) (hm : 0 < m)
    (hsupport : ∀ x w,
      h (arg x) + inner ℝ x (w - arg x) +
          (m / 2) * ‖w - arg x‖ ^ 2 ≤ h w)
    (x : E) :
    HasGradientAt (fun y => inner ℝ (arg y) y - h (arg y)) (arg x) x := by
  rw [hasGradientAt_iff_isLittleO]
  have hlip := strongSupportMap_lipschitz h m arg hm hsupport
  have hbig :
      (fun y =>
        (inner ℝ (arg y) y - h (arg y)) -
          (inner ℝ (arg x) x - h (arg x)) -
            inner ℝ (arg x) (y - x)) =O[nhds x]
        fun y => ‖y - x‖ ^ 2 := by
    apply IsBigO.of_bound (1 / m)
    apply Filter.Eventually.of_forall
    intro y
    have hx := hsupport x (arg y)
    have hy := hsupport y (arg x)
    let rem :=
      (inner ℝ (arg y) y - h (arg y)) -
        (inner ℝ (arg x) x - h (arg x)) -
          inner ℝ (arg x) (y - x)
    have hremLower : 0 ≤ rem := by
      dsimp [rem]
      rw [inner_sub_right, real_inner_comm (arg x) y,
        real_inner_comm (arg y) y] at hy
      rw [inner_sub_right]
      have hsquare : 0 ≤ (m / 2) * ‖arg x - arg y‖ ^ 2 := by positivity
      nlinarith
    have hremUpper :
        rem ≤ inner ℝ (arg y - arg x) (y - x) := by
      dsimp [rem]
      rw [inner_sub_right, real_inner_comm (arg y) x,
        real_inner_comm (arg x) x] at hx
      simp only [inner_sub_left, inner_sub_right]
      have hsquare : 0 ≤ (m / 2) * ‖arg y - arg x‖ ^ 2 := by positivity
      nlinarith
    have hcs := real_inner_le_norm (arg y - arg x) (y - x)
    have hlipxy : ‖arg y - arg x‖ ≤ (1 / m) * ‖y - x‖ := by
      have hdist := hlip.dist_le_mul y x
      rw [Real.coe_toNNReal (1 / m) (one_div_pos.mpr hm).le] at hdist
      simpa only [dist_eq_norm] using hdist
    have hbound : rem ≤ (1 / m) * ‖y - x‖ ^ 2 := by
      calc
        rem ≤ inner ℝ (arg y - arg x) (y - x) := hremUpper
        _ ≤ ‖arg y - arg x‖ * ‖y - x‖ := hcs
        _ ≤ ((1 / m) * ‖y - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hlipxy (norm_nonneg _)
        _ = (1 / m) * ‖y - x‖ ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg hremLower]
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hbound
  exact hbig.trans_isLittleO (isLittleO_pow_sub_sub x one_lt_two)

/-- A supporting point attains the real Fenchel supremum. Unlike the earlier
sample theorem, boundedness of the Fenchel family is derived directly from
the support inequality. -/
theorem realFenchelSupremum_eq_atSupport
    (h : E → ℝ) (x z : E)
    (hsupport : ∀ w, h z + inner ℝ x (w - z) ≤ h w) :
    sSup (Set.range fun w : E => inner ℝ w x - h w) =
      inner ℝ z x - h z := by
  have hUpper : ∀ w, inner ℝ w x - h w ≤ inner ℝ z x - h z := by
    intro w
    have hs := hsupport w
    rw [inner_sub_right, real_inner_comm w x, real_inner_comm z x] at hs
    linarith
  have hBounded : BddAbove (Set.range fun w : E => inner ℝ w x - h w) := by
    exact ⟨inner ℝ z x - h z, Set.forall_mem_range.2 hUpper⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨w, rfl⟩
    exact hUpper w
  · exact le_csSup hBounded ⟨z, rfl⟩

/-- If every slope admits a globally `m`-strong supporting point, the real
Fenchel supremum is everywhere differentiable and its gradient selector is
`1 / m`-Lipschitz. This isolates existence of those supporting points as the
only remaining analytic step in the conjugacy bridge. -/
theorem realFenchelSupremumRegularOfStrongSupportExists
    [CompleteSpace E]
    (h : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hexists : ∀ x, ∃ z, ∀ w,
      h z + inner ℝ x (w - z) + (m / 2) * ‖w - z‖ ^ 2 ≤ h w) :
    ∃ arg : E → E,
      LipschitzWith (Real.toNNReal (1 / m)) arg ∧
      ∀ x, HasGradientAt
        (fun y => sSup (Set.range fun w : E => inner ℝ w y - h w))
        (arg x) x := by
  classical
  let arg : E → E := fun x => (hexists x).choose
  have hsupport : ∀ x w,
      h (arg x) + inner ℝ x (w - arg x) +
          (m / 2) * ‖w - arg x‖ ^ 2 ≤ h w := by
    intro x
    exact (hexists x).choose_spec
  refine ⟨arg, strongSupportMap_lipschitz h m arg hm hsupport, ?_⟩
  have heq :
      (fun y => sSup (Set.range fun w : E => inner ℝ w y - h w)) =
        fun y => inner ℝ (arg y) y - h (arg y) := by
    funext y
    apply realFenchelSupremum_eq_atSupport
    intro w
    have hs := hsupport y w
    have hsquare : 0 ≤ (m / 2) * ‖w - arg y‖ ^ 2 := by positivity
    linarith
  intro x
  rw [heq]
  exact strongSupportMap_hasGradientAt h m arg hm hsupport x

/-- A global minimizer of a strongly convex function satisfies the sharp
quadratic-growth inequality. -/
theorem strongConvexOn_quadraticGrowth_of_isMinOn
    (f : E → ℝ) (m : ℝ) (z : E)
    (hf : StrongConvexOn Set.univ m f)
    (hmin : IsMinOn f Set.univ z) :
    ∀ w, f z + (m / 2) * ‖w - z‖ ^ 2 ≤ f w := by
  intro w
  let A := (m / 2) * ‖w - z‖ ^ 2
  let B := f w - f z
  have hB : 0 ≤ B := by
    dsimp [B]
    exact sub_nonneg.mpr (hmin (Set.mem_univ w))
  by_contra hnot
  have hBA : B < A := by
    dsimp [A, B] at hnot ⊢
    linarith
  have hA : 0 < A := hB.trans_lt hBA
  let t := (A - B) / (2 * A)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_one (by positivity)).2
    nlinarith
  have hstrong : ∀ ⦃x⦄, x ∈ Set.univ → ∀ ⦃y⦄, y ∈ Set.univ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤
          a • f x + b • f y - a * b * ((m / 2) * ‖x - y‖ ^ 2) := hf.2
  have hconv := hstrong (x := z) (Set.mem_univ z) (y := w) (Set.mem_univ w)
      (a := 1 - t) (b := t) (sub_nonneg.mpr ht1.le) ht.le (by ring)
  have hmid := hmin (Set.mem_univ ((1 - t) • z + t • w))
  change f z ≤ f ((1 - t) • z + t • w) at hmid
  rw [norm_sub_rev z w] at hconv
  simp only [smul_eq_mul] at hconv
  have hscaled : (1 - t) * t * A ≤ t * B := by
    dsimp [A, B]
    linarith
  have hdivide : (1 - t) * A ≤ B := by
    nlinarith [mul_pos ht hA]
  dsimp [t] at hdivide
  field_simp at hdivide
  nlinarith

/-- Subtracting a continuous linear inner-product functional preserves the
strong-convexity modulus. -/
theorem StrongConvexOn.sub_inner
    (h : E → ℝ) (m : ℝ) (x : E)
    (hh : StrongConvexOn Set.univ m h) :
    StrongConvexOn Set.univ m (fun z => h z - inner ℝ z x) := by
  refine ⟨hh.1, ?_⟩
  intro z hz w hw a b ha hb hab
  have hs := hh.2 hz hw ha hb hab
  simp only [smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial]
  simp only [smul_eq_mul] at hs
  nlinarith

/-- A minimizer after subtracting a linear functional is a global strong
support point of the original function. -/
theorem StrongConvexOn.strongSupport_of_isMinOn_subInner
    (h : E → ℝ) (m : ℝ) (x z : E)
    (hh : StrongConvexOn Set.univ m h)
    (hmin : IsMinOn (fun w => h w - inner ℝ w x) Set.univ z) :
    ∀ w,
      h z + inner ℝ x (w - z) + (m / 2) * ‖w - z‖ ^ 2 ≤ h w := by
  have hgrowth := strongConvexOn_quadraticGrowth_of_isMinOn
    (fun w => h w - inner ℝ w x) m z (StrongConvexOn.sub_inner h m x hh) hmin
  intro w
  have hw := hgrowth w
  rw [inner_sub_right, real_inner_comm w x, real_inner_comm z x]
  linarith

/-- A continuous strongly convex function whose linear perturbations are
coercive has a global strong support point for every slope. -/
theorem strongSupportExists_of_continuous_coercive
    (h : E → ℝ) (m : ℝ)
    (hh : StrongConvexOn Set.univ m h)
    (hcont : Continuous h)
    (hcoercive : ∀ x,
      ∀ᶠ w in cocompact E,
        h 0 - inner ℝ 0 x ≤ h w - inner ℝ w x) :
    ∀ x, ∃ z, ∀ w,
      h z + inner ℝ x (w - z) + (m / 2) * ‖w - z‖ ^ 2 ≤ h w := by
  intro x
  have hqcont : ContinuousOn (fun w => h w - inner ℝ w x) Set.univ := by
    fun_prop
  have haway :
      ∀ᶠ w in cocompact E ⊓ Filter.principal Set.univ,
        h 0 - inner ℝ 0 x ≤ h w - inner ℝ w x := by
    simpa using hcoercive x
  obtain ⟨z, hz, hmin⟩ := hqcont.exists_isMinOn'
    isClosed_univ (Set.mem_univ (0 : E)) haway
  exact ⟨z, StrongConvexOn.strongSupport_of_isMinOn_subInner h m x z hh hmin⟩

/-- A positive quadratic lower minorant makes every linear perturbation
eventually no smaller than its value at the origin. -/
theorem eventually_sub_inner_ge_of_quadraticMinorant
    [ProperSpace E]
    (h : E → ℝ) (c v : ℝ) (r z0 : E) (hc : 0 < c)
    (hLower : ∀ w,
      v + inner ℝ r (w - z0) + c * ‖w‖ ^ 2 ≤ h w)
    (x : E) :
    ∀ᶠ w in cocompact E,
      h 0 - inner ℝ 0 x ≤ h w - inner ℝ w x := by
  let K := v - inner ℝ r z0
  let q0 := h 0 - inner ℝ 0 x
  let b := ‖r - x‖
  let M := |q0 - K| + 1
  let R := max 1 ((b + M) / c)
  have hevent : ∀ᶠ w in cocompact E, R ≤ ‖w‖ :=
    (tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R))
  filter_upwards [hevent] with w hw
  have ht1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hratio : (b + M) / c ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hlinear : b + M ≤ c * ‖w‖ := by
    have := (div_le_iff₀ hc).1 hratio
    simpa [mul_comm] using this
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hgap : M ≤ c * ‖w‖ ^ 2 - b * ‖w‖ := by
    have hcb : M ≤ c * ‖w‖ - b := by linarith
    calc
      M = 1 * M := by ring
      _ ≤ ‖w‖ * M := mul_le_mul_of_nonneg_right ht1 hMpos.le
      _ ≤ ‖w‖ * (c * ‖w‖ - b) :=
        mul_le_mul_of_nonneg_left hcb (norm_nonneg _)
      _ = c * ‖w‖ ^ 2 - b * ‖w‖ := by ring
  have hK : q0 < K + M := by
    have habs := le_abs_self (q0 - K)
    dsimp [M]
    linarith
  have hinner : -b * ‖w‖ ≤ inner ℝ (r - x) w := by
    have hcs := abs_real_inner_le_norm (r - x) w
    have hneg := neg_le_of_abs_le hcs
    simpa [b] using hneg
  have hqLower :
      K + inner ℝ (r - x) w + c * ‖w‖ ^ 2 ≤
        h w - inner ℝ w x := by
    have hl := hLower w
    dsimp [K]
    rw [inner_sub_right] at hl
    simp only [inner_sub_left]
    rw [real_inner_comm x w]
    linarith
  have hstrict : q0 < K + inner ℝ (r - x) w + c * ‖w‖ ^ 2 := by
    calc
      q0 < K + M := hK
      _ ≤ K + (-b * ‖w‖) + c * ‖w‖ ^ 2 := by linarith
      _ ≤ K + inner ℝ (r - x) w + c * ‖w‖ ^ 2 := by linarith
  exact hstrict.le.trans hqLower

/-- The conjugate of the countable affine supremum plus its positive
quadratic interpolates the transformed primal samples. This proves the exact
Fenchel-value part of the countable smooth-interpolation construction. -/
theorem countableQuadraticFenchelInterpolates
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hUpper : ∀ i j,
      v j + inner ℝ (r j) (z i - z j) ≤ v i)
    (hD : 0 < D) :
    ∀ i,
      sSup (Set.range fun w : E =>
        inner ℝ w (r i + (1 / D) • z i) -
          ((⨆ j, v j + inner ℝ (r j) (w - z j)) +
            (1 / (2 * D)) * inner ℝ w w)) =
        inner ℝ (z i) (r i + (1 / D) • z i) -
          (v i + (1 / (2 * D)) * inner ℝ (z i) (z i)) := by
  apply realFenchelSupremumInterpolatesSamples
    (hstar := fun w =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w)
    (y := fun i => r i + (1 / D) • z i)
    (z := z)
    (h := fun i =>
      inner ℝ (z i) (r i + (1 / D) • z i) -
        (v i + (1 / (2 * D)) * inner ℝ (z i) (z i)))
    (countableQuadraticFenchelFamilyBddAbove z r v R C D hR hC hD)
  · intro i w
    have hMinorant := affineMinorant_le_sup z r v R C hR hC i w
    have hQuadratic :
        v i + inner ℝ (r i) (w - z i) +
            (1 / (2 * D)) * inner ℝ w w ≤
          (⨆ j, v j + inner ℝ (r j) (w - z j)) +
            (1 / (2 * D)) * inner ℝ w w := by
      simpa [add_comm] using
        add_le_add_right hMinorant ((1 / (2 * D)) * inner ℝ w w)
    have hIdentity :
        inner ℝ w (r i + (1 / D) • z i) -
            (v i + inner ℝ (r i) (w - z i) +
              (1 / (2 * D)) * inner ℝ w w) =
          (inner ℝ (z i) (r i + (1 / D) • z i) -
              (v i + (1 / (2 * D)) * inner ℝ (z i) (z i))) -
            (1 / (2 * D)) * inner ℝ (w - z i) (w - z i) := by
      simp only [inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_right, real_inner_comm]
      field_simp
      ring
    have hCoefficient : 0 ≤ 1 / (2 * D) := by positivity
    have hSquare : 0 ≤ inner ℝ (w - z i) (w - z i) := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    calc
      inner ℝ w (r i + (1 / D) • z i) -
          ((⨆ j, v j + inner ℝ (r j) (w - z j)) +
            (1 / (2 * D)) * inner ℝ w w) ≤
        inner ℝ w (r i + (1 / D) • z i) -
          (v i + inner ℝ (r i) (w - z i) +
            (1 / (2 * D)) * inner ℝ w w) :=
        sub_le_sub_left hQuadratic _
      _ = (inner ℝ (z i) (r i + (1 / D) • z i) -
            (v i + (1 / (2 * D)) * inner ℝ (z i) (z i))) -
          (1 / (2 * D)) * inner ℝ (w - z i) (w - z i) := hIdentity
      _ ≤ inner ℝ (z i) (r i + (1 / D) • z i) -
          (v i + (1 / (2 * D)) * inner ℝ (z i) (z i)) := by
        nlinarith [mul_nonneg hCoefficient hSquare]
  · intro i
    rw [countableAffineMinorantsInterpolate z r v R C hR hC hUpper i]

/-- At every prescribed primal sample, the corresponding transformed dual
sample supports the countable Fenchel conjugate. This closes the sample
subgradient-identification step independently of the remaining global
differentiability theorem. -/
theorem countableQuadraticFenchelSupportsSamples
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hUpper : ∀ i j,
      v j + inner ℝ (r j) (z i - z j) ≤ v i)
    (hD : 0 < D) :
    let hstar := fun w : E =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w
    let conjugate := fun x : E =>
      sSup (Set.range fun w : E => inner ℝ w x - hstar w)
    ∀ i x,
      conjugate (r i + (1 / D) • z i) +
          inner ℝ (z i) (x - (r i + (1 / D) • z i)) ≤
        conjugate x := by
  dsimp only
  intro i x
  apply realFenchelSupremumSupportsAtAttainer
    (hstar := fun w =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w)
    (y := r i + (1 / D) • z i)
    (z := z i)
    (countableQuadraticFenchelFamilyBddAbove z r v R C D hR hC hD)
  calc
    sSup (Set.range fun w : E =>
        inner ℝ w (r i + (1 / D) • z i) -
          ((⨆ j, v j + inner ℝ (r j) (w - z j)) +
            (1 / (2 * D)) * inner ℝ w w)) =
      inner ℝ (z i) (r i + (1 / D) • z i) -
        (v i + (1 / (2 * D)) * inner ℝ (z i) (z i)) :=
      countableQuadraticFenchelInterpolates
        z r v R C D hR hC hUpper hD i
    _ = inner ℝ (z i) (r i + (1 / D) • z i) -
        ((⨆ j, v j + inner ℝ (r j) (z i - z j)) +
          (1 / (2 * D)) * inner ℝ (z i) (z i)) := by
      rw [countableAffineMinorantsInterpolate z r v R C hR hC hUpper i]

/-- Every prescribed dual sample is a global `1 / D`-strong supporting
point of the countable quadratic dual function. Thus the support hypothesis
used by the conditional conjugacy theorem is already verified at all samples. -/
theorem countableQuadraticDualStrongSupportsSamples
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hUpper : ∀ i j,
      v j + inner ℝ (r j) (z i - z j) ≤ v i)
    (hD : 0 < D) :
    let hstar := fun w : E =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w
    ∀ i w,
      hstar (z i) + inner ℝ (r i + (1 / D) • z i) (w - z i) +
          ((1 / D) / 2) * ‖w - z i‖ ^ 2 ≤ hstar w := by
  dsimp only
  intro i w
  rw [countableAffineMinorantsInterpolate z r v R C hR hC hUpper i]
  have hMinorant := affineMinorant_le_sup z r v R C hR hC i w
  have hIdentity :
      (v i + (1 / (2 * D)) * inner ℝ (z i) (z i)) +
          inner ℝ (r i + (1 / D) • z i) (w - z i) +
            ((1 / D) / 2) * ‖w - z i‖ ^ 2 =
        (v i + inner ℝ (r i) (w - z i)) +
          (1 / (2 * D)) * inner ℝ w w := by
    simp only [real_inner_self_eq_norm_sq, inner_add_left, inner_smul_left,
      inner_sub_right, real_inner_comm, norm_sub_sq_real, conj_trivial]
    field_simp
    ring
  rw [hIdentity]
  simpa [add_comm] using
    add_le_add_right hMinorant ((1 / (2 * D)) * inner ℝ w w)

/-- If the countable Fenchel conjugate is differentiable at the prescribed
sample points, its gradient there is exactly the prescribed dual sample. -/
theorem countableQuadraticFenchelGradientAtSamples
    [CompleteSpace E]
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hUpper : ∀ i j,
      v j + inner ℝ (r j) (z i - z j) ≤ v i)
    (hD : 0 < D) :
    let hstar := fun w : E =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w
    let conjugate := fun x : E =>
      sSup (Set.range fun w : E => inner ℝ w x - hstar w)
    (∀ i, DifferentiableAt ℝ conjugate (r i + (1 / D) • z i)) →
      ∀ i, gradient conjugate (r i + (1 / D) • z i) = z i := by
  dsimp only
  intro hDifferentiable i
  apply Eq.symm
  apply supportSlope_eq_gradient
    (f := fun x : E =>
      sSup (Set.range fun w : E =>
        inner ℝ w x -
          ((⨆ j, v j + inner ℝ (r j) (w - z j)) +
            (1 / (2 * D)) * inner ℝ w w)))
    (y := r i + (1 / D) • z i)
    (z := z i)
    (grad := gradient
      (fun x : E =>
        sSup (Set.range fun w : E =>
          inner ℝ w x -
            ((⨆ j, v j + inner ℝ (r j) (w - z j)) +
              (1 / (2 * D)) * inner ℝ w w)))
      (r i + (1 / D) • z i))
  · exact countableQuadraticFenchelSupportsSamples
      z r v R C D hR hC hUpper hD i
  · exact (hDifferentiable i).hasGradientAt

/-- Adding the standard `mu / 2 * ‖x‖²` term to a convex function produces a
`mu`-strongly convex function. -/
theorem convexQuadraticShiftStronglyConvex (h : E → ℝ) (mu : ℝ)
    (hh : ConvexOn ℝ Set.univ h) :
    StrongConvexOn Set.univ mu
      (fun x => h x + (mu / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  simpa only [add_sub_cancel_right] using hh

/-- The dual function built from the countable affine supremum and the
`1 / (2D)` quadratic is `1 / D`-strongly convex. -/
theorem countableQuadraticDualStronglyConvex
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hD : 0 < D) :
    StrongConvexOn Set.univ (1 / D)
      (fun w =>
        (⨆ j, v j + inner ℝ (r j) (w - z j)) +
          (1 / (2 * D)) * inner ℝ w w) := by
  have hCoefficient : 1 / (2 * D) = (1 / D) / 2 := by
    field_simp
  simpa [real_inner_self_eq_norm_sq, hCoefficient] using
    convexQuadraticShiftStronglyConvex
      (fun w => ⨆ j, v j + inner ℝ (r j) (w - z j))
      (1 / D)
      (affineMinorantSupConvexOn z r v R C hR hC)

/-- In a finite-dimensional complete proper real inner-product space, the
countable quadratic dual has an everywhere differentiable Fenchel conjugate.
Its gradient is `D`-Lipschitz. This closes the analytic conjugacy bridge for
the planar NAG construction. -/
theorem countableQuadraticFenchelRegular
    [CompleteSpace E] [ProperSpace E] [FiniteDimensional ℝ E]
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hD : 0 < D) :
    let hstar := fun w : E =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w
    ∃ arg : E → E,
      LipschitzWith (Real.toNNReal D) arg ∧
      ∀ x, HasGradientAt
        (fun y => sSup (Set.range fun w : E => inner ℝ w y - hstar w))
        (arg x) x := by
  dsimp only
  let hstar := fun w : E =>
    (⨆ j, v j + inner ℝ (r j) (w - z j)) +
      (1 / (2 * D)) * inner ℝ w w
  have hstrong : StrongConvexOn Set.univ (1 / D) hstar :=
    countableQuadraticDualStronglyConvex z r v R C D hR hC hD
  have hconv : ConvexOn ℝ Set.univ hstar := by
    apply hstrong.convexOn
    intro s
    positivity
  have hcont : Continuous hstar := by
    exact continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hLower : ∀ w,
      v 0 + inner ℝ (r 0) (w - z 0) +
          (1 / (2 * D)) * ‖w‖ ^ 2 ≤ hstar w := by
    intro w
    have hMinorant := affineMinorant_le_sup z r v R C hR hC 0 w
    dsimp [hstar]
    rw [real_inner_self_eq_norm_sq]
    simpa [add_comm] using
      add_le_add_right hMinorant ((1 / (2 * D)) * ‖w‖ ^ 2)
  have hcoercive : ∀ x,
      ∀ᶠ w in cocompact E,
        hstar 0 - inner ℝ 0 x ≤ hstar w - inner ℝ w x := by
    intro x
    exact eventually_sub_inner_ge_of_quadraticMinorant
      hstar (1 / (2 * D)) (v 0) (r 0) (z 0) (by positivity) hLower x
  have hexists := strongSupportExists_of_continuous_coercive
    hstar (1 / D) hstrong hcont hcoercive
  have hregular := realFenchelSupremumRegularOfStrongSupportExists
    hstar (1 / D) (by positivity) hexists
  have hrate : 1 / (1 / D) = D := by field_simp
  simpa [hstar, hrate] using hregular

/-- The real Fenchel conjugate of the countable quadratic dual is everywhere
differentiable, and its actual gradient map is `D`-Lipschitz. -/
theorem countableQuadraticFenchelDifferentiableAndLipschitz
    [CompleteSpace E] [ProperSpace E] [FiniteDimensional ℝ E]
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hD : 0 < D) :
    let hstar := fun w : E =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w
    let conjugate := fun y : E =>
      sSup (Set.range fun w : E => inner ℝ w y - hstar w)
    Differentiable ℝ conjugate ∧
      LipschitzWith (Real.toNNReal D) (gradient conjugate) := by
  dsimp only
  obtain ⟨arg, hlip, hgrad⟩ :=
    countableQuadraticFenchelRegular z r v R C D hR hC hD
  constructor
  · intro x
    exact (hgrad x).differentiableAt
  · have heq :
        gradient
          (fun y : E =>
            sSup (Set.range fun w : E =>
              inner ℝ w y -
                ((⨆ j, v j + inner ℝ (r j) (w - z j)) +
                  (1 / (2 * D)) * inner ℝ w w))) = arg := by
      funext x
      exact (hgrad x).gradient
    rw [heq]
    exact hlip

/-- The gradient of the countable Fenchel conjugate at every prescribed
primal sample is exactly the corresponding prescribed dual sample. -/
theorem countableQuadraticFenchelHasPrescribedGradients
    [CompleteSpace E] [ProperSpace E] [FiniteDimensional ℝ E]
    (z r : ℕ → E) (v : ℕ → ℝ) (R C D : ℝ)
    (hR : ∀ j, ‖r j‖ ≤ R)
    (hC : ∀ j, v j - inner ℝ (r j) (z j) ≤ C)
    (hUpper : ∀ i j,
      v j + inner ℝ (r j) (z i - z j) ≤ v i)
    (hD : 0 < D) :
    let hstar := fun w : E =>
      (⨆ j, v j + inner ℝ (r j) (w - z j)) +
        (1 / (2 * D)) * inner ℝ w w
    let conjugate := fun y : E =>
      sSup (Set.range fun w : E => inner ℝ w y - hstar w)
    ∀ i, gradient conjugate (r i + (1 / D) • z i) = z i := by
  dsimp only
  apply countableQuadraticFenchelGradientAtSamples z r v R C D hR hC hUpper hD
  have hregular := countableQuadraticFenchelDifferentiableAndLipschitz
    z r v R C D hR hC hD
  intro i
  exact hregular.1 (r i + (1 / D) • z i)

/-- The gradient of the scaled squared norm is the corresponding scaled
identity map. -/
theorem quadraticHasGradientAt
    [CompleteSpace E] (mu : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ (mu / 2) * ‖y‖ ^ 2) (mu • x) x := by
  change HasFDerivAt (fun y : E ↦ (mu / 2) * ‖y‖ ^ 2)
    (innerSL ℝ (mu • x)) x
  have hder :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (mu / 2)
  have hfun : ((mu / 2) • fun y : E ↦ ‖y‖ ^ 2) =
      (fun y : E ↦ (mu / 2) * ‖y‖ ^ 2) := by
    funext y
    rfl
  have hlin :
      ((mu / 2) • (2 • innerSL ℝ x)) = innerSL ℝ (mu • x) := by
    ext y
    simp [innerSL_apply_apply]
    ring
  rw [hfun, hlin] at hder
  exact hder

/-- Adding the `mu / 2 * ‖x‖²` term adds `mu * x` to the gradient. -/
theorem quadraticShiftHasGradientAt
    [CompleteSpace E]
    (h : E → ℝ) (grad x : E) (mu : ℝ)
    (hh : HasGradientAt h grad x) :
    HasGradientAt
      (fun y ↦ h y + (mu / 2) * ‖y‖ ^ 2) (grad + mu • x) x := by
  change HasFDerivAt (fun y ↦ h y + (mu / 2) * ‖y‖ ^ 2)
    (innerSL ℝ (grad + mu • x)) x
  have hadd := hh.hasFDerivAt.add (quadraticHasGradientAt mu x).hasFDerivAt
  have hlin :
      (InnerProductSpace.toDual ℝ E) grad +
          (InnerProductSpace.toDual ℝ E) (mu • x) =
        innerSL ℝ (grad + mu • x) := by
    ext y
    simp [innerSL_apply_apply]
  rw [hlin] at hadd
  exact hadd

/-- If `grad` is `(L - mu)`-Lipschitz, then adding the gradient of the
`mu / 2 * ‖x‖²` term makes it `L`-Lipschitz. This is the metric estimate in
the final quadratic-shift step; identifying the maps as gradients is kept as
a separate differentiability statement. -/
theorem quadraticShiftedGradientLipschitz
    (grad : E → E) (mu L : ℝ) (hmu : 0 ≤ mu)
    (hgrad : ∀ x y,
      ‖grad x - grad y‖ ≤ (L - mu) * ‖x - y‖) :
    ∀ x y,
      ‖(grad x + mu • x) - (grad y + mu • y)‖ ≤
        L * ‖x - y‖ := by
  intro x y
  calc
    ‖(grad x + mu • x) - (grad y + mu • y)‖ =
        ‖(grad x - grad y) + mu • (x - y)‖ := by
          congr 1
          module
    _ ≤ ‖grad x - grad y‖ + ‖mu • (x - y)‖ := norm_add_le _ _
    _ ≤ (L - mu) * ‖x - y‖ + mu * ‖x - y‖ := by
      apply add_le_add (hgrad x y)
      rw [norm_smul, Real.norm_of_nonneg hmu]
    _ = L * ‖x - y‖ := by ring

/-- Countably many bounded smooth strongly convex interpolation data have
one globally defined interpolant. The constructed function is differentiable,
`mu`-strongly convex, has `L`-Lipschitz gradient, and matches every prescribed
value and gradient. This packages the complete finite-dimensional analytic
bridge used by the planar NAG witness; the numerical residual inequalities
remain separate certificate inputs. -/
theorem countableSmoothStronglyConvexInterpolate
    [CompleteSpace E] [ProperSpace E] [FiniteDimensional ℝ E]
    (mu L : ℝ) (hmu : 0 ≤ mu) (hD : 0 < L - mu)
    (y g : ℕ → E) (f : ℕ → ℝ) (R C : ℝ) :
    let D := L - mu
    let z : ℕ → E := fun i ↦ g i - mu • y i
    let shiftedValue : ℕ → ℝ := fun i ↦
      f i - (mu / 2) * inner ℝ (y i) (y i)
    let r : ℕ → E := fun i ↦ y i - (1 / D) • z i
    let v : ℕ → ℝ := fun i ↦
      inner ℝ (z i) (y i) - shiftedValue i -
        (1 / (2 * D)) * inner ℝ (z i) (z i)
    (∀ j, ‖r j‖ ≤ R) →
    (∀ j, v j - inner ℝ (r j) (z j) ≤ C) →
    (∀ i j,
      scInterpolationResidual mu L (y i) (g i) (f i)
        (y j) (g j) (f j) ≤ 0) →
    ∃ F : E → ℝ,
      Differentiable ℝ F ∧
      StrongConvexOn Set.univ mu F ∧
      LipschitzWith (Real.toNNReal L) (gradient F) ∧
      ∀ i, F (y i) = f i ∧ gradient F (y i) = g i := by
  dsimp only
  intro hR hC hResidual
  let D := L - mu
  let z : ℕ → E := fun i ↦ g i - mu • y i
  let shiftedValue : ℕ → ℝ := fun i ↦
    f i - (mu / 2) * inner ℝ (y i) (y i)
  let r : ℕ → E := fun i ↦ y i - (1 / D) • z i
  let v : ℕ → ℝ := fun i ↦
    inner ℝ (z i) (y i) - shiftedValue i -
      (1 / (2 * D)) * inner ℝ (z i) (z i)
  let hstar : E → ℝ := fun w ↦
    (⨆ j, v j + inner ℝ (r j) (w - z j)) +
      (1 / (2 * D)) * inner ℝ w w
  let conjugate : E → ℝ := fun x ↦
    sSup (Set.range fun w : E ↦ inner ℝ w x - hstar w)
  let F : E → ℝ := fun x ↦
    conjugate x + (mu / 2) * ‖x‖ ^ 2
  have hD' : 0 < D := by simpa [D] using hD
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hDne : L - mu ≠ 0 := ne_of_gt hD
  have hR' : ∀ j, ‖r j‖ ≤ R := by
    simpa [D, z, r] using hR
  have hC' : ∀ j, v j - inner ℝ (r j) (z j) ≤ C := by
    simpa [D, z, shiftedValue, r, v] using hC
  have hUpper : ∀ i j,
      v j + inner ℝ (r j) (z i - z j) ≤ v i := by
    simpa [D, z, shiftedValue, r, v] using
      (scInterpolationResiduals_imply_dualMinorantBounds
        mu L hLne hDne y g f hResidual)
  have hFenchelBounded : ∀ x,
      BddAbove (Set.range fun w : E ↦ inner ℝ w x - hstar w) := by
    simpa [hstar] using
      (countableQuadraticFenchelFamilyBddAbove
        z r v R C D hR' hC' hD')
  have hConjugateConvex : ConvexOn ℝ Set.univ conjugate := by
    simpa [conjugate] using
      (realFenchelSupremumConvexOn hstar hFenchelBounded)
  have hRegular :=
    countableQuadraticFenchelDifferentiableAndLipschitz
      z r v R C D hR' hC' hD'
  have hConjugateDifferentiable : Differentiable ℝ conjugate := by
    simpa [hstar, conjugate] using hRegular.1
  have hConjugateLipschitz :
      LipschitzWith (Real.toNNReal D) (gradient conjugate) := by
    simpa [hstar, conjugate] using hRegular.2
  have hConjugateGradientBound : ∀ x w,
      ‖gradient conjugate x - gradient conjugate w‖ ≤
        D * ‖x - w‖ := by
    intro x w
    have hdist := hConjugateLipschitz.dist_le_mul x w
    rw [Real.coe_toNNReal D hD'.le] at hdist
    simpa only [dist_eq_norm] using hdist
  have hFinalGradient : ∀ x,
      HasGradientAt F (gradient conjugate x + mu • x) x := by
    intro x
    simpa [F] using
      (quadraticShiftHasGradientAt conjugate (gradient conjugate x) x mu
        (hConjugateDifferentiable x).hasGradientAt)
  have hFinalGradientEq : ∀ x,
      gradient F x = gradient conjugate x + mu • x := by
    intro x
    exact (hFinalGradient x).gradient
  have hShiftedGradientBound : ∀ x w,
      ‖(gradient conjugate x + mu • x) -
          (gradient conjugate w + mu • w)‖ ≤
        L * ‖x - w‖ :=
    quadraticShiftedGradientLipschitz
      (gradient conjugate) mu L hmu (by
        simpa [D] using hConjugateGradientBound)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hFinalGradient x).differentiableAt
  · simpa [F] using
      (convexQuadraticShiftStronglyConvex conjugate mu hConjugateConvex)
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x w
    rw [Real.coe_toNNReal L hLpos.le]
    simp only [dist_eq_norm]
    rw [hFinalGradientEq x, hFinalGradientEq w]
    exact hShiftedGradientBound x w
  · intro i
    have hPoint : r i + (1 / D) • z i = y i := by
      simp [D, z, r]
    have hValueCoordinate :
        inner ℝ (z i) (r i + (1 / D) • z i) -
            (v i + (1 / (2 * D)) * inner ℝ (z i) (z i)) =
          shiftedValue i := by
      simp [D, z, shiftedValue, r, v]
    have hConjugateValueRaw :
        conjugate (r i + (1 / D) • z i) =
          inner ℝ (z i) (r i + (1 / D) • z i) -
            (v i + (1 / (2 * D)) * inner ℝ (z i) (z i)) := by
      simpa [hstar, conjugate] using
        (countableQuadraticFenchelInterpolates
          z r v R C D hR' hC' hUpper hD' i)
    have hConjugateValue : conjugate (y i) = shiftedValue i := by
      rw [← hPoint]
      exact hConjugateValueRaw.trans hValueCoordinate
    have hConjugateGradientRaw :
        gradient conjugate (r i + (1 / D) • z i) = z i := by
      simpa [hstar, conjugate] using
        (countableQuadraticFenchelHasPrescribedGradients
          z r v R C D hR' hC' hUpper hD' i)
    have hConjugateGradient : gradient conjugate (y i) = z i := by
      rw [← hPoint]
      exact hConjugateGradientRaw
    constructor
    · calc
        F (y i) = conjugate (y i) + (mu / 2) * ‖y i‖ ^ 2 := rfl
        _ = shiftedValue i + (mu / 2) * ‖y i‖ ^ 2 := by
          rw [hConjugateValue]
        _ = f i := by
          dsimp [shiftedValue]
          rw [real_inner_self_eq_norm_sq]
          ring
    · calc
        gradient F (y i) = gradient conjugate (y i) + mu • y i :=
          hFinalGradientEq (y i)
        _ = z i + mu • y i := by rw [hConjugateGradient]
        _ = g i := by
          dsimp [z]
          module

end ConjugateBridge

end

end Lemmata.NesterovExactRate

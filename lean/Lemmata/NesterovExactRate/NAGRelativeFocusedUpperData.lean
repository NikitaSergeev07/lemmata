module

public import Lemmata.NesterovExactRate.NAGRelativeCenteredGradient
public import Lemmata.NesterovExactRate.NAGRelativeCycleSlice

@[expose] public section

namespace Lemmata.NesterovExactRate

/-!
Transparent common data for the ten focused upper contracts. No theorem inhabitant,
external field, optimizer, or lower witness is supplied here. All proof-bearing
predicates below have named project producers listed in the accompanying report.
The only finite data are the D03 separator, not an optimal spectral measure.
-/
noncomputable section
open scoped BigOperators Topology
namespace NAGRelative.FocusedUpper
open SignalAnalysis

abbrev Seq (d : ℕ) := SignalAnalysis.Signal d

def c (s : ℝ) : ℝ := (s ^ 2 - 1)⁻¹
def root (s : ℝ) : ℝ := 1 - 1 / s
def pole (s q : ℝ) : ℝ := root s / Real.sqrt q

/-- Bare finite separator data; validity is a separate D03-produced premise. -/
structure SeparatorData where
  cycles : Finset Cycle
  weight : cycles → ℝ
  margin : ℝ

def fullEdge (s q : ℝ) (ζ : ℂ) (i j : ℕ) : ℝ :=
  let z := (Real.sqrt q : ℂ) * ζ
  (star (nagIterateCoefficient (s : ℂ) z) * z ^ i *
    (star z ^ i - star z ^ j)).re

def fullCycle (s q : ℝ) (γ : Cycle) (ζ : ℂ) : ℝ :=
  ∑ j : Fin (γ.1 + 1), fullEdge s q ζ (γ.2 j) (γ.2 (j + 1))

def symbol (s q : ℝ) (S : SeparatorData) (ζ : ℂ) : ℝ :=
  ∑ γ : S.cycles, S.weight γ * fullCycle s q γ.val ζ

/-- Producer: cycle_infeasible_has_finite_separator, following D02 infeasibility.
This is neither an assumed finite-support optimizer nor a final-theorem premise. -/
def Separates (s q : ℝ) (S : SeparatorData) : Prop :=
  (∀ γ, 0 ≤ S.weight γ) ∧ 0 < S.margin ∧
  ∀ θ : Angle, (∑ γ : S.cycles,
    S.weight γ * cycleCost s q γ.val.1 γ.val.2 θ) ≤ -S.margin

def radius (γ : Cycle) : ℕ := Finset.univ.sup γ.2

def realZero {d : ℕ} (u : Seq d) (t : ℤ) (i : Fin d) : ℝ :=
  if 0 ≤ t then u t.toNat i else 0

def delay {d : ℕ} (u : Seq d) (l n : ℕ) (i : Fin d) : ℝ :=
  if l ≤ n then u (n-l) i else 0

def shiftedGradient {κ : ℝ} (a : Instance κ) (x : Space a.d) : Space a.d :=
  gradient a.objective (a.minimizer + x) - x

def cycleSupply (s : ℝ) {d : ℕ} (γ : Cycle)
    (y w : Fin (γ.1 + 1) → Space d) : ℝ :=
  ∑ j : Fin (γ.1 + 1), inner ℝ (y j - c s • w j) (w j - w (j+1))

/-- Integer offsets are essential: crossing windows contain origin samples. -/
def localSupply (s q : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d) (t : ℤ) : ℝ :=
  ∑ j : Fin (γ.1 + 1), ∑ i,
    ((Real.sqrt q) ^ (γ.2 j) *
      (realZero u (t + γ.2 j) i - c s * realZero w (t + γ.2 j) i)) *
    ((Real.sqrt q) ^ (γ.2 j) * realZero w (t + γ.2 j) i -
      (Real.sqrt q) ^ (γ.2 (j+1)) * realZero w (t + γ.2 (j+1)) i)

def differenceEnergy {d : ℕ} (γ : Cycle) (w : Seq d) (t : ℤ) : ℝ :=
  ∑ j : Fin (γ.1 + 1), ∑ i,
    (realZero w (t + γ.2 (j+1)) i - realZero w (t + γ.2 j) i) ^ 2

/-- The two rows at occurrence j are rho^n_j times causal delays N-n_j. -/
def firRows (q : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d) (k : ℕ) :
    (Fin (γ.1 + 1) → Vector d) × (Fin (γ.1 + 1) → Vector d) :=
  (fun j i => (Real.sqrt q) ^ (γ.2 j) * delay u (radius γ - γ.2 j) k i,
   fun j i => (Real.sqrt q) ^ (γ.2 j) * delay w (radius γ - γ.2 j) k i)

def firSupply (s q : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d) (k : ℕ) : ℝ :=
  let f := firRows q γ u w k
  ∑ j : Fin (γ.1 + 1), ∑ i,
    (f.1 j i - c s * f.2 j i) * (f.2 j i - f.2 (j+1) i)

def weightedSupply (s q : ℝ) (S : SeparatorData) {d : ℕ}
    (u w : Seq d) (k : ℕ) : ℝ :=
  ∑ γ : S.cycles, S.weight γ * firSupply s q γ.val u w k

/-- Causal FIR frequency rows. Conjugation below makes a two-sided Laurent symbol. -/
def firRow (q : ℝ) (γ : Cycle) (ζ : ℂ) (j : Fin (γ.1 + 1)) : ℂ :=
  ((Real.sqrt q) ^ (γ.2 j) : ℝ) * (ζ⁻¹) ^ (radius γ - γ.2 j)

def cycleLaurent (q : ℝ) (γ : Cycle) (ζ : ℂ) : ℂ :=
  ∑ j : Fin (γ.1 + 1), star (firRow q γ ζ j) *
    (firRow q γ ζ j - firRow q γ ζ (j+1))

def laurent (q : ℝ) (S : SeparatorData) (ζ : ℂ) : ℂ :=
  ∑ γ : S.cycles, (S.weight γ : ℂ) * cycleLaurent q γ.val ζ

/-- Explicit Hermitian scalar block, tensored with the coordinate identity. -/
def multiplier (s q : ℝ) (S : SeparatorData) (d : ℕ) : Multiplier d := fun ζ =>
  fun a b => match a, b with
    | .inl _, .inl _ => 0
    | .inl i, .inr j => if i = j then laurent q S ζ / 2 else 0
    | .inr i, .inl j => if i = j then star (laurent q S ζ) / 2 else 0
    | .inr i, .inr j => if i = j then -(c s : ℂ) * ((laurent q S ζ).re : ℂ) else 0

def frequencySupply (s q : ℝ) {d : ℕ} (γ : Cycle)
    (ζ : ℂ) (v w : CVector d) : ℝ :=
  ∑ j : Fin (γ.1 + 1), ∑ i,
    (star (firRow q γ ζ j * (v i - (c s : ℂ) * w i)) *
      (firRow q γ ζ j * w i - firRow q γ ζ (j+1) * w i)).re

def cycleBound (q : ℝ) (γ : Cycle) : ℝ :=
  ∑ j : Fin (γ.1 + 1), (Real.sqrt q) ^ (γ.2 j) *
    ((Real.sqrt q) ^ (γ.2 j) + (Real.sqrt q) ^ (γ.2 (j+1)))

def entryBound (s q : ℝ) (S : SeparatorData) : ℝ :=
  (1 + |c s|) * ∑ γ : S.cycles, |S.weight γ| * cycleBound q γ.val

def impulse (s q : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else -c s * ((n : ℝ) + 1) * pole s q ^ n

def numerator (s q : ℝ) : Polynomial ℝ :=
  Polynomial.C (c s) *
    (-Polynomial.C (2 * pole s q) * Polynomial.X + Polynomial.C (pole s q ^ 2))

def denominator (s q : ℝ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C (pole s q)) ^ 2

/-- Producer: scaled_recurrence_stable. Matching fixes all computational fields,
so consumers cannot select unrelated stable kernels or incompatible realizations. -/
def KernelMatches (s q : ℝ) (G : StableRationalKernel) : Prop :=
  G.impulse = impulse s q ∧ G.numerator = numerator s q ∧ G.denominator = denominator s q

def reciprocalCoefficient (s q : ℝ) (ζ : ℂ) : ℂ :=
  (nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ) * ζ))⁻¹

/-- Uniform lower bound for |p_s(rho*zeta)|^2, NOT an unchanged separator margin. -/
def pLower (s q : ℝ) : ℝ := c s ^ 2 / (1 + pole s q) ^ 4

def strictMargin (s q : ℝ) (S : SeparatorData) : ℝ := S.margin * pLower s q

def transferBound (s q : ℝ) : ℝ :=
  c s * (2 * pole s q + pole s q ^ 2) / (1 - pole s q) ^ 2

/-- Primitive forward recursion on every forcing pair, not only L2 inputs. -/
def solverPrefix (s q : ℝ) (a : Instance (s ^ 2)) (tau : ℝ)
    (e : Seq a.d × Seq a.d) : ℕ → Seq a.d × Seq a.d
  | 0 => (fun _ _ => 0, fun _ _ => 0)
  | n+1 =>
    let prev := solverPrefix s q a tau e n
    let v : Vector a.d := fun i => e.1 n i +
      ∑ k ∈ Finset.range n, impulse s q (n-k) * prev.2 k i
    let updated := Function.update prev.1 n v
    let w : Vector a.d := fun i =>
      e.2 n i + tau * centeredScaledGradient a q updated n i
    (updated, Function.update prev.2 n w)

def forcedSolve (s q : ℝ) (a : Instance (s ^ 2)) (tau : ℝ)
    (e : Seq a.d × Seq a.d) : Seq a.d × Seq a.d :=
  (fun n => (solverPrefix s q a tau e (n+1)).1 n,
   fun n => (solverPrefix s q a tau e (n+1)).2 n)

/-- Scalar block bounds and all derived constants are chosen before dimensions. -/
def alpha (s q : ℝ) (S : SeparatorData) : ℝ :=
  strictMargin s q S / (4 * (transferBound s q ^ 2 + 1))

def crossBound (s q : ℝ) (S : SeparatorData) : ℝ :=
  entryBound s q S * (transferBound s q + 1) + alpha s q S * transferBound s q

def gamma (s q : ℝ) (S : SeparatorData) : ℝ :=
  entryBound s q S + alpha s q S +
    2 * crossBound s q S ^ 2 / strictMargin s q S

def scalarA (s q : ℝ) (S : SeparatorData) (G : StableRationalKernel) (ζ : ℂ) : ℝ :=
  quadraticForm (multiplier s q S 1) ζ (fun _ => transfer G ζ) (fun _ => 1)

def scalarB (s q : ℝ) (S : SeparatorData) (G : StableRationalKernel) (ζ : ℂ) : ℂ :=
  star (transfer G ζ) * multiplier s q S 1 ζ (.inl 0) (.inl 0) +
    multiplier s q S 1 ζ (.inr 0) (.inl 0)

def scalarD (s q : ℝ) (S : SeparatorData) (ζ : ℂ) : ℝ :=
  (multiplier s q S 1 ζ (.inl 0) (.inl 0)).re

def totalEnergy {d : ℕ} (u : Seq d) : ℝ := ∑' n, ∑ i, (u n i) ^ 2

def queryAt {κ : ℝ} (a : Instance κ) (n : ℕ) : Space a.d :=
  (state a n).2 + beta κ • ((state a n).2 - (state a n).1)

def barredQuery (s q : ℝ) (a : Instance (s ^ 2)) : Seq a.d :=
  fun n i => (((Real.sqrt q) ^ n)⁻¹ • (queryAt a n - a.minimizer)) i

def barredSigma (s q : ℝ) (a : Instance (s ^ 2)) : Seq a.d :=
  centeredScaledGradient a q (barredQuery s q a)

def freeCoefficient (s q : ℝ) (n : ℕ) : ℝ :=
  (1 + (n : ℝ) / (s + 1)) * pole s q ^ n

def freeResponse (s q : ℝ) (a : Instance (s ^ 2)) : Seq a.d :=
  fun n i => freeCoefficient s q n * (a.initial - a.minimizer) i

/-- Exact sum of the squared standard-start free coefficient. -/
def freeEnergy (s q : ℝ) : ℝ :=
  let r := pole s q ^ 2
  1 / (1-r) + 2*r / ((s+1)*(1-r)^2) + r*(1+r) / ((s+1)^2*(1-r)^3)

/-- Proposed D08 assembly constant; this definition does NOT prove its bound. -/
def rateConstant (s q : ℝ) (S : SeparatorData) : ℝ :=
  max 1 (((s^2-1)/s^2)^2 / q * (1 + c s ^ 2) *
    (gamma s q S / alpha s q S) * freeEnergy s q)

end NAGRelative.FocusedUpper

end

end Lemmata.NesterovExactRate

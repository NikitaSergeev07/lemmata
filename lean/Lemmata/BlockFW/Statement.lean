module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

/-!
# Block-coordinate Frank–Wolfe: statements

The feasible region is a product `C = C_1 × ⋯ × C_m` of sets in real inner product spaces `E_i`,
inside the Hilbert sum `PiLp 2 E`. A run of block-coordinate Frank–Wolfe (BCFW) updates in every
iteration `t` only the blocks in a nonempty set `I_t`, each by a Frank–Wolfe step in its own block.
The partial Frank–Wolfe gaps `G_J` measure the gap in the blocks `J`; they are suprema over the
blocks, so they make sense at every point, whether or not the algorithm calls the oracle of a
block. The perspective `ρ` of the Huber loss organizes the progress estimates.
-/

namespace Lemmata.BlockFW

open scoped InnerProductSpace

universe u v

section Defs

variable {ι : Type u} [Fintype ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]

/-- The product `C_1 × ⋯ × C_m` as a subset of the Hilbert sum. -/
def prodSet (C : ∀ i, Set (E i)) : Set (PiLp 2 E) := {x | ∀ i, x i ∈ C i}

/-- The block gap `G_i(x) = sup_{v ∈ C_i} ⟪g_i, x_i - v⟫` for a gradient `g`. -/
noncomputable def blockGap (C : ∀ i, Set (E i)) (g x : PiLp 2 E) (i : ι) : ℝ :=
  ⨆ w : C i, ⟪g i, x i - (w : E i)⟫_ℝ

/-- The partial Frank–Wolfe gap `G_J(x) = ∑_{i ∈ J} G_i(x)`; `G_I` is the Frank–Wolfe gap. -/
noncomputable def partialGap (C : ∀ i, Set (E i)) (g x : PiLp 2 E) (J : Finset ι) : ℝ :=
  ∑ i ∈ J, blockGap C g x i

/-- A run of BCFW (Algorithm 1) with gradient field `grad`, active blocks `I`, oracle answers `v`
and step sizes `γ`: in every iteration `t`, each active block `i ∈ I_t` moves towards a linear
minimizer `v_t^i ∈ C_i` of `⟪grad(x_t)_i, ·⟫` with a step size in `[0, 1]`, and the other blocks
stay. -/
def IsBCFWRun (C : ∀ i, Set (E i)) (grad : PiLp 2 E → PiLp 2 E) (I : ℕ → Finset ι)
    (x v : ℕ → PiLp 2 E) (γ : ℕ → ι → ℝ) : Prop :=
  x 0 ∈ prodSet C ∧ ∀ t i,
    (i ∈ I t → v t i ∈ C i ∧ (∀ w ∈ C i, ⟪grad (x t) i, v t i⟫_ℝ ≤ ⟪grad (x t) i, w⟫_ℝ) ∧
      γ t i ∈ Set.Icc (0 : ℝ) 1 ∧ x (t + 1) i = x t i + γ t i • (v t i - x t i)) ∧
    (i ∉ I t → x (t + 1) i = x t i)

end Defs

/-- The perspective of the Huber loss: `ρ(x, b) = |x| - b/2` if `|x| ≥ b`, and `x²/(2b)`
otherwise. -/
noncomputable def huber (x b : ℝ) : ℝ := if b ≤ |x| then |x| - b / 2 else x ^ 2 / (2 * b)

/-- **Fact 1.2** (the Huber perspective). For `b > 0`, `ρ(·, b)` is nonnegative, even and
increasing in `|x|`, `ρ(x, ·)` is decreasing, and `ρ(x, b) ≥ x - b/2`. -/
def HuberFacts : Prop :=
  ∀ b : ℝ, 0 < b →
    (∀ x, 0 ≤ huber x b) ∧ (∀ x, huber (-x) b = huber x b) ∧
    (∀ x y, |x| ≤ |y| → huber x b ≤ huber y b) ∧
    (∀ x b', b ≤ b' → huber x b' ≤ huber x b) ∧ (∀ x, x - b / 2 ≤ huber x b)

/-- **Fact 1.2** (subadditivity). `∑_i ρ(x_i, b_i) ≥ ρ(∑_i x_i, ∑_i b_i)` for `b_i > 0`. -/
def HuberSubadditive : Prop :=
  ∀ {α : Type u} (s : Finset α) (x b : α → ℝ), (∀ i ∈ s, 0 < b i) →
    huber (∑ i ∈ s, x i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, huber (x i) (b i)

/-- **Lemma 1.2.** For `x, c ≥ 0` and `b > 0`, `(x - c)²/(2b) + c ≥ ρ(x, b)`. -/
def MaxQuad : Prop :=
  ∀ x c b : ℝ, 0 ≤ x → 0 ≤ c → 0 < b → huber x b ≤ (x - c) ^ 2 / (2 * b) + c

/-- **Lemma 1.3** (the Huber recursion). If `h_t, a_t ≥ 0` and `h_t - h_{t+1} ≥ ρ(h_t + a_t, b)`
for all `t`, then `h_t` decreases, `h_1 ≤ b/2 - a_0`, and for `t ≥ 2`
`h_t ≤ 2b/(t - 1 + 2b/h_1 + ∑_{k=1}^{t-1} (2a_k/h_1 + (a_k/h_1)²))`. -/
def HuberRecursion : Prop :=
  ∀ (h a : ℕ → ℝ) (b : ℝ), 0 < b → (∀ t, 0 ≤ h t) → (∀ t, 0 ≤ a t) →
    (∀ t, huber (h t + a t) b ≤ h t - h (t + 1)) →
      (∀ t, h (t + 1) ≤ h t) ∧ h 1 ≤ b / 2 - a 0 ∧
      ∀ t : ℕ, 2 ≤ t → h t ≤ 2 * b / ((t : ℝ) - 1 + 2 * b / h 1 +
        ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2))

/-- **Lemma 1.1** (partial gaps). Let the blocks be bounded and `f` convex on the product with
gradient `g` at `z ∈ C`. Then `G_J(z) ≥ 0`, and `G_J(z) ≥ f(z) - f(y)` for every `y ∈ C` that agrees
with `z` outside `J`. -/
def PartialGapBound : Prop :=
  ∀ {ι : Type u} [Fintype ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (C : ∀ i, Set (E i))
    (f : PiLp 2 E → ℝ) (g z : PiLp 2 E), (∀ i, Bornology.IsBounded (C i)) →
    ConvexOn ℝ (prodSet C) f → z ∈ prodSet C → HasGradientAt f g z → ∀ J : Finset ι,
      0 ≤ partialGap C g z J ∧
      ∀ y ∈ prodSet C, (∀ i ∉ J, y i = z i) → f z - f y ≤ partialGap C g z J

/-- The objective `(x¹ + x²)²` of Examples 1.1 and 1.2, on `ℝ²`. -/
noncomputable def exF (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 + x 1) ^ 2

/-- The gradient `(2(x¹ + x²), 2(x¹ + x²))` of `exF`. -/
noncomputable def exGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ => 2 * (x 0 + x 1))

/-- The blocks `C_1 = C_2 = [-1, 1]` of Examples 1.1 and 1.2. -/
def exC : Fin 2 → Set ℝ := fun _ => Set.Icc (-1) 1

/-- **Examples 1.1 and 1.2** (componentwise step sizes need not converge). For
`f(x) = (x¹ + x²)²` on `[-1, 1]²`, with gradient `exGrad` and `L_f = 4`, there is a run of BCFW
with full activation `I_t = {1, 2}` whose steps are componentwise exact line searches, and also
componentwise short steps with the blockwise constants `β_i = 2`, but whose iterates are
`((-1)^t, (-1)^t)`, so `f(x_t) = 4` for all `t` while the minimum is `0`. -/
def ComponentwiseFails : Prop :=
  (∀ x, HasGradientAt exF (exGrad x) x) ∧
  ∃ (x v : ℕ → EuclideanSpace ℝ (Fin 2)) (γ : ℕ → Fin 2 → ℝ),
    IsBCFWRun exC exGrad (fun _ => Finset.univ) x v γ ∧
    (∀ t i, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      exF (x t + γ t i • WithLp.toLp 2 (Pi.single i (v t i - x t i))) ≤
        exF (x t + s • WithLp.toLp 2 (Pi.single i (v t i - x t i)))) ∧
    (∀ t i, γ t i = min 1 (exGrad (x t) i * (x t i - v t i) / (2 * (x t i - v t i) ^ 2))) ∧
    (∀ t, exF (x t) = 4) ∧ exF 0 = 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ prodSet exC

end Lemmata.BlockFW

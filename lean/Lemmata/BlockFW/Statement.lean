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

/-- **Assumption 1.1** (block-iterative activation): every block is active at least once in every
`K` consecutive iterations. -/
def IsKActivated (I : ℕ → Finset ι) (K : ℕ) : Prop := ∀ t i, ∃ k < K, i ∈ I (t + k)

/-- A run of BCFW with the short steps `γ_t^i = min{1, G_i(x_t)/(M_{t+1}‖x_t^i - v_t^i‖²)}` for the
smoothness estimates `M_{t+1}` (Algorithms 2 and 3). -/
def IsShortRun (C : ∀ i, Set (E i)) (grad : PiLp 2 E → PiLp 2 E) (I : ℕ → Finset ι)
    (M : ℕ → ℝ) (x v : ℕ → PiLp 2 E) : Prop :=
  IsBCFWRun C grad I x v
    (fun t i => min 1 (⟪grad (x t) i, x t i - v t i⟫_ℝ / (M (t + 1) * ‖x t i - v t i‖ ^ 2)))

/-- The extra gaps `A_t = ∑_{k=1}^{K-1} G_{I_{t+k-1} ∩ (I_{t+k} ∪ ⋯ ∪ I_{t+K-1})}(x_{t+k})` of the
blocks that are active more than once in the window `t, …, t + K - 1`. -/
noncomputable def extraGap [DecidableEq ι] (C : ∀ i, Set (E i)) (grad : PiLp 2 E → PiLp 2 E)
    (I : ℕ → Finset ι) (K : ℕ) (x : ℕ → PiLp 2 E) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 K, partialGap C (grad (x (t + k))) (x (t + k))
    (I (t + k - 1) ∩ (Finset.range (K - k)).biUnion fun j => I (t + k + j))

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

/-- **Lemma 3.1** (descent with short steps). Let the blocks be convex, `f` have the gradient
`grad` on `C`, `L`-Lipschitz there with `L > 0`. Every run of BCFW with the short steps for
`M_{t+1} = L` satisfies `f(x_t) - f(x_{t+1}) ≥ ⟪∇f(x_t), x_t - x_{t+1}⟫/2 ≥ L‖x_t - x_{t+1}‖²/2`. -/
def ShortStepDescent : Prop :=
  ∀ {ι : Type u} [Fintype ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (C : ∀ i, Set (E i))
    (f : PiLp 2 E → ℝ) (grad : PiLp 2 E → PiLp 2 E) (L : ℝ) (I : ℕ → Finset ι)
    (x v : ℕ → PiLp 2 E), (∀ i, Convex ℝ (C i)) → 0 < L →
    (∀ y ∈ prodSet C, HasGradientAt f (grad y) y) →
    (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖) →
    IsShortRun C grad I (fun _ => L) x v → ∀ t,
      L / 2 * ‖x t - x (t + 1)‖ ^ 2 ≤ ⟪grad (x t), x t - x (t + 1)⟫_ℝ / 2 ∧
      ⟪grad (x t), x t - x (t + 1)⟫_ℝ / 2 ≤ f (x t) - f (x (t + 1))

/-- **Lemma 3.2** (progress over a window). In addition, let the blocks be compact and nonempty
with `‖y - z‖ ≤ D` on `C`, and let Assumption 1.1 hold. Then
`f(x_t) - f(x_{t+K}) ≥ ρ(G_I(x_t) + A_t, K L D²)/2`. -/
def BatchProgress : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (C : ∀ i, Set (E i))
    (f : PiLp 2 E → ℝ) (grad : PiLp 2 E → PiLp 2 E) (L D : ℝ) (K : ℕ) (I : ℕ → Finset ι)
    (x v : ℕ → PiLp 2 E), (∀ i, Convex ℝ (C i)) → (∀ i, IsCompact (C i)) →
    (∀ i, (C i).Nonempty) → 0 < L → (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) →
    (∀ y ∈ prodSet C, HasGradientAt f (grad y) y) →
    (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖) →
    IsKActivated I K → IsShortRun C grad I (fun _ => L) x v → ∀ t,
      huber (partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t)
        (K * L * D ^ 2) / 2 ≤ f (x t) - f (x (t + K))

/-- **Theorem 3.1** (nonconvex convergence). In the setting of Lemma 3.2, with `K ≥ 1`, `D > 0` and
`f ≥ f_low` on `C`, set `H_0 = f(x_0) - f_low`. Then for every `n ≥ 1`
`(1/n) ∑_{p<n} (G_I(x_{pK}) + A_{pK})` is at most `2H_0/n + KLD²/2`, and at most
`2D √(H_0 K L/n)` when `n KLD² ≥ 4H_0`. -/
def NonconvexRate : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (C : ∀ i, Set (E i))
    (f : PiLp 2 E → ℝ) (grad : PiLp 2 E → PiLp 2 E) (L D flow : ℝ) (K : ℕ)
    (I : ℕ → Finset ι) (x v : ℕ → PiLp 2 E), (∀ i, Convex ℝ (C i)) → (∀ i, IsCompact (C i)) →
    (∀ i, (C i).Nonempty) → 0 < L → 0 < D → 1 ≤ K →
    (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) →
    (∀ y ∈ prodSet C, HasGradientAt f (grad y) y) →
    (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖) →
    (∀ y ∈ prodSet C, flow ≤ f y) →
    IsKActivated I K → IsShortRun C grad I (fun _ => L) x v → ∀ n : ℕ, 1 ≤ n →
      (∑ p ∈ Finset.range n, (partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
          extraGap C grad I K x (p * K))) / n ≤
        2 * (f (x 0) - flow) / n + K * L * D ^ 2 / 2 ∧
      (4 * (f (x 0) - flow) ≤ n * K * L * D ^ 2 →
        (∑ p ∈ Finset.range n, (partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
          extraGap C grad I K x (p * K))) / n ≤ 2 * D * Real.sqrt ((f (x 0) - flow) * K * L / n))

/-- **Lemma 2.1** (progress for convex objectives). Let the blocks be convex and compact with
`‖y - z‖ ≤ D` on `C`, `f` convex on `C` with gradient `grad` there and minimizer `x⋆ ∈ C`, let
Assumption 1.1 hold, and let a run of BCFW with short steps for estimates `M_t > 0` satisfy the
condition of Fact 2.1, `f(x_t) - f(x_{t+1}) - ⟪∇f(x_{t+1}), x_t - x_{t+1}⟫ ≥
‖∇f(x_t) - ∇f(x_{t+1})‖²/(2M_{t+1})`, as the adaptive Algorithm 2 ensures. Then `f(x_t)` decreases
and `f(x_t) - f(x_{t+K}) ≥ ρ(f(x_t) - f(x⋆) + A_t, ∑_{k=1}^K M_{t+k} D²)`. -/
def ConvexProgress : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (C : ∀ i, Set (E i))
    (f : PiLp 2 E → ℝ) (grad : PiLp 2 E → PiLp 2 E) (D : ℝ) (K : ℕ) (I : ℕ → Finset ι)
    (M : ℕ → ℝ) (x v : ℕ → PiLp 2 E) (xstar : PiLp 2 E), (∀ i, Convex ℝ (C i)) →
    (∀ i, IsCompact (C i)) → (∀ i, (C i).Nonempty) →
    (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) → ConvexOn ℝ (prodSet C) f →
    (∀ y ∈ prodSet C, HasGradientAt f (grad y) y) →
    xstar ∈ prodSet C → (∀ y ∈ prodSet C, f xstar ≤ f y) → (∀ t, 0 < M t) → IsKActivated I K →
    IsShortRun C grad I M x v →
    (∀ t, ‖grad (x t) - grad (x (t + 1))‖ ^ 2 / (2 * M (t + 1)) ≤
      f (x t) - f (x (t + 1)) - ⟪grad (x (t + 1)), x t - x (t + 1)⟫_ℝ) →
      (∀ t, f (x (t + 1)) ≤ f (x t)) ∧ ∀ t,
        huber (f (x t) - f xstar + extraGap C grad I K x t)
          (∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2) ≤ f (x t) - f (x (t + K))

/-- **Corollary 2.2** (short steps for convex objectives). Let `f` be convex on the whole space with
an `L`-Lipschitz gradient `grad`, `L > 0`, and `x⋆ ∈ C` a minimizer of `f` on `C`. In the setting of
Lemma 3.2, `h_n = f(x_{nK}) - f(x⋆)` satisfies `h_1 ≤ KLD²/2 - A_0` and, for `n ≥ 2`,
`h_n ≤ 2KLD²/(n - 1 + 2KLD²/h_1 + ∑_{p=1}^{n-1} (2A_{pK}/h_1 + (A_{pK}/h_1)²))`. -/
def ShortStepConvexRate : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (C : ∀ i, Set (E i))
    (f : PiLp 2 E → ℝ) (grad : PiLp 2 E → PiLp 2 E) (L D : ℝ) (K : ℕ) (I : ℕ → Finset ι)
    (x v : ℕ → PiLp 2 E) (xstar : PiLp 2 E), (∀ i, Convex ℝ (C i)) →
    (∀ i, IsCompact (C i)) → (∀ i, (C i).Nonempty) → 0 < L → 0 < D → 1 ≤ K →
    (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) → ConvexOn ℝ Set.univ f →
    (∀ y, HasGradientAt f (grad y) y) → (∀ y z, ‖grad y - grad z‖ ≤ L * ‖y - z‖) →
    xstar ∈ prodSet C → (∀ y ∈ prodSet C, f xstar ≤ f y) → IsKActivated I K →
    IsShortRun C grad I (fun _ => L) x v →
      f (x K) - f xstar ≤ K * L * D ^ 2 / 2 - extraGap C grad I K x 0 ∧
      ∀ n : ℕ, 2 ≤ n → f (x (n * K)) - f xstar ≤ 2 * (K * L * D ^ 2) /
        ((n : ℝ) - 1 + 2 * (K * L * D ^ 2) / (f (x K) - f xstar) +
          ∑ p ∈ Finset.Ico 1 n, (2 * extraGap C grad I K x (p * K) / (f (x K) - f xstar) +
            (extraGap C grad I K x (p * K) / (f (x K) - f xstar)) ^ 2))

/-- The smoothness estimates of the adaptive Algorithm 2 with parameters `η` and `τ`: in every
iteration the estimate is multiplied by `η` and then by `τ` some number `j` of times, and it is only
increased after the condition of Fact 2.1 failed. For a convex `L`-smooth objective the condition
holds for every estimate at least `L` (Fact 2.1), so after an increase `M_{t+1}/τ < L`. -/
def IsAdaptiveEstimates (M : ℕ → ℝ) (η τ L : ℝ) : Prop :=
  0 < M 0 ∧ ∀ t, ∃ j : ℕ, M (t + 1) = τ ^ j * (η * M t) ∧ (1 ≤ j → M (t + 1) < τ * L)

/-- **Remark 2.1.** For `0 < η ≤ 1 < τ` and `L > 0`, the adaptive estimates satisfy
`M_t ≤ max(η^t M_0, τL)`. -/
def AdaptiveEstimateBound : Prop :=
  ∀ (M : ℕ → ℝ) (η τ L : ℝ), 0 < η → η ≤ 1 → 1 < τ → 0 < L → IsAdaptiveEstimates M η τ L →
    (∀ t, 0 < M t) ∧ ∀ t, M t ≤ max (η ^ t * M 0) (τ * L)

/-- **Theorem 2.2** (adaptive BCFW for convex objectives). In the setting of Lemma 2.1 with the
adaptive estimates of Algorithm 2, `h_n = f(x_{nK}) - f(x⋆)` satisfies
`h_n ≤ K max(η^{(n-1)K+1} M_0, τL) D²/2 - A_{(n-1)K}` for every `n ≥ 1`. If `η^{n_0 K} M_0 ≤ τL`,
then `h_{n_0+1} ≤ KτLD²/2 - A_{n_0 K}` and, for `q ≥ 2`,
`h_{n_0+q} ≤ 2KτLD²/(q - 1 + 2KτLD²/h_{n_0+1} + ∑_{p=1}^{q-1} (2A_{(n_0+p)K}/h_{n_0+1} +
(A_{(n_0+p)K}/h_{n_0+1})²))`. -/
def AdaptiveRate : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] (C : ∀ i, Set (E i))
    (f : PiLp 2 E → ℝ) (grad : PiLp 2 E → PiLp 2 E) (L D η τ : ℝ) (K : ℕ) (I : ℕ → Finset ι)
    (M : ℕ → ℝ) (x v : ℕ → PiLp 2 E) (xstar : PiLp 2 E), (∀ i, Convex ℝ (C i)) →
    (∀ i, IsCompact (C i)) → (∀ i, (C i).Nonempty) → 0 < L → 0 < D → 1 ≤ K → 0 < η → η ≤ 1 →
    1 < τ → (∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) → ConvexOn ℝ (prodSet C) f →
    (∀ y ∈ prodSet C, HasGradientAt f (grad y) y) → xstar ∈ prodSet C →
    (∀ y ∈ prodSet C, f xstar ≤ f y) → IsKActivated I K → IsAdaptiveEstimates M η τ L →
    IsShortRun C grad I M x v →
    (∀ t, ‖grad (x t) - grad (x (t + 1))‖ ^ 2 / (2 * M (t + 1)) ≤
      f (x t) - f (x (t + 1)) - ⟪grad (x (t + 1)), x t - x (t + 1)⟫_ℝ) →
      (∀ n : ℕ, 1 ≤ n → f (x (n * K)) - f xstar ≤
        K * max (η ^ ((n - 1) * K + 1) * M 0) (τ * L) * D ^ 2 / 2 -
          extraGap C grad I K x ((n - 1) * K)) ∧
      ∀ n₀ : ℕ, η ^ (n₀ * K) * M 0 ≤ τ * L →
        f (x ((n₀ + 1) * K)) - f xstar ≤ K * τ * L * D ^ 2 / 2 - extraGap C grad I K x (n₀ * K) ∧
        ∀ q : ℕ, 2 ≤ q → f (x ((n₀ + q) * K)) - f xstar ≤ 2 * (K * τ * L * D ^ 2) /
          ((q : ℝ) - 1 + 2 * (K * τ * L * D ^ 2) / (f (x ((n₀ + 1) * K)) - f xstar) +
            ∑ p ∈ Finset.Ico 1 q, (2 * extraGap C grad I K x ((n₀ + p) * K) /
              (f (x ((n₀ + 1) * K)) - f xstar) +
              (extraGap C grad I K x ((n₀ + p) * K) / (f (x ((n₀ + 1) * K)) - f xstar)) ^ 2))

end Lemmata.BlockFW

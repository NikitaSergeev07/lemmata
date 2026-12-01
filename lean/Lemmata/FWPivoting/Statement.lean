module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Lemmata.BPCG.Statement

@[expose] public section

/-!
# The pivoting framework: statements

The pivoting meta algorithm keeps the active set of a Frank–Wolfe-type algorithm small. Points
`s ∈ ℝ^n` are lifted to `s̃ = (s, 0, 1) ∈ ℝ^{n+2}`, and the algorithm maintains an invertible basis
`M ∈ ℝ^{(n+2) × (n+2)}` and weights `λ ≥ 0` with `Mλ = x̃`: the vertex columns of `M` (those with
row `n+1` equal to zero) are the lifted active vertices, and the other columns keep `M` invertible.
After every convex-combination update of the underlying algorithm, a single pivot step of the
simplex method brings a new vertex into the basis. Rows `n+1` and `n+2` are the indices `n` and
`n+1` of `Fin (n+2)`.

States and updates are weighted active sets in the sense of the core (`IsWeightedState`), and over
the probability simplex the steps of blended pairwise conditional gradients (`BPCG.IsBPCGStep`) are
blended pairwise steps in the sense of Appendix C.
-/

namespace Lemmata.FWPivoting

open Matrix Lemmata.FrankWolfe

/-- The lifted vector `x̃ = (x, 0, 1) ∈ ℝ^{n+2}` of `x ∈ ℝ^n`. -/
def ext {n : ℕ} (x : Fin n → ℝ) : Fin (n + 2) → ℝ := fun i =>
  if h : (i : ℕ) < n then x ⟨i, h⟩ else if (i : ℕ) = n then 0 else 1

/-- Row `n+1` of a matrix with `n+2` rows. -/
def rowA (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- Row `n+2` of a matrix with `n+2` rows. -/
def rowB (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- The first `n` coordinates of a vector of `ℝ^{n+2}`. -/
def dec {n : ℕ} (w : Fin (n + 2) → ℝ) : Fin n → ℝ := fun j => w ⟨j, by omega⟩

/-- Column `i` of a matrix. -/
def column {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (i : Fin (n + 2)) :
    Fin (n + 2) → ℝ := fun r => M r i

/-- A state of the pivoting meta algorithm for the point `x` (the invariant of Theorem 4.2):
`M` is invertible with row `n+1` nonnegative and row `n+2` at least one, the weights are
nonnegative with `Mλ = x̃`, and every vertex column (row `n+1` zero) has positive weight and is a
lifted point (row `n+2` one). -/
def IsPMState {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lam : Fin (n + 2) → ℝ)
    (x : Fin n → ℝ) : Prop :=
  M.det ≠ 0 ∧ (∀ i, 0 ≤ M (rowA n) i) ∧ (∀ i, 1 ≤ M (rowB n) i) ∧ (∀ i, 0 ≤ lam i) ∧
    M *ᵥ lam = ext x ∧ ∀ i, M (rowA n) i = 0 → 0 < lam i ∧ M (rowB n) i = 1

open Classical in
/-- The active set of a state: the points whose lifts are the vertex columns. -/
noncomputable def activeSet {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    Finset (Fin n → ℝ) :=
  (Finset.univ.filter fun i => M (rowA n) i = 0).image fun i => dec (column M i)

open Classical in
/-- The weight of the point `s` in the state `(M, λ)`. -/
noncomputable def weight {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (lam : Fin (n + 2) → ℝ) (s : Fin n → ℝ) : ℝ :=
  ∑ i, if M (rowA n) i = 0 ∧ dec (column M i) = s then lam i else 0

/-- The weights `β` of the points of the vertex columns of `N`, and zero on the other columns
(the vectors `λ` and `μ` of Algorithm 5). -/
noncomputable def colWeights {n : ℕ} (N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (β : (Fin n → ℝ) → ℝ) (i : Fin (n + 2)) : ℝ :=
  open Classical in if N (rowA n) i = 0 then β (dec (column N i)) else 0

/-- The ratio test: `k` attains `min_{r_i < 0} -μ_i/r_i`. -/
def IsRatioIndex {n : ℕ} (r mu : Fin (n + 2) → ℝ) (k : Fin (n + 2)) : Prop :=
  r k < 0 ∧ ∀ i, r i < 0 → -mu k / r k ≤ -mu i / r i

/-- The weights after the pivot, with the entering column `k` carrying `β_v + θ*` and
`θ* = -μ_k/r_k`. -/
noncomputable def pivotWeights {n : ℕ} (r mu : Fin (n + 2) → ℝ) (bv : ℝ) (k i : Fin (n + 2)) :
    ℝ :=
  if i = k then bv + -mu k / r k else mu i + -mu k / r k * r i

/-- The weights after the pivot as printed in Line 11 of Algorithm 5, with `λ_k = θ*`. -/
noncomputable def paperPivotWeights {n : ℕ} (r mu : Fin (n + 2) → ℝ) (k i : Fin (n + 2)) : ℝ :=
  if i = k then -mu k / r k else mu i + -mu k / r k * r i

/-- The cleanup of Algorithm 5: column `ℓ` is added to every vertex column of weight zero. -/
noncomputable def mergeCols {n : ℕ} (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (lam : Fin (n + 2) → ℝ) (ℓ : Fin (n + 2)) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  open Classical in fun r i => if lam i = 0 ∧ Q (rowA n) i = 0 then Q r i + Q r ℓ else Q r i

/-- The initial basis `(x̃_0, D_n)` with `D_n = (I_n, 0; 1ᵀ, 1; 1ᵀ, 1)`. -/
def initBasis {n : ℕ} (x0 : Fin n → ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun r c =>
  if (c : ℕ) = 0 then ext x0 r else if (r : ℕ) < n then (if (r : ℕ) + 1 = c then 1 else 0) else 1

/-- Runs of the pivoting meta algorithm (Algorithm 4) on top of convex-combination updates: in
iteration `t` the underlying algorithm produces weights `β_t`, positive exactly on the finite set
`T_t`, representing `x_{t+1}`, and either uses only active points or adds one new point `v`; the
active set cleanup then either reweights the basis or performs one pivot step, and adds a column
`ℓ` with nonzero row `n+1` to the vertex columns of weight zero. -/
def IsPMRun {n : ℕ} (x : ℕ → Fin n → ℝ) (β : ℕ → (Fin n → ℝ) → ℝ)
    (T : ℕ → Finset (Fin n → ℝ)) (M : ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (lam : ℕ → Fin (n + 2) → ℝ) : Prop :=
  M 0 = initBasis (x 0) ∧ lam 0 = Pi.single 0 1 ∧
  ∀ t, (∀ s, 0 ≤ β t s) ∧ (∀ s, 0 < β t s ↔ s ∈ T t) ∧
    ∑ s ∈ T t, β t s • ext s = ext (x (t + 1)) ∧
    ((T t ⊆ activeSet (M t) ∧ ∃ ℓ, M t (rowA n) ℓ ≠ 0 ∧
        M (t + 1) = mergeCols (M t) (colWeights (M t) (β t)) ℓ ∧
        lam (t + 1) = colWeights (M t) (β t)) ∨
      ∃ (v : Fin n → ℝ) (r : Fin (n + 2) → ℝ) (k ℓ : Fin (n + 2)), v ∈ T t ∧
        v ∉ activeSet (M t) ∧ T t ⊆ insert v (activeSet (M t)) ∧ M t *ᵥ r = -ext v ∧
        IsRatioIndex r (colWeights (M t) (β t)) k ∧ (M t).updateCol k (ext v) (rowA n) ℓ ≠ 0 ∧
        M (t + 1) = mergeCols ((M t).updateCol k (ext v))
          (pivotWeights r (colWeights (M t) (β t)) (β t v) k) ℓ ∧
        lam (t + 1) = pivotWeights r (colWeights (M t) (β t)) (β t v) k)

/-- **States are weighted active sets** (Theorem 4.2, Properties 1 and 3). In a state for `x`,
every active point has positive weight, and the active set with these weights is a weighted active
set of `x` (`IsWeightedState` of the core) over every finite set `V` containing it: the weights
are nonnegative, vanish off the active set, sum to one and represent `x`. -/
def StateRepresentation : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lam : Fin (n + 2) → ℝ) (x : Fin n → ℝ),
    IsPMState M lam x →
      (∀ s ∈ activeSet M, 0 < weight M lam s) ∧
      ∀ V : Finset (Fin n → ℝ), activeSet M ⊆ V →
        IsWeightedState V x (activeSet M) (weight M lam)

/-- **Updates are weighted active sets.** The update of the underlying algorithm in
Proposition 4.1 and in runs, weights `β ≥ 0` that are positive exactly on `T` with
`∑_{s ∈ T} β_s s̃ = ỹ`, is the same as a weighted active set `(T, β)` of `y` with positive
weights, over every finite set `V` containing `T`. -/
def UpdateWeighted : Prop :=
  ∀ (n : ℕ) (β : (Fin n → ℝ) → ℝ) (T : Finset (Fin n → ℝ)) (y : Fin n → ℝ)
    (V : Finset (Fin n → ℝ)), T ⊆ V →
      ((∀ s, 0 ≤ β s) ∧ (∀ s, 0 < β s ↔ s ∈ T) ∧ ∑ s ∈ T, β s • ext s = ext y ↔
        IsWeightedState V y T β ∧ ∀ s ∈ T, 0 < β s)

/-- **Proposition 4.1**, no new point (Lines 1–3 of Algorithm 5). If the update only uses active
points, reweighting the basis and cleaning up gives a state for the new point whose active set is
contained in the new support `T`. -/
def CleanupNoNewPoint : Prop :=
  ∀ (n : ℕ) (N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lamOld : Fin (n + 2) → ℝ)
    (x y : Fin n → ℝ) (β : (Fin n → ℝ) → ℝ) (T : Finset (Fin n → ℝ)) (ℓ : Fin (n + 2)),
    IsPMState N lamOld x → (∀ s, 0 ≤ β s) → (∀ s, 0 < β s ↔ s ∈ T) →
    ∑ s ∈ T, β s • ext s = ext y → T ⊆ activeSet N → N (rowA n) ℓ ≠ 0 →
      IsPMState (mergeCols N (colWeights N β) ℓ) (colWeights N β) y ∧
      activeSet (mergeCols N (colWeights N β) ℓ) ⊆ T

/-- **Proposition 4.1** (corrected), one new point `v` (Lines 4–12 of Algorithm 5). With
`Nr = -ṽ`, a ratio index `k`, the pivot weights with `λ_k = β_v + θ*`, the basis `Q` with column
`k` replaced by `ṽ` and the cleanup, the result is a state for the new point. Its active set lies
in `T ∪ S` for the old active set `S`, and in `T` if no active point was dropped. -/
def CleanupNewPoint : Prop :=
  ∀ (n : ℕ) (N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lamOld : Fin (n + 2) → ℝ)
    (x y : Fin n → ℝ) (β : (Fin n → ℝ) → ℝ) (T : Finset (Fin n → ℝ)) (v : Fin n → ℝ)
    (r : Fin (n + 2) → ℝ) (k ℓ : Fin (n + 2)),
    IsPMState N lamOld x → (∀ s, 0 ≤ β s) → (∀ s, 0 < β s ↔ s ∈ T) →
    ∑ s ∈ T, β s • ext s = ext y → v ∈ T → v ∉ activeSet N → T ⊆ insert v (activeSet N) →
    N *ᵥ r = -ext v → IsRatioIndex r (colWeights N β) k → N.updateCol k (ext v) (rowA n) ℓ ≠ 0 →
      IsPMState (mergeCols (N.updateCol k (ext v)) (pivotWeights r (colWeights N β) (β v) k) ℓ)
        (pivotWeights r (colWeights N β) (β v) k) y ∧
      activeSet (mergeCols (N.updateCol k (ext v)) (pivotWeights r (colWeights N β) (β v) k) ℓ)
        ⊆ T ∪ activeSet N ∧
      (activeSet N ⊆ T → activeSet (mergeCols (N.updateCol k (ext v))
        (pivotWeights r (colWeights N β) (β v) k) ℓ) ⊆ T)

/-- **The pivot is always possible** (proof of Proposition 4.1). In a state, `Nr = -ṽ` has a
solution with a negative entry, so a ratio index exists, and every invertible basis has a column
with nonzero row `n+1`. -/
def PivotExists : Prop :=
  ∀ (n : ℕ) (N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lamOld : Fin (n + 2) → ℝ)
    (x v : Fin n → ℝ) (mu : Fin (n + 2) → ℝ), IsPMState N lamOld x →
      (∃ r, N *ᵥ r = -ext v) ∧ (∀ r, N *ᵥ r = -ext v → ∃ k, IsRatioIndex r mu k) ∧
      ∀ Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, Q.det ≠ 0 → ∃ ℓ, Q (rowA n) ℓ ≠ 0

/-- **Theorem 4.2** (corrected). Along every run of the pivoting meta algorithm, `(M_t, λ_t)` is a
state for `x_t`, the active set has at most `n + 1` points, and each new active set lies in the
support of the update together with the previous active set. -/
def PMProperties : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → ℝ) (β : ℕ → (Fin n → ℝ) → ℝ) (T : ℕ → Finset (Fin n → ℝ))
    (M : ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lam : ℕ → Fin (n + 2) → ℝ),
    IsPMRun x β T M lam → ∀ t,
      IsPMState (M t) (lam t) (x t) ∧ (activeSet (M t)).card ≤ n + 1 ∧
      activeSet (M (t + 1)) ⊆ T t ∪ activeSet (M t)

/-- **The pivoting meta algorithm keeps weighted active sets.** If a run starts at a point of the
finite set `V` and every update uses points of `V` only, then every state of the run is a weighted
active set over `V` with positive weights and at most `n + 1` points. -/
def PMWeightedStates : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → ℝ) (β : ℕ → (Fin n → ℝ) → ℝ) (T : ℕ → Finset (Fin n → ℝ))
    (M : ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lam : ℕ → Fin (n + 2) → ℝ)
    (V : Finset (Fin n → ℝ)), IsPMRun x β T M lam → x 0 ∈ V → (∀ t, T t ⊆ V) → ∀ t,
      IsWeightedState V (x t) (activeSet (M t)) (weight (M t) (lam t)) ∧
      (∀ s ∈ activeSet (M t), 0 < weight (M t) (lam t) s) ∧ (activeSet (M t)).card ≤ n + 1

/-- **Theorem 5.1 and Corollary 5.2.** In a state, the active points are affinely independent;
hence if they lie in a set `C⋆`, there are at most `dim C⋆ + 1` of them. -/
def ActiveSetDimension : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lam : Fin (n + 2) → ℝ) (x : Fin n → ℝ)
    (Cstar : Set (Fin n → ℝ)), IsPMState M lam x →
      AffineIndependent ℝ (fun s : activeSet M => (s : Fin n → ℝ)) ∧
      ((activeSet M : Set (Fin n → ℝ)) ⊆ Cstar →
        (activeSet M).card ≤ Module.finrank ℝ (vectorSpan ℝ Cstar) + 1)

/-- **The pairwise update** (Section 3.1). For `η ≠ 1`, a pairwise update
`x + η(v - a)` is the away update `y = x + η/(1-η) (x - a)` followed by the Frank–Wolfe update
`y + η(v - y)`. -/
def PairwiseDecomposition : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (x a v : E) (η : ℝ), η ≠ 1 →
    x + η • (v - a) = (x + (η / (1 - η)) • (x - a)) +
      η • (v - (x + (η / (1 - η)) • (x - a)))

/-- **Algorithm 5 as printed fails.** For `n = 1`, the initial basis at `x_0 = 0`, and the
Frank–Wolfe update to `v = 1` with step size `1/2`, the hypotheses of Proposition 4.1 hold, but
the printed weights (`λ_k = θ*`) do not represent the new point `1/2`. -/
def PaperPivotFails : Prop :=
  ∃ (β : (Fin 1 → ℝ) → ℝ) (T : Finset (Fin 1 → ℝ)) (v y : Fin 1 → ℝ) (r : Fin 3 → ℝ) (k : Fin 3),
    (∀ s, 0 ≤ β s) ∧ (∀ s, 0 < β s ↔ s ∈ T) ∧ ∑ s ∈ T, β s • ext s = ext y ∧ v ∈ T ∧
    v ∉ activeSet (initBasis (0 : Fin 1 → ℝ)) ∧ T ⊆ insert v (activeSet (initBasis 0)) ∧
    initBasis 0 *ᵥ r = -ext v ∧ IsRatioIndex r (colWeights (initBasis 0) β) k ∧
    (initBasis 0).updateCol k (ext v) *ᵥ paperPivotWeights r (colWeights (initBasis 0) β) k ≠
      ext y

/-- **The active set can leave the support** (Theorem 4.2, Property 4, fails). In the unit square,
after Frank–Wolfe steps from `(0,0)` to `(1,1)` and `(1,0)`, a pairwise update that moves all
weight from `(1,0)` to `(0,1)` drops `(1,0)` from the support, but the pivot brings it back into
the active set. -/
def ActiveSetLeavesSupport : Prop :=
  ∃ (N : Matrix (Fin 4) (Fin 4) ℝ) (lamOld : Fin 4 → ℝ) (x y v b : Fin 2 → ℝ)
    (β : (Fin 2 → ℝ) → ℝ) (T : Finset (Fin 2 → ℝ)) (r : Fin 4 → ℝ) (k ℓ : Fin 4),
    IsPMState N lamOld x ∧ (∀ s, 0 ≤ β s) ∧ (∀ s, 0 < β s ↔ s ∈ T) ∧
    ∑ s ∈ T, β s • ext s = ext y ∧ v ∈ T ∧ v ∉ activeSet N ∧ T ⊆ insert v (activeSet N) ∧
    N *ᵥ r = -ext v ∧ IsRatioIndex r (colWeights N β) k ∧ N.updateCol k (ext v) (rowA 2) ℓ ≠ 0 ∧
    b ∈ activeSet (mergeCols (N.updateCol k (ext v)) (pivotWeights r (colWeights N β) (β v) k) ℓ) ∧
    b ∉ T

/-! ### Active set identification for BPFW over the simplex (Appendix C) -/

/-- Points of the probability simplex. -/
def IsSimplexPt {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- The multiplier `λ_i(x) = ⟨∇f(x), e_i - x⟩` of coordinate `i` for the gradient `g` at `x`. -/
def mult {n : ℕ} (g x : Fin n → ℝ) (i : Fin n) : ℝ :=
  g i - ∑ j, g j * x j

/-- One iteration of the blended pairwise Frank–Wolfe algorithm over the simplex (Algorithm 7) with
gradient `g` at `x`: the away vertex `a` and the local Frank–Wolfe vertex `w` maximize and minimize
`g` over the support of `x`, and the Frank–Wolfe vertex `v` minimizes `g`. If
`⟨g, v - x⟩ ≥ ⟨g, w - a⟩` the algorithm moves weight `η ≤ x_a` from `a` to `w`, with the step
size lower bound `η ≥ min(x_a, ⟨g, a - w⟩/(L‖e_w - e_a‖²))` of Assumption 1; otherwise it takes a
Frank–Wolfe step towards `v`. -/
def IsBPFWStep {n : ℕ} (L : ℝ) (g x x' : Fin n → ℝ) : Prop :=
  ∃ a w v : Fin n, 0 < x a ∧ 0 < x w ∧ (∀ i, 0 < x i → g i ≤ g a) ∧
    (∀ i, 0 < x i → g w ≤ g i) ∧ (∀ i, g v ≤ g i) ∧
    ((g w - g a ≤ g v - ∑ j, g j * x j ∧ ∃ η, 0 ≤ η ∧ η ≤ x a ∧
        min (x a) ((g a - g w) / (2 * L)) ≤ η ∧ x' = x + η • (Pi.single w 1 - Pi.single a 1)) ∨
      (g v - ∑ j, g j * x j < g w - g a ∧ ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧
        x' = x + η • (Pi.single v 1 - x)))

/-- The coordinates with positive multiplier at `x⋆` that are positive at `y` (the set `J`). -/
noncomputable def identSet {n : ℕ} (gs xs y : Fin n → ℝ) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => 0 < mult gs xs i ∧ 0 < y i

/-- **Lemma 9.1** (BPFW step multipliers). The choice between the two steps compares the spread
`λ_a - λ_w` of the multipliers on the support with the Frank–Wolfe gap `-λ_v`, and a coordinate
outside the support with positive multiplier stays zero. -/
def StepMultipliers : Prop :=
  ∀ (n : ℕ) (L : ℝ) (g x x' : Fin n → ℝ), IsSimplexPt x →
    (∀ a w v : Fin n, (g w - g a ≤ g v - ∑ j, g j * x j ↔ -mult g x v ≤ mult g x a - mult g x w)) ∧
    (IsBPFWStep L g x x' → ∀ j, x j = 0 → 0 < mult g x j → x' j = 0)

/-- **Lemma 3.1 of Bomze, Rinaldi and Zeffiro.** Let `x⋆` be stationary on the simplex (all
multipliers nonnegative), let the gradient be `L`-Lipschitz in the `ℓ¹` norms between `x` and
`x⋆`, and let `δ` bound the multipliers at `x⋆` of the coordinates outside
`O = {i : λ_i(x⋆) > 0, x_i = 0}`. Then `|λ_i(x) - λ_i(x⋆)| ≤ ‖x - x⋆‖₁ (L + δ/2)` for all `i`. -/
def MultiplierPerturbation : Prop :=
  ∀ (n : ℕ) (L δ : ℝ) (g gs x xs : Fin n → ℝ), IsSimplexPt x → IsSimplexPt xs →
    (∀ i, 0 ≤ mult gs xs i) → ∑ i, |g i - gs i| ≤ L * ∑ i, |x i - xs i| →
    (∀ i, (mult gs xs i = 0 ∨ 0 < x i) → mult gs xs i ≤ δ) →
      ∀ i, |mult g x i - mult gs xs i| ≤ (∑ j, |x j - xs j|) * (L + δ / 2)

/-- **Lemma 9.2** (bounds on the multipliers). In the setting of Lemma 3.1, if
`‖x - x⋆‖₁ < h`, the multipliers of the coordinates with zero multiplier at `x⋆` are below
`h(L + δ/2)`, and those with multiplier at least `δ_min` at `x⋆` exceed `δ_min - h(L + δ/2)`. -/
def MultiplierBounds : Prop :=
  ∀ (n : ℕ) (L δ dmin h : ℝ) (g gs x xs : Fin n → ℝ), IsSimplexPt x → IsSimplexPt xs →
    (∀ i, 0 ≤ mult gs xs i) → ∑ i, |g i - gs i| ≤ L * ∑ i, |x i - xs i| →
    (∀ i, (mult gs xs i = 0 ∨ 0 < x i) → mult gs xs i ≤ δ) → 0 < L + δ / 2 →
    ∑ i, |x i - xs i| < h →
      (∀ i, mult gs xs i = 0 → mult g x i < h * (L + δ / 2)) ∧
      (∀ j, dmin ≤ mult gs xs j → dmin - h * (L + δ / 2) < mult g x j)

/-- **Theorem 9.3** (BPFW identification). Let `x⋆` be stationary on the simplex, let the
gradient be `L`-Lipschitz in the `ℓ¹` norms, let `δ_min > 0` bound the positive multipliers at
`x⋆` from below and `δ` bound the multipliers at `x⋆` outside `O` from above. If
`‖x - x⋆‖₁ < h⋆ = δ_min/(3L + max(δ, δ_min))`, one BPFW iteration from `x` removes a coordinate
from `J = {i : λ_i(x⋆) > 0, x_i > 0}` unless `J` is empty: `|J⁺| ≤ max(0, |J| - 1)`. -/
def BPFWIdentification : Prop :=
  ∀ (n : ℕ) (L δ dmin : ℝ) (grad : (Fin n → ℝ) → Fin n → ℝ) (x x' xs : Fin n → ℝ),
    0 < L → 0 < dmin → IsSimplexPt x → IsSimplexPt xs → (∀ i, 0 ≤ mult (grad xs) xs i) →
    ∑ i, |grad x i - grad xs i| ≤ L * ∑ i, |x i - xs i| →
    (∀ j, 0 < mult (grad xs) xs j → dmin ≤ mult (grad xs) xs j) →
    (∀ i, (mult (grad xs) xs i = 0 ∨ 0 < x i) → mult (grad xs) xs i ≤ δ) →
    ∑ i, |x i - xs i| < dmin / (3 * L + max δ dmin) → IsBPFWStep L (grad x) x x' →
      (identSet (grad xs) xs x').card ≤ (identSet (grad xs) xs x).card - 1

/-! ### Blended pairwise conditional gradients over the simplex -/

/-- The vertices `e_1, …, e_n` of the probability simplex. -/
noncomputable def simplexVertices (n : ℕ) : Finset (Fin n → ℝ) :=
  Finset.univ.image fun i : Fin n => Pi.single i (1 : ℝ)

/-- The gradient vector `(f'(x) e_i)_i` of `f` at `x`. -/
noncomputable def gradVec {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ f x (Pi.single i 1)

/-- The gradient of `f` is `L`-Lipschitz in the `ℓ¹` norms on the probability simplex:
`‖∇f(y) - ∇f(z)‖₁ ≤ L ‖y - z‖₁`, the convention of Appendix C. -/
def IsL1Lipschitz {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L : ℝ) : Prop :=
  ∀ y z : Fin n → ℝ, IsSimplexPt y → IsSimplexPt z →
    ∑ i, |gradVec f y i - gradVec f z i| ≤ L * ∑ i, |y i - z i|

/-- **BPCG makes blended pairwise steps.** Over the probability simplex with the unit vectors as
vertices, let `(x, S, λ)` be a weighted active set with positive weights, so that `S` is the
support of `x` and `λ(e_i) = x_i`. Let `f` be differentiable on the simplex with gradient
`L`-Lipschitz in the `ℓ¹` norms there. Then every step of blended pairwise conditional gradients
(`BPCG.IsBPCGStep`, with exact line search) from `x`, with an away vertex and a local Frank–Wolfe
vertex of `S` and a Frank–Wolfe vertex, is a blended pairwise step for the gradient at `x`: exact
line search satisfies Assumption 1. -/
def BPCGStepIsBPFWStep : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ) (x : Fin n → ℝ) (S : Finset (Fin n → ℝ))
    (lam : (Fin n → ℝ) → ℝ) (a s w x' : Fin n → ℝ) (S' : Finset (Fin n → ℝ))
    (lam' : (Fin n → ℝ) → ℝ),
    0 < L → (∀ y, IsSimplexPt y → DifferentiableAt ℝ f y) → IsL1Lipschitz f L →
    IsWeightedState (simplexVertices n) x S lam → (∀ u ∈ S, 0 < lam u) →
    a ∈ S → (∀ u ∈ S, fderiv ℝ f x u ≤ fderiv ℝ f x a) →
    s ∈ S → (∀ u ∈ S, fderiv ℝ f x s ≤ fderiv ℝ f x u) →
    w ∈ simplexVertices n → (∀ u ∈ simplexVertices n, fderiv ℝ f x w ≤ fderiv ℝ f x u) →
    BPCG.IsBPCGStep f x S lam a s w x' S' lam' →
      IsBPFWStep L (gradVec f x) x x'

/-- **Theorem 9.3 for BPCG**, the statement of the paper for Algorithm 7 with line search. Let
`f` be differentiable on the probability simplex with gradient `L`-Lipschitz in the `ℓ¹` norms
there, let `x⋆` be stationary, let `δ_min > 0` bound the positive multipliers at `x⋆` from below
and `δ` bound the multipliers at `x⋆` outside `O` from above. Along every run of blended pairwise
conditional gradients over the simplex (`BPCG.IsBPCGRun`), every iterate with
`‖x_t - x⋆‖₁ < h⋆ = δ_min/(3L + max(δ, δ_min))` satisfies `|J_{t+1}| ≤ max(0, |J_t| - 1)`. -/
def BPCGIdentification : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L δ dmin : ℝ) (x : ℕ → Fin n → ℝ)
    (S : ℕ → Finset (Fin n → ℝ)) (lam : ℕ → (Fin n → ℝ) → ℝ) (xs : Fin n → ℝ),
    0 < L → 0 < dmin → (∀ y, IsSimplexPt y → DifferentiableAt ℝ f y) → IsL1Lipschitz f L →
    BPCG.IsBPCGRun (simplexVertices n) f x S lam → IsSimplexPt xs →
    (∀ i, 0 ≤ mult (gradVec f xs) xs i) →
    (∀ j, 0 < mult (gradVec f xs) xs j → dmin ≤ mult (gradVec f xs) xs j) → ∀ t : ℕ,
    (∀ i, (mult (gradVec f xs) xs i = 0 ∨ 0 < x t i) → mult (gradVec f xs) xs i ≤ δ) →
    ∑ i, |x t i - xs i| < dmin / (3 * L + max δ dmin) →
      (identSet (gradVec f xs) xs (x (t + 1))).card ≤ (identSet (gradVec f xs) xs (x t)).card - 1

end Lemmata.FWPivoting

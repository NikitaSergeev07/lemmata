module

public import Lemmata.ZeroOnePSD.Defs
public import Lemmata.ZeroOnePSD.Proof.Rounding
public import Lemmata.ZeroOnePSD.Proof.Multipliers
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# The counting theorem

Let the points `p i` be separated by the affine functions `ℓ i`, with values at most `Δ`. For a
set `X` of points, the slack matrix of the functions `ℓ i`, `i ∉ X`, at the points `p j`, `j ∈ X`,
has a PSD factorization `(A, B)` of size `r` if the convex hull of the points of `X` has a PSD
extension of size less than `r`. After the trace normalization, the rows `(a i, b i, A i)`,
`i ∉ X`, lie in a space of dimension `n + 1 + r²`, and at most that many of them generate all
others with multipliers in `[-1, 1]`. The entries of the matrices of these rows are rounded to a
grid. The resulting system determines `X`: a point `p j` belongs to `X` if and only if some
positive semidefinite `Y` of bounded trace satisfies all rows of the system approximately. So
there are at most as many sets `X` as systems.
-/

namespace Lemmata.ZeroOnePSD

open Matrix Lemmata.ExtendedFormulations

variable {ι : Type*} {n : ℕ}

/-- The affine function `z ↦ β + a ⬝ᵥ z`. -/
def affFn (a : Fin n → ℝ) (β : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun z := β + a ⬝ᵥ z
  linear :=
    { toFun := fun z => a ⬝ᵥ z
      map_add' := fun x y => dotProduct_add a x y
      map_smul' := fun c x => dotProduct_smul c a x }
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add]
    ring

theorem affFn_apply (a : Fin n → ℝ) (β : ℝ) (z : Fin n → ℝ) : affFn a β z = β + a ⬝ᵥ z := rfl

/-- A **system**: `D` rows, each empty or a point with an `r × r` table of grid indices. -/
abbrev Code (ι : Type*) (D r G : ℕ) : Type _ :=
  Fin D → Option (ι × (Fin r → Fin r → Fin G))

/-- The matrix of a table of grid indices. -/
noncomputable def gridMatrix (m : ℕ) {r G : ℕ} (g : Fin r → Fin r → Fin G) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun k l => gridVal m (g k l)

/-- The set of points **decoded** from a system: the points `p j` for which some positive
semidefinite `Y` of trace at most `τ` satisfies all rows up to `ε`. -/
def decode (p a : ι → Fin n → ℝ) (b : ι → ℝ) (m : ℕ) (τ ε : ℝ) {D r G : ℕ} (F : Code ι D r G) :
    Set ι :=
  {j | ∃ Y : Matrix (Fin r) (Fin r) ℝ, Y.PosSemidef ∧ Y.trace ≤ τ ∧
    ∀ t i g, F t = some (i, g) → |b i + a i ⬝ᵥ p j - (gridMatrix m g * Y).trace| ≤ ε}

/-- The evaluation of a row `(a, β, U)` at a point `z` and a matrix `Y`, as a linear map of the
row. -/
def rowEval {r : ℕ} (z : Fin n → ℝ) (Y : Matrix (Fin r) (Fin r) ℝ) :
    (Fin n → ℝ) × ℝ × Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] ℝ where
  toFun w := w.2.1 + w.1 ⬝ᵥ z - (w.2.2 * Y).trace
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, Matrix.add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem rowEval_apply {r : ℕ} (z : Fin n → ℝ) (Y : Matrix (Fin r) (Fin r) ℝ) (a : Fin n → ℝ)
    (β : ℝ) (U : Matrix (Fin r) (Fin r) ℝ) :
    rowEval z Y (a, β, U) = β + a ⬝ᵥ z - (U * Y).trace := rfl

variable [Fintype ι] [DecidableEq ι]

/-- **The system of a set.** If the points are separated with values at most `Δ` and the convex
hull of the points of `X` has semidefinite extension complexity less than `r`, then `X` is
decoded from a system with `n + 1 + r²` rows. -/
theorem exists_code (p a : ι → Fin n → ℝ) (b : ι → ℝ) (Δ r : ℕ) (hsep : IsSeparated p a b Δ)
    (X : Finset ι) (hX : xcPSD (convexHull ℝ (p '' (X : Set ι))) < r) :
    ∃ F : Code ι (n + 1 + r ^ 2) r
        (2 * (4 * (n + 1 + r ^ 2) * r * Fintype.card ι * Δ + 1) + 1),
      decode p a b (4 * (n + 1 + r ^ 2) * r * Fintype.card ι * Δ + 1)
        ((Fintype.card ι : ℝ) * Δ) (1 / (4 * ((n : ℝ) + 1 + (r : ℝ) ^ 2))) F = (X : Set ι) := by
  classical
  set D : ℕ := n + 1 + r ^ 2 with hD
  set N : ℕ := Fintype.card ι with hN
  set m : ℕ := 4 * D * r * N * Δ + 1 with hm
  set τ : ℝ := (N : ℝ) * Δ with hτ
  set ε : ℝ := 1 / (4 * ((n : ℝ) + 1 + (r : ℝ) ^ 2)) with hε
  have hDpos : (0 : ℝ) < (n : ℝ) + 1 + (r : ℝ) ^ 2 := by positivity
  have hDcast : (D : ℝ) = (n : ℝ) + 1 + (r : ℝ) ^ 2 := by
    rw [hD]
    push_cast
    ring
  have hεpos : 0 < ε := by positivity
  have hmpos : 0 < m := Nat.succ_pos _
  have hmpos' : (0 : ℝ) < m := by exact_mod_cast hmpos
  -- the rounding error is at most `ε`
  have herr : 1 / (m : ℝ) * r * τ ≤ ε := by
    rw [hε, ← hDcast, hτ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hmpos'
      (by rw [hDcast]; positivity)]
    have : (m : ℝ) = 4 * D * r * N * Δ + 1 := by
      rw [hm]
      push_cast
      ring
    rw [this]
    nlinarith
  -- the slack matrix of the rows outside `X` and the columns in `X`
  let h : {i // i ∉ X} → (Fin n → ℝ) →ᵃ[ℝ] ℝ := fun i => affFn (a i) (b i)
  let v : {j // j ∈ X} → Fin n → ℝ := fun j => p j
  have hv : ∀ j, v j ∈ convexHull ℝ (p '' (X : Set ι)) := fun j =>
    subset_convexHull ℝ _ ⟨j, j.2, rfl⟩
  have hh : ∀ i, ∀ x ∈ convexHull ℝ (p '' (X : Set ι)), 0 ≤ h i x := by
    intro i x hx
    have hconv : Convex ℝ {x | 0 ≤ h i x} := (convex_Ici 0).affine_preimage (h i)
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨j, hj, rfl⟩
    exact hsep.2.1 i j fun e => i.2 (e ▸ hj)
  have h1 := psd_slack_lower_bound_sdp _ h v hv hh
  have h2 : psdRank (slackMatrix h v) ≤ r :=
    calc psdRank (slackMatrix h v) ≤ sdpRank (slackMatrix h v) + 1 := (sdpRank_bounds _).2
      _ ≤ xcPSD (convexHull ℝ (p '' (X : Set ι))) + 1 := by gcongr
      _ ≤ r := Order.add_one_le_of_lt hX
  obtain ⟨A₀, B₀, hf₀⟩ := psdRank_le_iff.mp h2
  obtain ⟨A, B, hf, hA1, hBtr⟩ := exists_normalized hf₀
  have hS : ∀ (i : {i // i ∉ X}) (j : {j // j ∈ X}),
      b i + a i ⬝ᵥ p j = (A i * B j).trace := fun i j => hf.2.2 i j
  -- the left factors are between `0` and the identity
  have hAabs : ∀ i k l, |A i k l| ≤ 1 := fun i k l =>
    abs_apply_le_one (hf.1 i) (one_sub_posSemidef hf.1 hA1 i) k l
  -- the right factors have trace at most `τ`
  have hBτ : ∀ j, (B j).trace ≤ τ := fun j => by
    rw [hBtr j]
    calc ∑ i, slackMatrix h v i j ≤ ∑ _i : {i // i ∉ X}, (Δ : ℝ) :=
          Finset.sum_le_sum fun i _ => hsep.2.2 i j
      _ = (Fintype.card {i // i ∉ X} : ℝ) * Δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ τ := by
          rw [hτ]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Fintype.card_subtype_le _
  -- rounding one row changes its value by at most `ε`
  have hround : ∀ (i : {i // i ∉ X}) (Y : Matrix (Fin r) (Fin r) ℝ), Y.PosSemidef →
      Y.trace ≤ τ →
      |(A i * Y).trace - (gridMatrix m (fun k l => gridIdx m (A i k l)) * Y).trace| ≤ ε := by
    intro i Y hY hYτ
    rw [← Matrix.trace_sub, ← Matrix.sub_mul]
    have hE : ∀ k l, |(A i - gridMatrix m fun k l => gridIdx m (A i k l)) k l| ≤ 1 / (m : ℝ) :=
      fun k l => by
        rw [Matrix.sub_apply, abs_sub_comm]
        exact abs_gridVal_gridIdx_sub_le hmpos (hAabs i k l)
    refine (abs_trace_mul_le hY _ hE).trans (le_trans ?_ herr)
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hYτ (by positivity)
  -- the rows and a generating subfamily with bounded multipliers
  let w : {i // i ∉ X} → (Fin n → ℝ) × ℝ × Matrix (Fin r) (Fin r) ℝ := fun i => (a i, b i, A i)
  obtain ⟨k, f, hk, hν⟩ := exists_bounded_multipliers w
  have hkD : k ≤ D := by
    refine hk.trans (le_of_eq ?_)
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, hD]
    ring
  -- the system
  let F : Code ι D r (2 * m + 1) := fun t =>
    if ht : (t : ℕ) < k then
      some ((f ⟨t, ht⟩ : ι), fun k' l' => gridIdx m (A (f ⟨t, ht⟩) k' l'))
    else none
  have hF : ∀ t i g, F t = some (i, g) → ∃ c : Fin k, i = f c ∧
      g = fun k' l' => gridIdx m (A (f c) k' l') := by
    intro t i g htg
    by_cases ht : (t : ℕ) < k
    · have e : F t = some ((f ⟨t, ht⟩ : ι), fun k' l' => gridIdx m (A (f ⟨t, ht⟩) k' l')) := by
        simp only [F, ht, ↓reduceDIte]
      rw [e, Option.some.injEq, Prod.mk.injEq] at htg
      exact ⟨⟨t, ht⟩, htg.1.symm, htg.2.symm⟩
    · have e : F t = none := by
        simp only [F, ht, ↓reduceDIte]
      rw [e] at htg
      exact absurd htg (by simp)
  refine ⟨F, Set.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · -- a point outside `X` violates its own row
    by_contra hjX
    have hjX' : j ∉ X := hjX
    obtain ⟨Y, hY, hYτ, hrows⟩ := hj
    obtain ⟨ν, hν1, hν2⟩ := hν ⟨j, hjX'⟩
    have hval : ∀ c : Fin k, |rowEval (p j) Y (w (f c))| ≤ 2 * ε := fun c => by
      have hc : (c : ℕ) < D := lt_of_lt_of_le c.2 hkD
      have e : F ⟨c, hc⟩ = some ((f c : ι), fun k' l' => gridIdx m (A (f c) k' l')) := by
        simp only [F, c.2, ↓reduceDIte]
      have h3 := hrows ⟨c, hc⟩ _ _ e
      have h4 := hround (f c) Y hY hYτ
      rw [rowEval_apply]
      have h5 : b (f c) + a (f c) ⬝ᵥ p j - (A (f c) * Y).trace =
          (b (f c) + a (f c) ⬝ᵥ p j -
            (gridMatrix m (fun k' l' => gridIdx m (A (f c) k' l')) * Y).trace) -
          ((A (f c) * Y).trace -
            (gridMatrix m (fun k' l' => gridIdx m (A (f c) k' l')) * Y).trace) := by
        ring
      rw [h5]
      exact (abs_sub _ _).trans (by linarith)
    have hsum : rowEval (p j) Y (w ⟨j, hjX'⟩) = ∑ c, ν c * rowEval (p j) Y (w (f c)) := by
      rw [hν2, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]
    have hupper : |rowEval (p j) Y (w ⟨j, hjX'⟩)| ≤ (D : ℝ) * (2 * ε) := by
      rw [hsum]
      calc |∑ c, ν c * rowEval (p j) Y (w (f c))| ≤ ∑ c, |ν c * rowEval (p j) Y (w (f c))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin k, 2 * ε := Finset.sum_le_sum fun c _ => by
            rw [abs_mul]
            calc |ν c| * |rowEval (p j) Y (w (f c))| ≤ 1 * (2 * ε) :=
                  mul_le_mul (hν1 c) (hval c) (abs_nonneg _) zero_le_one
              _ = 2 * ε := one_mul _
        _ = (k : ℝ) * (2 * ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (2 * ε) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkD) (by positivity)
    have hlower : rowEval (p j) Y (w ⟨j, hjX'⟩) ≤ -1 := by
      rw [rowEval_apply]
      have h6 := hsep.1 j
      have h7 := trace_mul_nonneg _ _ (hf.1 ⟨j, hjX'⟩) hY
      linarith
    have h8 : (D : ℝ) * (2 * ε) = 1 / 2 := by
      rw [hε, hDcast]
      field_simp
      ring
    rw [h8] at hupper
    have h9 := (abs_le.mp hupper).1
    linarith
  · -- a point of `X` satisfies all rows with its right factor
    have hjX : j ∈ X := hj
    refine ⟨B ⟨j, hjX⟩, hf.2.1 _, hBτ _, fun t i g htg => ?_⟩
    obtain ⟨c, rfl, rfl⟩ := hF t i g htg
    rw [hS (f c) ⟨j, hjX⟩]
    exact hround (f c) _ (hf.2.1 _) (hBτ _)

/-- **The counting theorem.** Let the points `p i` be separated with values at most `Δ`, and let
`𝒳` be a family of sets of points whose convex hulls have semidefinite extension complexity less
than `r`. Then `𝒳` has at most `countingBound n N r Δ` members, where `N` is the number of
points. -/
theorem card_le_countingBound (p a : ι → Fin n → ℝ) (b : ι → ℝ) (Δ r : ℕ)
    (hsep : IsSeparated p a b Δ) (𝒳 : Finset (Finset ι))
    (h𝒳 : ∀ X ∈ 𝒳, xcPSD (convexHull ℝ (p '' (X : Set ι))) < r) :
    𝒳.card ≤ countingBound n (Fintype.card ι) r Δ := by
  classical
  have hex : ∀ X : 𝒳, ∃ F : Code ι (n + 1 + r ^ 2) r
      (2 * (4 * (n + 1 + r ^ 2) * r * Fintype.card ι * Δ + 1) + 1),
      decode p a b (4 * (n + 1 + r ^ 2) * r * Fintype.card ι * Δ + 1)
        ((Fintype.card ι : ℝ) * Δ) (1 / (4 * ((n : ℝ) + 1 + (r : ℝ) ^ 2))) F =
          ((X : Finset ι) : Set ι) :=
    fun X => exists_code p a b Δ r hsep X.1 (h𝒳 X.1 X.2)
  choose F hF using hex
  have hinj : Function.Injective F := fun X X' e => by
    have h1 := hF X
    rw [e, hF X'] at h1
    exact Subtype.ext (Finset.coe_injective h1.symm)
  have hcard := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_coe] at hcard
  refine hcard.trans (le_of_eq ?_)
  simp only [Fintype.card_pi, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  unfold countingBound
  rw [← pow_mul, ← sq]
  congr 3
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **Convex position.** A point of a separated family is not in the convex hull of other points
of the family. -/
theorem notMem_convexHull_of_isSeparated {p a : ι → Fin n → ℝ} {b : ι → ℝ} {Δ : ℝ}
    (hsep : IsSeparated p a b Δ) (i : ι) (X : Set ι) (hi : i ∉ X) :
    p i ∉ convexHull ℝ (p '' X) := by
  intro hmem
  have hconv : Convex ℝ {x | 0 ≤ affFn (a i) (b i) x} :=
    (convex_Ici 0).affine_preimage (affFn (a i) (b i))
  have h1 : (0 : ℝ) ≤ affFn (a i) (b i) (p i) := by
    refine convexHull_min ?_ hconv hmem
    rintro _ ⟨j, hj, rfl⟩
    exact hsep.2.1 i j fun e => hi (e ▸ hj)
  have h2 := hsep.1 i
  rw [affFn_apply] at h1
  linarith

end Lemmata.ZeroOnePSD

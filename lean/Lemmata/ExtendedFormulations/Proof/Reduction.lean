module

public import Lemmata.ExtendedFormulations.Proof.RankAlgebra
public import Lemmata.ExtendedFormulations.Proof.PSDAlgebra

@[expose] public section

/-!
# Reductions, for matrices

A reduction between optimization problems is a relation between their slack matrices. In an
affine reduction the rows of the first matrix are nonnegative combinations of rows of the second
plus a shift, and its columns are convex combinations of columns; for finite matrices this reads
`M₁ = R * M₂ * C + t 𝟙ᵀ`. In a reduction with distortion the first matrix is the entrywise
product of a submatrix of the second matrix with a matrix `N₁`, plus a matrix `N₂`. Both bound
the LP rank and the SDP rank of the first matrix by those of the second.
-/

namespace Lemmata.ExtendedFormulations

open Matrix

variable {I J I₁ J₁ I₂ J₂ κ : Type*} [Fintype κ]
variable {M : Matrix I J ℝ}

/-- Adding a nonnegative shift to the rows of an LP factorization. -/
theorem IsLPFactorization.shift {T : Matrix I κ ℝ} {U : Matrix κ J ℝ} {μ : I → ℝ}
    (h : IsLPFactorization M T U μ) {t : I → ℝ} (ht : ∀ i, 0 ≤ t i) :
    IsLPFactorization (fun i j => M i j + t i) T U (fun i => μ i + t i) :=
  ⟨h.1, h.2.1, fun i => add_nonneg (h.2.2.1 i) (ht i), fun i j => by
    change M i j + t i = _
    rw [h.2.2.2 i j]
    ring⟩

/-- Scaling the rows of an LP factorization by nonnegative numbers. -/
theorem IsLPFactorization.scaleRows {T : Matrix I κ ℝ} {U : Matrix κ J ℝ} {μ : I → ℝ}
    (h : IsLPFactorization M T U μ) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsLPFactorization (fun i j => d i * M i j) (fun i k => d i * T i k) U
      (fun i => d i * μ i) :=
  ⟨fun i k => mul_nonneg (hd i) (h.1 i k), h.2.1, fun i => mul_nonneg (hd i) (h.2.2.1 i),
    fun i j => by
      change d i * M i j = ∑ k, d i * T i k * U k j + d i * μ i
      rw [h.2.2.2 i j, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring⟩

/-- Adding a nonnegative shift to the rows of an SDP factorization. -/
theorem IsSDPFactorization.shift {A : I → Matrix κ κ ℝ} {B : J → Matrix κ κ ℝ} {μ : I → ℝ}
    (h : IsSDPFactorization M A B μ) {t : I → ℝ} (ht : ∀ i, 0 ≤ t i) :
    IsSDPFactorization (fun i j => M i j + t i) A B (fun i => μ i + t i) :=
  ⟨h.1, h.2.1, fun i => add_nonneg (h.2.2.1 i) (ht i), fun i j => by
    change M i j + t i = _
    rw [h.2.2.2 i j]
    ring⟩

/-- Scaling the rows of an SDP factorization by nonnegative numbers. -/
theorem IsSDPFactorization.scaleRows {A : I → Matrix κ κ ℝ} {B : J → Matrix κ κ ℝ} {μ : I → ℝ}
    (h : IsSDPFactorization M A B μ) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsSDPFactorization (fun i j => d i * M i j) (fun i => d i • A i) B (fun i => d i * μ i) :=
  ⟨fun i => (h.1 i).smul (hd i), h.2.1, fun i => mul_nonneg (hd i) (h.2.2.1 i), fun i j => by
    change d i * M i j = _
    rw [h.2.2.2 i j, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring⟩

/-- An LP factorization under nonnegative combinations of finitely many rows, convex
combinations of finitely many columns and a nonnegative shift. -/
theorem IsLPFactorization.affineCombination {M₂ : Matrix I₂ J₂ ℝ} {T : Matrix I₂ κ ℝ}
    {U : Matrix κ J₂ ℝ} {μ : I₂ → ℝ} (h : IsLPFactorization M₂ T U μ) (A : I₁ → Finset I₂)
    (B : J₁ → Finset J₂) (R : Matrix I₁ I₂ ℝ) (C : Matrix J₂ J₁ ℝ) (t : I₁ → ℝ)
    (hR : ∀ i, ∀ l ∈ A i, 0 ≤ R i l) (hC : ∀ j, ∀ m ∈ B j, 0 ≤ C m j)
    (hsum : ∀ j, ∑ m ∈ B j, C m j = 1) (ht : ∀ i, 0 ≤ t i) :
    IsLPFactorization (fun i j => ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i)
      (fun i k => ∑ l ∈ A i, R i l * T l k) (fun k j => ∑ m ∈ B j, U k m * C m j)
      (fun i => ∑ l ∈ A i, R i l * μ l + t i) := by
  refine ⟨fun i k => Finset.sum_nonneg fun l hl => mul_nonneg (hR i l hl) (h.1 l k),
    fun k j => Finset.sum_nonneg fun m hm => mul_nonneg (h.2.1 k m) (hC j m hm),
    fun i => add_nonneg (Finset.sum_nonneg fun l hl => mul_nonneg (hR i l hl) (h.2.2.1 l))
      (ht i), fun i j => ?_⟩
  change ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i =
    ∑ k, (∑ l ∈ A i, R i l * T l k) * (∑ m ∈ B j, U k m * C m j) +
      (∑ l ∈ A i, R i l * μ l + t i)
  have h1 : ∀ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j =
      ∑ k, R i l * T l k * (∑ m ∈ B j, U k m * C m j) + R i l * μ l := by
    intro l _
    have h2 : ∀ m ∈ B j, R i l * M₂ l m * C m j =
        ∑ k, R i l * T l k * (U k m * C m j) + R i l * μ l * C m j := by
      intro m _
      rw [h.2.2.2 l m, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum,
      hsum j, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm, add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]

/-- An SDP factorization under nonnegative combinations of finitely many rows, convex
combinations of finitely many columns and a nonnegative shift. -/
theorem IsSDPFactorization.affineCombination {M₂ : Matrix I₂ J₂ ℝ} {P : I₂ → Matrix κ κ ℝ}
    {Q : J₂ → Matrix κ κ ℝ} {μ : I₂ → ℝ} (h : IsSDPFactorization M₂ P Q μ)
    (A : I₁ → Finset I₂) (B : J₁ → Finset J₂) (R : Matrix I₁ I₂ ℝ) (C : Matrix J₂ J₁ ℝ)
    (t : I₁ → ℝ) (hR : ∀ i, ∀ l ∈ A i, 0 ≤ R i l) (hC : ∀ j, ∀ m ∈ B j, 0 ≤ C m j)
    (hsum : ∀ j, ∑ m ∈ B j, C m j = 1) (ht : ∀ i, 0 ≤ t i) :
    IsSDPFactorization (fun i j => ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i)
      (fun i => ∑ l ∈ A i, R i l • P l) (fun j => ∑ m ∈ B j, C m j • Q m)
      (fun i => ∑ l ∈ A i, R i l * μ l + t i) := by
  refine ⟨fun i => Matrix.posSemidef_sum _ fun l hl => (h.1 l).smul (hR i l hl),
    fun j => Matrix.posSemidef_sum _ fun m hm => (h.2.1 m).smul (hC j m hm),
    fun i => add_nonneg (Finset.sum_nonneg fun l hl => mul_nonneg (hR i l hl) (h.2.2.1 l))
      (ht i), fun i j => ?_⟩
  change ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i =
    ((∑ l ∈ A i, R i l • P l) * (∑ m ∈ B j, C m j • Q m)).trace +
      (∑ l ∈ A i, R i l * μ l + t i)
  rw [Matrix.sum_mul, Matrix.trace_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have h2 : ∀ m ∈ B j, R i l * M₂ l m * C m j =
      (R i l • P l * C m j • Q m).trace + R i l * μ l * C m j := by
    intro m _
    rw [h.2.2.2 l m, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, hsum j, mul_one]

/-- The LP rank through the nonnegative rank: an LP factorization of size `r` is a shift and a
nonnegative factorization of size `r` of the shifted matrix. -/
theorem lpRank_le_iff_shift {r : ℕ} : lpRank M ≤ r ↔
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ nonnegRank (fun i j => M i j - a i : Matrix I J ℝ) ≤ r := by
  constructor
  · intro h
    obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp h
    exact ⟨μ, hf.2.2.1, nonnegRank_le_iff.mpr ⟨T, U, hf.1, hf.2.1, fun i j => by
      change M i j - μ i = _
      rw [hf.2.2.2 i j]
      ring⟩⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp h
    exact lpRank_le_iff.mpr ⟨T, U, a, hf.1, hf.2.1, ha, fun i j => by
      have := hf.2.2 i j
      change M i j - a i = _ at this
      linarith⟩

/-- The SDP rank through the PSD rank. -/
theorem sdpRank_le_iff_shift {r : ℕ} : sdpRank M ≤ r ↔
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ psdRank (fun i j => M i j - a i : Matrix I J ℝ) ≤ r := by
  constructor
  · intro h
    obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp h
    exact ⟨μ, hf.2.2.1, psdRank_le_iff.mpr ⟨A, B, hf.1, hf.2.1, fun i j => by
      change M i j - μ i = _
      rw [hf.2.2.2 i j]
      ring⟩⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp h
    exact sdpRank_le_iff.mpr ⟨A, B, a, hf.1, hf.2.1, ha, fun i j => by
      have := hf.2.2 i j
      change M i j - a i = _ at this
      linarith⟩

namespace Proof

/-- **Shifts.** Adding a nonnegative number to every entry of each row does not increase the LP
rank. -/
theorem lpRank_shift_le (M : Matrix I J ℝ) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    lpRank (fun i j => M i j + t i : Matrix I J ℝ) ≤ lpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨_, _, _, hf.shift ht⟩

/-- **Shifts.** Adding a nonnegative number to every entry of each row does not increase the SDP
rank. -/
theorem sdpRank_shift_le (M : Matrix I J ℝ) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    sdpRank (fun i j => M i j + t i : Matrix I J ℝ) ≤ sdpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨_, _, _, hf.shift ht⟩

/-- **Row scaling.** Multiplying the rows by nonnegative numbers does not increase the LP rank. -/
theorem lpRank_scaleRows_le (M : Matrix I J ℝ) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    lpRank (fun i j => d i * M i j : Matrix I J ℝ) ≤ lpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨_, _, _, hf.scaleRows hd⟩

/-- **Row scaling.** Multiplying the rows by nonnegative numbers does not increase the SDP
rank. -/
theorem sdpRank_scaleRows_le (M : Matrix I J ℝ) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    sdpRank (fun i j => d i * M i j : Matrix I J ℝ) ≤ sdpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨_, _, _, hf.scaleRows hd⟩

/-- **Affine reductions, LP rank.** Let every row of `M₁` be a nonnegative combination of
finitely many rows of `M₂` plus a nonnegative shift, and every column a convex combination of
finitely many columns:
`M₁ i j = ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i`. Then the LP rank of `M₁` is at
most that of `M₂`. -/
theorem lpRank_affine_combination (M₁ : Matrix I₁ J₁ ℝ) (M₂ : Matrix I₂ J₂ ℝ)
    (A : I₁ → Finset I₂) (B : J₁ → Finset J₂) (R : Matrix I₁ I₂ ℝ) (C : Matrix J₂ J₁ ℝ)
    (t : I₁ → ℝ) (hR : ∀ i, ∀ l ∈ A i, 0 ≤ R i l) (hC : ∀ j, ∀ m ∈ B j, 0 ≤ C m j)
    (hsum : ∀ j, ∑ m ∈ B j, C m j = 1) (ht : ∀ i, 0 ≤ t i)
    (h : ∀ i j, M₁ i j = ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i) :
    lpRank M₁ ≤ lpRank M₂ := by
  have e : M₁ = fun i j => ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i := by
    ext i j
    exact h i j
  rw [e]
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨_, _, _, hf.affineCombination A B R C t hR hC hsum ht⟩

/-- **Affine reductions, SDP rank.** Under the same hypothesis the SDP rank of `M₁` is at most
that of `M₂`. -/
theorem sdpRank_affine_combination (M₁ : Matrix I₁ J₁ ℝ) (M₂ : Matrix I₂ J₂ ℝ)
    (A : I₁ → Finset I₂) (B : J₁ → Finset J₂) (R : Matrix I₁ I₂ ℝ) (C : Matrix J₂ J₁ ℝ)
    (t : I₁ → ℝ) (hR : ∀ i, ∀ l ∈ A i, 0 ≤ R i l) (hC : ∀ j, ∀ m ∈ B j, 0 ≤ C m j)
    (hsum : ∀ j, ∑ m ∈ B j, C m j = 1) (ht : ∀ i, 0 ≤ t i)
    (h : ∀ i j, M₁ i j = ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i) :
    sdpRank M₁ ≤ sdpRank M₂ := by
  have e : M₁ = fun i j => ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i := by
    ext i j
    exact h i j
  rw [e]
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨P, Q, μ, hf⟩ := sdpRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨_, _, _, hf.affineCombination A B R C t hR hC hsum ht⟩

/-- **Affine reductions for finite matrices, LP rank.** If `M₁ = R M₂ C + t 𝟙ᵀ` with entrywise
nonnegative `R`, `C` and `t` and unit column sums of `C`, then the LP rank of `M₁` is at most
that of `M₂`. -/
theorem lpRank_affine_reduction [Fintype I₂] [Fintype J₂] (M₁ : Matrix I₁ J₁ ℝ)
    (M₂ : Matrix I₂ J₂ ℝ) (R : Matrix I₁ I₂ ℝ) (C : Matrix J₂ J₁ ℝ) (t : I₁ → ℝ)
    (hR : ∀ i l, 0 ≤ R i l) (hC : ∀ l j, 0 ≤ C l j) (hsum : ∀ j, ∑ l, C l j = 1)
    (ht : ∀ i, 0 ≤ t i) (h : ∀ i j, M₁ i j = (R * M₂ * C) i j + t i) :
    lpRank M₁ ≤ lpRank M₂ := by
  have e : M₁ = (fun i j => (R * M₂ * C) i j + t i : Matrix I₁ J₁ ℝ) := by
    ext i j
    exact h i j
  rw [e]
  exact (lpRank_shift_le _ t ht).trans
    ((lpRank_mul_right_le _ C hC hsum).trans (lpRank_mul_left_le R hR M₂))

/-- **Affine reductions for finite matrices, SDP rank.** If `M₁ = R M₂ C + t 𝟙ᵀ` with entrywise
nonnegative `R`, `C` and `t` and unit column sums of `C`, then the SDP rank of `M₁` is at most
that of `M₂`. -/
theorem sdpRank_affine_reduction [Fintype I₂] [Fintype J₂] (M₁ : Matrix I₁ J₁ ℝ)
    (M₂ : Matrix I₂ J₂ ℝ) (R : Matrix I₁ I₂ ℝ) (C : Matrix J₂ J₁ ℝ) (t : I₁ → ℝ)
    (hR : ∀ i l, 0 ≤ R i l) (hC : ∀ l j, 0 ≤ C l j) (hsum : ∀ j, ∑ l, C l j = 1)
    (ht : ∀ i, 0 ≤ t i) (h : ∀ i j, M₁ i j = (R * M₂ * C) i j + t i) :
    sdpRank M₁ ≤ sdpRank M₂ := by
  have e : M₁ = (fun i j => (R * M₂ * C) i j + t i : Matrix I₁ J₁ ℝ) := by
    ext i j
    exact h i j
  rw [e]
  exact (sdpRank_shift_le _ t ht).trans
    ((sdpRank_mul_right_le _ C hC hsum).trans (sdpRank_mul_left_le R hR M₂))

/-- **Reductions with distortion, LP rank.** Let `M₁` be the entrywise product of the submatrix
of `M₂` along maps `f` and `g` with `N₁`, plus `N₂`. Then
`rank_LP M₁ ≤ rank_LP N₂ + rank_LP N₁ + rank₊ N₁ * rank_LP M₂`. -/
theorem lpRank_reduction (M₂ : Matrix I₂ J₂ ℝ) (f : I₁ → I₂) (g : J₁ → J₂)
    (N₁ N₂ : Matrix I₁ J₁ ℝ) :
    lpRank ((M₂.submatrix f g) ⊙ N₁ + N₂) ≤
      lpRank N₂ + lpRank N₁ + nonnegRank N₁ * lpRank M₂ := by
  induction hM : lpRank M₂ using ENat.recTopCoe with
  | top =>
    by_cases hN : N₁ = 0
    · have e : (M₂.submatrix f g) ⊙ N₁ + N₂ = N₂ := by
        ext i j
        simp [hN]
      rw [e]
      exact le_add_right (le_add_right le_rfl)
    · rw [ENat.mul_top (fun h => hN (nonnegRank_eq_zero_iff.mp h)), add_top]
      exact le_top
  | coe r =>
    obtain ⟨a, ha, hr⟩ := lpRank_le_iff_shift.mp hM.le
    set M₂' : Matrix I₂ J₂ ℝ := fun i j => M₂ i j - a i with hM₂'
    set B : Matrix I₁ J₁ ℝ := fun i j => a (f i) * N₁ i j with hB
    have e : (M₂.submatrix f g) ⊙ N₁ + N₂ = (M₂'.submatrix f g) ⊙ N₁ + B + N₂ := by
      ext i j
      change M₂ (f i) (g j) * N₁ i j + N₂ i j =
        (M₂ (f i) (g j) - a (f i)) * N₁ i j + a (f i) * N₁ i j + N₂ i j
      ring
    have h1 : lpRank ((M₂'.submatrix f g) ⊙ N₁) ≤ nonnegRank N₁ * r :=
      calc lpRank ((M₂'.submatrix f g) ⊙ N₁)
          ≤ nonnegRank ((M₂'.submatrix f g) ⊙ N₁) := lpRank_le_nonnegRank _
        _ ≤ nonnegRank (M₂'.submatrix f g) * nonnegRank N₁ := nonnegRank_hadamard_le _ _
        _ ≤ r * nonnegRank N₁ := mul_le_mul' ((nonnegRank_submatrix_le M₂' f g).trans hr) le_rfl
        _ = nonnegRank N₁ * r := mul_comm _ _
    have h2 : lpRank B ≤ lpRank N₁ := lpRank_scaleRows_le N₁ (fun i => a (f i)) (fun i => ha (f i))
    rw [e]
    calc lpRank ((M₂'.submatrix f g) ⊙ N₁ + B + N₂)
        ≤ lpRank ((M₂'.submatrix f g) ⊙ N₁ + B) + lpRank N₂ := lpRank_add_le _ _
      _ ≤ lpRank ((M₂'.submatrix f g) ⊙ N₁) + lpRank B + lpRank N₂ :=
        add_le_add (lpRank_add_le _ _) le_rfl
      _ ≤ nonnegRank N₁ * r + lpRank N₁ + lpRank N₂ := add_le_add (add_le_add h1 h2) le_rfl
      _ = lpRank N₂ + lpRank N₁ + nonnegRank N₁ * r := by
        rw [add_comm (nonnegRank N₁ * r) (lpRank N₁), add_comm _ (lpRank N₂), add_assoc]

/-- **Reductions with distortion, SDP rank.** Let `M₁` be the entrywise product of the submatrix
of `M₂` along maps `f` and `g` with `N₁`, plus `N₂`. Then
`rank_SDP M₁ ≤ rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁ * rank_SDP M₂`. -/
theorem sdpRank_reduction (M₂ : Matrix I₂ J₂ ℝ) (f : I₁ → I₂) (g : J₁ → J₂)
    (N₁ N₂ : Matrix I₁ J₁ ℝ) :
    sdpRank ((M₂.submatrix f g) ⊙ N₁ + N₂) ≤
      sdpRank N₂ + sdpRank N₁ + psdRank N₁ * sdpRank M₂ := by
  induction hM : sdpRank M₂ using ENat.recTopCoe with
  | top =>
    by_cases hN : N₁ = 0
    · have e : (M₂.submatrix f g) ⊙ N₁ + N₂ = N₂ := by
        ext i j
        simp [hN]
      rw [e]
      exact le_add_right (le_add_right le_rfl)
    · rw [ENat.mul_top (fun h => hN (psdRank_eq_zero_iff.mp h)), add_top]
      exact le_top
  | coe r =>
    obtain ⟨a, ha, hr⟩ := sdpRank_le_iff_shift.mp hM.le
    set M₂' : Matrix I₂ J₂ ℝ := fun i j => M₂ i j - a i with hM₂'
    set B : Matrix I₁ J₁ ℝ := fun i j => a (f i) * N₁ i j with hB
    have e : (M₂.submatrix f g) ⊙ N₁ + N₂ = (M₂'.submatrix f g) ⊙ N₁ + B + N₂ := by
      ext i j
      change M₂ (f i) (g j) * N₁ i j + N₂ i j =
        (M₂ (f i) (g j) - a (f i)) * N₁ i j + a (f i) * N₁ i j + N₂ i j
      ring
    have h1 : sdpRank ((M₂'.submatrix f g) ⊙ N₁) ≤ psdRank N₁ * r :=
      calc sdpRank ((M₂'.submatrix f g) ⊙ N₁)
          ≤ psdRank ((M₂'.submatrix f g) ⊙ N₁) := sdpRank_le_psdRank _
        _ ≤ psdRank (M₂'.submatrix f g) * psdRank N₁ := psdRank_hadamard_le _ _
        _ ≤ r * psdRank N₁ :=
          mul_le_mul' ((psdRank_submatrix_le M₂' f g).trans hr) le_rfl
        _ = psdRank N₁ * r := mul_comm _ _
    have h2 : sdpRank B ≤ sdpRank N₁ :=
      sdpRank_scaleRows_le N₁ (fun i => a (f i)) (fun i => ha (f i))
    rw [e]
    calc sdpRank ((M₂'.submatrix f g) ⊙ N₁ + B + N₂)
        ≤ sdpRank ((M₂'.submatrix f g) ⊙ N₁ + B) + sdpRank N₂ := sdpRank_add_le _ _
      _ ≤ sdpRank ((M₂'.submatrix f g) ⊙ N₁) + sdpRank B + sdpRank N₂ :=
        add_le_add (sdpRank_add_le _ _) le_rfl
      _ ≤ psdRank N₁ * r + sdpRank N₁ + sdpRank N₂ := add_le_add (add_le_add h1 h2) le_rfl
      _ = sdpRank N₂ + sdpRank N₁ + psdRank N₁ * r := by
        rw [add_comm (psdRank N₁ * r) (sdpRank N₁), add_comm _ (sdpRank N₂), add_assoc]

end Proof

end Lemmata.ExtendedFormulations

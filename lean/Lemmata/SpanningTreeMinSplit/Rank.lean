module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Lattice

@[expose] public section

namespace Lemmata.SpanningTreeMinSplit

open scoped BigOperators

/-- A nonnegative factorization with `k` rank-one summands. -/
structure NonnegativeFactorization {I J : Type*} (M : I → J → ℝ) (k : ℕ) where
  left : Fin k → I → ℝ
  right : Fin k → J → ℝ
  left_nonneg : ∀ l i, 0 ≤ left l i
  right_nonneg : ∀ l j, 0 ≤ right l j
  reconstruct : ∀ i j, M i j = ∑ l, left l i * right l j

/-- Minimum nonnegative factorization size, with value infinity if there is no
factorization. For the matrix in this entry a finite factorization is constructed. -/
noncomputable def nonnegativeRank {I J : Type*} (M : I → J → ℝ) : ℕ∞ :=
  sInf {r | ∃ k : ℕ, r = k ∧ Nonempty (NonnegativeFactorization M k)}

/-- An actual factorization bounds nonnegative rank. -/
theorem nonnegativeRank_le {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) : nonnegativeRank M ≤ (k : ℕ∞) :=
  sInf_le ⟨k, rfl, ⟨F⟩⟩

/-- Every matrix admitting a nonnegative factorization is entrywise nonnegative. -/
theorem NonnegativeFactorization.nonneg {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) (i : I) (j : J) : 0 ≤ M i j := by
  rw [F.reconstruct]
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (F.left_nonneg l i) (F.right_nonneg l j))

/-! ### Agreement with the core

The factorizations and the nonnegative rank of this entry are those of the entry
`extended-formulations-core`, with the two factors written as families of rows and columns. -/

open Lemmata.ExtendedFormulations

/-- A factorization in the sense of this entry is a nonnegative factorization in the sense of
the core. -/
theorem NonnegativeFactorization.isNonnegFactorization {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) :
    IsNonnegFactorization (M : Matrix I J ℝ) (fun i l => F.left l i) fun l j => F.right l j :=
  ⟨fun i l => F.left_nonneg l i, fun l j => F.right_nonneg l j, F.reconstruct⟩

/-- A nonnegative factorization in the sense of the core, with factors indexed by `Fin k`, is a
factorization in the sense of this entry. -/
def NonnegativeFactorization.ofCore {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    {T : Matrix I (Fin k) ℝ} {U : Matrix (Fin k) J ℝ}
    (h : IsNonnegFactorization (M : Matrix I J ℝ) T U) : NonnegativeFactorization M k where
  left := fun l i => T i l
  right := fun l j => U l j
  left_nonneg := fun l i => h.1 i l
  right_nonneg := fun l j => h.2.1 l j
  reconstruct := h.2.2

/-- **Agreement with the core.** The nonnegative rank of this entry is the nonnegative rank of
the core. -/
theorem nonnegativeRank_eq_nonnegRank {I J : Type*} (M : I → J → ℝ) :
    nonnegativeRank M = nonnegRank (M : Matrix I J ℝ) := by
  refine le_antisymm ?_ ?_
  · refine enat_le_of_forall_nat fun r hr => ?_
    obtain ⟨T, U, h⟩ := nonnegRank_le_iff.mp hr
    exact nonnegativeRank_le (NonnegativeFactorization.ofCore h)
  · refine le_sInf ?_
    rintro _ ⟨k, rfl, ⟨F⟩⟩
    simpa using F.isNonnegFactorization.nonnegRank_le

end Lemmata.SpanningTreeMinSplit

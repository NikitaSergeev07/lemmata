module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Lattice

@[expose] public section

namespace Lemmata.SpanningTreeMinSplit

open scoped BigOperators
open Lemmata.ExtendedFormulations

/-- A nonnegative factorization with `k` rank-one summands, in bundled form: the two factors of a
nonnegative factorization in the sense of the entry `extended-formulations-core`, given as a
family of `k` nonnegative functions on the rows and a family of `k` nonnegative functions on the
columns. -/
structure NonnegativeFactorization {I J : Type*} (M : I → J → ℝ) (k : ℕ) where
  left : Fin k → I → ℝ
  right : Fin k → J → ℝ
  left_nonneg : ∀ l i, 0 ≤ left l i
  right_nonneg : ∀ l j, 0 ≤ right l j
  reconstruct : ∀ i j, M i j = ∑ l, left l i * right l j

/-- The nonnegative rank of a real matrix: the nonnegative rank of the entry
`extended-formulations-core`, the least number of summands of a nonnegative factorization, with
value infinity if there is no factorization. -/
noncomputable abbrev nonnegativeRank {I J : Type*} (M : I → J → ℝ) : ℕ∞ :=
  nonnegRank (M : Matrix I J ℝ)

/-- A bundled factorization is a nonnegative factorization in the sense of the core. -/
theorem NonnegativeFactorization.isNonnegFactorization {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) :
    IsNonnegFactorization (M : Matrix I J ℝ) (fun i l => F.left l i) fun l j => F.right l j :=
  ⟨fun i l => F.left_nonneg l i, fun l j => F.right_nonneg l j, F.reconstruct⟩

/-- A nonnegative factorization in the sense of the core, with factors indexed by `Fin k`, in
bundled form. -/
def NonnegativeFactorization.ofCore {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    {T : Matrix I (Fin k) ℝ} {U : Matrix (Fin k) J ℝ}
    (h : IsNonnegFactorization (M : Matrix I J ℝ) T U) : NonnegativeFactorization M k where
  left := fun l i => T i l
  right := fun l j => U l j
  left_nonneg := fun l i => h.1 i l
  right_nonneg := fun l j => h.2.1 l j
  reconstruct := h.2.2

/-- An actual factorization bounds nonnegative rank. -/
theorem nonnegativeRank_le {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) : nonnegativeRank M ≤ (k : ℕ∞) := by
  simpa using F.isNonnegFactorization.nonnegRank_le

/-- **The rank through bundled factorizations.** The nonnegative rank is at most `k` exactly when
there is a factorization with `k` summands. -/
theorem nonnegativeRank_le_iff {I J : Type*} {M : I → J → ℝ} {k : ℕ} :
    nonnegativeRank M ≤ (k : ℕ∞) ↔ Nonempty (NonnegativeFactorization M k) := by
  constructor
  · intro h
    obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp h
    exact ⟨NonnegativeFactorization.ofCore hf⟩
  · rintro ⟨F⟩
    exact nonnegativeRank_le F

/-- A bound that holds for every factorization is a lower bound on the nonnegative rank. -/
theorem le_nonnegativeRank {I J : Type*} {M : I → J → ℝ} {x : ℕ∞}
    (h : ∀ k : ℕ, NonnegativeFactorization M k → x ≤ k) : x ≤ nonnegativeRank M :=
  le_iInf₂ fun k hk => by
    obtain ⟨T, U, hf⟩ := hk
    exact h k (NonnegativeFactorization.ofCore hf)

/-- Whenever a factorization exists, the nonnegative rank is finite and attained. -/
theorem exists_minimal_factorization {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) :
    ∃ r : ℕ, nonnegativeRank M = r ∧ Nonempty (NonnegativeFactorization M r) := by
  have hne : nonnegativeRank M ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top k) (nonnegativeRank_le F)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
  exact ⟨r, hr.symm, nonnegativeRank_le_iff.mp (le_of_eq hr.symm)⟩

/-- Every matrix admitting a nonnegative factorization is entrywise nonnegative. -/
theorem NonnegativeFactorization.nonneg {I J : Type*} {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) (i : I) (j : J) : 0 ≤ M i j := by
  rw [F.reconstruct]
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (F.left_nonneg l i) (F.right_nonneg l j))

end Lemmata.SpanningTreeMinSplit

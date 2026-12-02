module

public import Lemmata.AffineReductions.Defs

@[expose] public section

/-!
# Rows with zeros and shifted rows

If every row of a matrix has a zero entry, an LP factorization has no shift and is a nonnegative
factorization, so the LP rank is the nonnegative rank; in the same way for the SDP rank and the
PSD rank. Adding a nonnegative constant to each row does not increase the LP rank.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

namespace Proof

variable {I J : Type*}

/-- If every row of `M` has a zero entry, the LP rank of `M` is its nonnegative rank. -/
theorem lpRank_eq_nonnegRank_of_zeros (M : Matrix I J ℝ) (h : ∀ i, ∃ j, M i j = 0) :
    lpRank M = nonnegRank M := by
  refine le_antisymm (lpRank_bounds M).1 (enat_le_of_forall_nat fun r hr => ?_)
  obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
  have hμ : ∀ i, μ i = 0 := fun i => hf.shift_eq_zero (h i)
  have hn : IsNonnegFactorization M T U :=
    ⟨hf.1, hf.2.1, fun i j => by rw [hf.2.2.2 i j, hμ i, add_zero]⟩
  simpa using hn.nonnegRank_le

/-- If every row of `M` has a zero entry, the SDP rank of `M` is its PSD rank. -/
theorem sdpRank_eq_psdRank_of_zeros (M : Matrix I J ℝ) (h : ∀ i, ∃ j, M i j = 0) :
    sdpRank M = psdRank M := by
  refine le_antisymm (sdpRank_bounds M).1 (enat_le_of_forall_nat fun r hr => ?_)
  obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hr
  have hμ : ∀ i, μ i = 0 := fun i => hf.shift_eq_zero (h i)
  have hn : IsPSDFactorization M A B :=
    ⟨hf.1, hf.2.1, fun i j => by rw [hf.2.2.2 i j, hμ i, add_zero]⟩
  simpa using hn.psdRank_le

/-- Adding a nonnegative constant to every row does not increase the LP rank. -/
theorem lpRank_add_rowConst_le (M : Matrix I J ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    lpRank (fun i j => M i j + c i : Matrix I J ℝ) ≤ lpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
  refine lpRank_le_iff.mpr ⟨T, U, fun i => μ i + c i, hf.1, hf.2.1,
    fun i => add_nonneg (hf.2.2.1 i) (hc i), fun i j => ?_⟩
  change M i j + c i = ∑ k, T i k * U k j + (μ i + c i)
  rw [hf.2.2.2 i j]
  ring

end Proof

end Lemmata.AffineReductions

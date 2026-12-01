module

public import Lemmata.ExtendedFormulations.Proof.PSDRank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Sym.Card

@[expose] public section

/-!
# The rank and the PSD rank

A PSD factorization of size `r` writes the entries of a matrix as inner products of symmetric
matrices of size `r`. These form a space of dimension `r (r + 1) / 2`, which bounds the rank.
-/

namespace Lemmata.ExtendedFormulations

open Matrix

variable {I J κ : Type*} [Fintype κ]

namespace Proof

/-- **Rank and PSD rank.** A matrix with a PSD factorization of size `r` has rank at most
`r (r + 1) / 2`. -/
theorem rank_le_of_psdFactorization [Fintype J] [DecidableEq κ] {M : Matrix I J ℝ}
    {A : I → Matrix κ κ ℝ} {B : J → Matrix κ κ ℝ} (h : IsPSDFactorization M A B) :
    M.rank ≤ (Fintype.card κ + 1).choose 2 := by
  have hA : ∀ i k l, A i k l = A i l k := fun i k l => by
    have := (h.1 i).isHermitian.apply k l
    simpa using this.symm
  have hB : ∀ j k l, B j k l = B j l k := fun j k l => by
    have := (h.2.1 j).isHermitian.apply k l
    simpa using this.symm
  let a : I → Sym2 κ → ℝ := fun i => Sym2.lift ⟨fun k l => A i k l, hA i⟩
  let b : J → Sym2 κ → ℝ := fun j => Sym2.lift ⟨fun k l => B j k l, hB j⟩
  let m : Sym2 κ → ℝ := fun z =>
    ((Finset.univ.filter fun p : κ × κ => s(p.1, p.2) = z).card : ℝ)
  let X : Matrix I (Sym2 κ) ℝ := fun i z => m z * a i z
  let Y : Matrix (Sym2 κ) J ℝ := fun z j => b j z
  have hM : M = X * Y := by
    ext i j
    rw [h.2.2 i j, Matrix.trace, Matrix.mul_apply]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    have e1 : ∑ k, ∑ l, A i k l * B j l k = ∑ p : κ × κ, a i (s(p.1, p.2)) * b j (s(p.1, p.2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hB j l k]
      rfl
    rw [e1, ← Finset.sum_fiberwise (s := Finset.univ) (g := fun p : κ × κ => s(p.1, p.2))]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e2 : ∀ p ∈ Finset.univ.filter (fun p : κ × κ => s(p.1, p.2) = z),
        a i (s(p.1, p.2)) * b j (s(p.1, p.2)) = a i z * b j z := fun p hp => by
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul]
    change _ = m z * a i z * b j z
    ring
  rw [hM]
  calc (X * Y).rank ≤ X.rank := Matrix.rank_mul_le_left X Y
    _ ≤ Fintype.card (Sym2 κ) := Matrix.rank_le_card_width X
    _ = (Fintype.card κ + 1).choose 2 := Sym2.card

/-- **Rank and PSD rank.** A matrix of PSD rank at most `r` has rank at most `r (r + 1) / 2`. -/
theorem rank_le_choose_of_psdRank_le [Fintype J] (M : Matrix I J ℝ) (r : ℕ)
    (h : psdRank M ≤ r) : M.rank ≤ (r + 1).choose 2 := by
  obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp h
  simpa using rank_le_of_psdFactorization hf

end Proof

end Lemmata.ExtendedFormulations

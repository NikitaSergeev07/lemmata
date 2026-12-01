module

public import Lemmata.InfoNonnegRank.Proof.Formula

@[expose] public section

/-!
# The dual bound on common information

If a matrix `L` and a number `β` satisfy `H[p] + H[q] - ⟨L, p qᵀ⟩ ≤ β` for all distributions `p`
on the rows and `q` on the columns, then every nonnegative factorization of a nonzero matrix `M`
has information at least `H[M] - β - ⟨L, M⟩ / ∑ M`. This is the lower bound in the dual
characterization of common information of Witsenhausen.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations

section Mass

variable {ι : Type*} [Fintype ι]

theorem entropyMass_zero : entropyMass (fun _ : ι => (0 : ℝ)) = 0 := by
  simp [entropyMass]

/-- The entropy mass of a nonnegative vector with positive sum is the sum times the entropy of
the normalized vector. -/
theorem entropyMass_eq (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : 0 < ∑ i, x i) :
    entropyMass x = (∑ i, x i) * entropy fun i => x i / ∑ j, x j := by
  rw [entropy_div x hx hs rfl, entropyMass, negMulLog]
  field_simp
  ring

/-- A nonnegative vector with sum zero is zero. -/
theorem eq_zero_of_sum_eq_zero (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 0) (i : ι) :
    x i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).mp hs i (Finset.mem_univ i)

end Mass

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {M : Matrix I J ℝ}
  {T : Matrix I K ℝ} {U : Matrix K J ℝ}

/-- The contribution of one rank-one term to the private information, bounded through the
dual. -/
theorem term_le_dual (L : Matrix I J ℝ) (β : ℝ)
    (hβ : ∀ (p : I → ℝ) (q : J → ℝ), IsDistribution p → IsDistribution q →
      entropy p + entropy q - ∑ a, ∑ b, L a b * p a * q b ≤ β)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ b, 0 ≤ y b) :
    (∑ b, y b) * entropyMass x + (∑ a, x a) * entropyMass y ≤
      β * ((∑ a, x a) * ∑ b, y b) + ∑ a, ∑ b, L a b * (x a * y b) := by
  rcases (Finset.sum_nonneg fun a _ => hx a).eq_or_lt with ht | ht
  · have hx0 : x = fun _ => 0 := funext fun a => eq_zero_of_sum_eq_zero x hx ht.symm a
    rw [hx0, entropyMass_zero]
    simp
  rcases (Finset.sum_nonneg fun b _ => hy b).eq_or_lt with hu | hu
  · have hy0 : y = fun _ => 0 := funext fun b => eq_zero_of_sum_eq_zero y hy hu.symm b
    rw [hy0, entropyMass_zero]
    simp
  set t := ∑ a, x a with htdef
  set u := ∑ b, y b with hudef
  have hp : IsDistribution fun a => x a / t :=
    ⟨fun a => div_nonneg (hx a) ht.le, by rw [← Finset.sum_div, div_self ht.ne']⟩
  have hq : IsDistribution fun b => y b / u :=
    ⟨fun b => div_nonneg (hy b) hu.le, by rw [← Finset.sum_div, div_self hu.ne']⟩
  have h := hβ _ _ hp hq
  rw [entropyMass_eq x hx ht, entropyMass_eq y hy hu, ← htdef, ← hudef]
  have e : ∑ a, ∑ b, L a b * (x a * y b) =
      t * u * ∑ a, ∑ b, L a b * (x a / t) * (y b / u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [e]
  have htu : 0 < t * u := mul_pos ht hu
  nlinarith [mul_le_mul_of_nonneg_left h htu.le]

namespace Proof

/-- **The dual bound.** Let `M` be a nonnegative matrix that is not zero. If
`H[p] + H[q] - ∑ L a b * p a * q b ≤ β` for all distributions `p` and `q`, then
`H[M] - β - (∑ L a b * M a b) / ∑ M ≤ C[M]`. -/
theorem dual_bound (M L : Matrix I J ℝ) (β : ℝ) (hM0 : ∀ a b, 0 ≤ M a b)
    (hW : 0 < ∑ a, ∑ b, M a b)
    (hβ : ∀ (p : I → ℝ) (q : J → ℝ), IsDistribution p → IsDistribution q →
      entropy p + entropy q - ∑ a, ∑ b, L a b * p a * q b ≤ β) :
    entropy (inducedLaw M) - β - (∑ a, ∑ b, L a b * M a b) / ∑ a, ∑ b, M a b ≤
      commonInfo M := by
  refine le_commonInfoGiven hM0 fun k T U h => ?_
  rw [seedInfo_trivial_eq h hW]
  have hterm : ∀ k, (∑ b, U k b) * entropyMass (fun a => T a k) +
      (∑ a, T a k) * entropyMass (fun b => U k b) ≤
        β * ((∑ a, T a k) * ∑ b, U k b) + ∑ a, ∑ b, L a b * (T a k * U k b) := fun k =>
    term_le_dual L β hβ (fun a => T a k) (fun b => U k b) (fun a => h.1 a k) fun b => h.2.1 k b
  have e1 : ∑ k, (∑ a, T a k) * ∑ b, U k b = ∑ a, ∑ b, M a b := by
    rw [← sum_seedWeight_trivial h, sum_seedWeight_trivial_eq]
  have e2 : ∑ k, ∑ a, ∑ b, L a b * (T a k * U k b) = ∑ a, ∑ b, L a b * M a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← h.2.2]
  have hsum : ∑ k, ((∑ b, U k b) * entropyMass (fun a => T a k) +
      (∑ a, T a k) * entropyMass fun b => U k b) ≤
        β * ∑ a, ∑ b, M a b + ∑ a, ∑ b, L a b * M a b := by
    refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
  have hdiv := div_le_div_of_nonneg_right hsum hW.le
  rw [add_div, mul_div_assoc, div_self hW.ne', mul_one] at hdiv
  linarith

end Proof

end Lemmata.InfoNonnegRank

module

public import Lemmata.ExtendedFormulations.Proof.SeedLaw
public import Lemmata.ExtendedFormulations.Proof.Laws

@[expose] public section

/-!
# The information of a seed in terms of its rank-one terms

For a nonnegative vector `x` let `G(x) = ∑ -x i log (x i) + (∑ x i) log (∑ x i)` be its entropy
mass: the entropy of the normalized vector times the total mass. For a nonnegative factorization
`M = T U` of a nonzero matrix, with column sums `t k` of `T` and row sums `u k` of `U`,
`I[A, B; Π] = H[M] - (∑ k, (u k * G(T · k) + t k * G(U k ·))) / ∑ M`.
The subtracted term is the conditional entropy of the row and the column given the seed.
-/

namespace Lemmata.ExtendedFormulations

open Real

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

end Mass

/-- The entropy mass of the entries of a rank-one matrix. -/
theorem sum_negMulLog_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    ∑ i, ∑ j, negMulLog (x i * y j) - negMulLog ((∑ i, x i) * ∑ j, y j) =
      (∑ j, y j) * entropyMass x + (∑ i, x i) * entropyMass y := by
  have e : ∀ i j, negMulLog (x i * y j) = y j * negMulLog (x i) + x i * negMulLog (y j) :=
    fun i j => negMulLog_mul _ _
  have h1 : ∑ i, ∑ j, negMulLog (x i * y j) =
      (∑ j, y j) * ∑ i, negMulLog (x i) + (∑ i, x i) * ∑ j, negMulLog (y j) := by
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  rw [h1, negMulLog_mul, entropyMass, entropyMass]
  ring

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {M : Matrix I J ℝ}
  {T : Matrix I K ℝ} {U : Matrix K J ℝ}

/-- The total weight of the seed distribution without condition is the sum of the entries of
the matrix. -/
theorem sum_seedWeight_trivial (h : IsNonnegFactorization M T U) :
    ∑ x, seedWeight (trivialCondition (I := I) (J := J)) T U x = ∑ a, ∑ b, M a b := by
  rw [sum_seedWeight_of_factorization _ h]
  simp [trivialCondition]

/-- The total weight of the seed distribution without condition, as a sum over the seed. -/
theorem sum_seedWeight_trivial_eq (T : Matrix I K ℝ) (U : Matrix K J ℝ) :
    ∑ x, seedWeight (trivialCondition (I := I) (J := J)) T U x =
      ∑ k, (∑ a, T a k) * ∑ b, U k b := by
  have h1 : ∀ (z : Unit) (a : I) (b : J), trivialCondition z a b = (1 : ℝ) := fun _ _ _ => rfl
  rw [sum_seedWeight]
  simp only [h1, one_mul, Finset.univ_unique, Finset.sum_singleton]
  calc ∑ a, ∑ b, ∑ k, T a k * U k b = ∑ a, ∑ k, ∑ b, T a k * U k b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, T a k * U k b := Finset.sum_comm
    _ = ∑ k, (∑ a, T a k) * ∑ b, U k b :=
        Finset.sum_congr rfl fun k _ => (Finset.sum_mul_sum _ _ _ _).symm

/-- **The information of a seed without condition.** -/
theorem seedInfo_trivial_eq (h : IsNonnegFactorization M T U) (hW : 0 < ∑ a, ∑ b, M a b) :
    seedInfo (trivialCondition (I := I) (J := J)) T U =
      entropy (inducedLaw M) -
        (∑ k, ((∑ b, U k b) * entropyMass (fun a => T a k) +
          (∑ a, T a k) * entropyMass fun b => U k b)) / ∑ a, ∑ b, M a b := by
  have hω : ∀ (z : Unit) (a : I) (b : J), 0 ≤ trivialCondition z a b := fun _ _ _ => zero_le_one
  set W := ∑ a, ∑ b, M a b with hWdef
  set P := seedLaw (trivialCondition (I := I) (J := J)) T U with hPdef
  have hP : IsDistribution P :=
    isDistribution_seedLaw hω h.1 h.2.1 (by rw [sum_seedWeight_trivial h]; exact hW.ne')
  -- the joint law of row, column and seed
  have hinj : Function.Injective fun x : Unit × I × J × K => ((x.2.1, x.2.2.1), x.2.2.2) := by
    rintro ⟨⟨⟩, a₁, b₁, k₁⟩ ⟨⟨⟩, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, h3]
  have h3 : ∀ a b k, law P (fun x => ((x.2.1, x.2.2.1), x.2.2.2)) ((a, b), k) =
      T a k * U k b / W := by
    intro a b k
    have := law_of_injective P hinj ((), a, b, k)
    rw [this, hPdef]
    simp only [seedLaw]
    rw [sum_seedWeight_trivial h]
    simp only [seedWeight, trivialCondition, one_mul]
    rfl
  have h2 : ∀ k, law P (fun x => x.2.2.2) k = (∑ a, T a k) * (∑ b, U k b) / W := by
    intro k
    rw [← sum_law_pair_fst P (fun x => (x.2.1, x.2.2.1)) (fun x => x.2.2.2) k,
      Fintype.sum_prod_type]
    simp only [h3]
    rw [Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => (Finset.sum_div _ _ _).symm
  have hsumT : ∑ k, (∑ a, T a k) * ∑ b, U k b = W := by
    rw [hWdef, ← sum_seedWeight_trivial h, sum_seedWeight_trivial_eq]
  -- the three entropies
  have e1 : entropy (law P fun x => (x.2.1, x.2.2.1)) = entropy (inducedLaw M) := by
    rw [hPdef, law_seedLaw_pair h]
  have e2 : entropy (law P fun x => x.2.2.2) =
      (∑ k, negMulLog ((∑ a, T a k) * ∑ b, U k b)) / W + log W := by
    have : law P (fun x => x.2.2.2) = fun k => (∑ a, T a k) * (∑ b, U k b) / W := funext h2
    rw [this]
    exact entropy_div _ (fun k => mul_nonneg (Finset.sum_nonneg fun a _ => h.1 a k)
      (Finset.sum_nonneg fun b _ => h.2.1 k b)) hW hsumT
  have e3 : entropy (law P fun x => ((x.2.1, x.2.2.1), x.2.2.2)) =
      (∑ k, ∑ a, ∑ b, negMulLog (T a k * U k b)) / W + log W := by
    have : law P (fun x => ((x.2.1, x.2.2.1), x.2.2.2)) =
        fun t : (I × J) × K => T t.1.1 t.2 * U t.2 t.1.2 / W :=
      funext fun ⟨⟨a, b⟩, k⟩ => h3 a b k
    rw [this, entropy_div (fun t : (I × J) × K => T t.1.1 t.2 * U t.2 t.1.2)
      (fun t => mul_nonneg (h.1 _ _) (h.2.1 _ _)) hW (by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, hWdef]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact (h.2.2 a b).symm)]
    congr 2
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
  have hmi : seedInfo (trivialCondition (I := I) (J := J)) T U =
      mutualInfo P (fun x => (x.2.1, x.2.2.1)) fun x => x.2.2.2 :=
    condMutualInfo_const hP _ _
  rw [hmi, mutualInfo, e1, e2, e3]
  have hk : ∀ k, ∑ a, ∑ b, negMulLog (T a k * U k b) -
      negMulLog ((∑ a, T a k) * ∑ b, U k b) =
        (∑ b, U k b) * entropyMass (fun a => T a k) +
          (∑ a, T a k) * entropyMass fun b => U k b := fun k =>
    sum_negMulLog_mul (fun a => T a k) fun b => U k b
  rw [← Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib]
  field_simp
  ring

end Lemmata.ExtendedFormulations

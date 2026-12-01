module

public import Lemmata.InfoNonnegRank.Proof.Two

@[expose] public section

/-!
# Tensor powers and the disjointness matrix

The common information does not depend on the names of the rows and columns, so the tensoring
lemma extends to tensor powers. The disjointness matrix of an `n`-element set is the `n`-th
tensor power of the disjointness matrix of one element, which gives its common information.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations
open scoped Kronecker

section Reindex

variable {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- Renaming rows and columns does not decrease the common information. -/
theorem commonInfo_le_submatrix (M : Matrix I J ℝ) (hM0 : ∀ a b, 0 ≤ M a b) (eI : I' ≃ I)
    (eJ : J' ≃ J) : commonInfo M ≤ commonInfo (M.submatrix eI eJ) := by
  refine le_commonInfoGiven (fun a b => hM0 _ _) fun k T' U' h' => ?_
  have h : IsNonnegFactorization M (fun a k => T' (eI.symm a) k) fun k b => U' k (eJ.symm b) :=
    ⟨fun a k => h'.1 _ _, fun k b => h'.2.1 _ _, fun a b => by
      have := h'.2.2 (eI.symm a) (eJ.symm b)
      simpa using this⟩
  have hre := Lemmata.CommonInfoUDISJ.seedInfo_reindex_index
    (ω := trivialCondition (I := I) (J := J)) (fun _ _ _ => zero_le_one) h.1 h.2.1
    (Equiv.refl Unit) eI eJ
  have e1 : (fun (a : I') (k : Fin k) => T' (eI.symm (eI a)) k) = T' := by
    funext a k
    rw [Equiv.symm_apply_apply]
  have e2 : (fun (k : Fin k) (b : J') => U' k (eJ.symm (eJ b))) = U' := by
    funext k b
    rw [Equiv.symm_apply_apply]
  rw [e1, e2] at hre
  have hle := commonInfoGiven_le (ω := trivialCondition (I := I) (J := J))
    (fun _ _ _ => zero_le_one) h
  unfold commonInfo
  exact hle.trans (le_of_eq hre.symm)

/-- **The common information does not depend on the names of the rows and columns.** -/
theorem commonInfo_submatrix (M : Matrix I J ℝ) (hM0 : ∀ a b, 0 ≤ M a b) (eI : I' ≃ I)
    (eJ : J' ≃ J) : commonInfo (M.submatrix eI eJ) = commonInfo M := by
  refine le_antisymm ?_ (commonInfo_le_submatrix M hM0 eI eJ)
  have h := commonInfo_le_submatrix (M.submatrix eI eJ) (fun a b => hM0 _ _) eI.symm eJ.symm
  have e : (M.submatrix eI eJ).submatrix eI.symm eJ.symm = M := by
    ext a b
    simp
  rwa [e] at h

end Reindex

section Power

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Splitting a tuple into its first entry and the rest. -/
def splitFin (n : ℕ) (X : Type*) : (Fin (n + 1) → X) ≃ X × (Fin n → X) where
  toFun a := (a 0, fun i => a i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  right_inv p := by
    obtain ⟨x, t⟩ := p
    rfl

omit [Fintype I] [Fintype J] in
/-- A tensor power with one more factor is a Kronecker product. -/
theorem tensorPower_succ (M : Matrix I J ℝ) (n : ℕ) :
    tensorPower M (n + 1) =
      (M ⊗ₖ tensorPower M n).submatrix (splitFin n I) (splitFin n J) := by
  ext a b
  simp only [tensorPower, Matrix.submatrix_apply, splitFin, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply]
  exact Fin.prod_univ_succ _

omit [Fintype I] [Fintype J] in
theorem tensorPower_nonneg {M : Matrix I J ℝ} (hM0 : ∀ a b, 0 ≤ M a b) (n : ℕ)
    (a : Fin n → I) (b : Fin n → J) : 0 ≤ tensorPower M n a b :=
  Finset.prod_nonneg fun _ _ => hM0 _ _

/-- The sum of the entries of a tensor power of a nonzero nonnegative matrix is positive. -/
theorem sum_tensorPower_pos {M : Matrix I J ℝ} (hM0 : ∀ a b, 0 ≤ M a b)
    (hM : 0 < ∑ a, ∑ b, M a b) (n : ℕ) : 0 < ∑ a, ∑ b, tensorPower M n a b := by
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ : I => (0 : ℝ)) (g := fun a => ∑ b, M a b) (by simpa using hM)
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ : J => (0 : ℝ)) (g := fun b => M a₀ b) (by simpa using ha₀)
  have hpos : 0 < tensorPower M n (fun _ => a₀) fun _ => b₀ :=
    Finset.prod_pos fun _ _ => hb₀
  calc (0 : ℝ) < tensorPower M n (fun _ => a₀) fun _ => b₀ := hpos
    _ ≤ ∑ b, tensorPower M n (fun _ => a₀) b :=
        Finset.single_le_sum (f := fun b => tensorPower M n (fun _ => a₀) b)
          (fun b _ => tensorPower_nonneg hM0 n _ b) (Finset.mem_univ _)
    _ ≤ ∑ a, ∑ b, tensorPower M n a b :=
        Finset.single_le_sum (f := fun a => ∑ b, tensorPower M n a b)
          (fun a _ => Finset.sum_nonneg fun b _ => tensorPower_nonneg hM0 n a b)
          (Finset.mem_univ _)

/-- The induced distribution of a nonzero nonnegative matrix is a distribution. -/
theorem isDistribution_inducedLaw {M : Matrix I J ℝ} (hM0 : ∀ a b, 0 ≤ M a b)
    (hM : 0 < ∑ a, ∑ b, M a b) : IsDistribution (inducedLaw M) := by
  refine ⟨fun x => div_nonneg (hM0 _ _) hM.le, ?_⟩
  simp only [inducedLaw]
  rw [← Finset.sum_div, Fintype.sum_prod_type, div_self hM.ne']

namespace Proof

/-- **Common information of tensor powers.** For a nonnegative matrix that is not zero, the
common information of the `n`-th tensor power is `n` times the common information. -/
theorem commonInfo_tensorPower (M : Matrix I J ℝ) (hM0 : ∀ a b, 0 ≤ M a b)
    (hM : 0 < ∑ a, ∑ b, M a b) (n : ℕ) : commonInfo (tensorPower M n) = n * commonInfo M := by
  induction n with
  | zero =>
    have h0 : 0 ≤ commonInfo (tensorPower M 0) :=
      commonInfoGiven_nonneg (fun _ _ _ => zero_le_one) _
    have h1 := (commonInfo_bounds (tensorPower M 0) (tensorPower_nonneg hM0 0)).2.1
    have h2 := entropy_law_le_log_card
      (isDistribution_inducedLaw (tensorPower_nonneg hM0 0) (sum_tensorPower_pos hM0 hM 0))
      (Prod.fst : (Fin 0 → I) × (Fin 0 → J) → Fin 0 → I)
    have h3 : Fintype.card (Fin 0 → I) = 1 := by simp
    rw [h3, Nat.cast_one, log_one] at h2
    rw [Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [tensorPower_succ, commonInfo_submatrix (M ⊗ₖ tensorPower M n)
        (fun p q => mul_nonneg (hM0 _ _) (tensorPower_nonneg hM0 n _ _)),
      commonInfo_kronecker M (tensorPower M n) hM0 (tensorPower_nonneg hM0 n) hM
        (sum_tensorPower_pos hM0 hM n), ih]
    push_cast
    ring

end Proof

end Power

section Disj

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The subsets of `α` as 0/1 vectors indexed by `Fin n`, for `n` the number of elements. -/
noncomputable def finVec (α : Type*) [Fintype α] [DecidableEq α] :
    (Fin (Fintype.card α) → Bool) ≃ Finset α :=
  ((Fintype.equivFin α).arrowCongr (Equiv.refl Bool)).symm.trans Lemmata.CommonInfoUDISJ.vecSet

theorem mem_finVec (a : Fin (Fintype.card α) → Bool) (x : α) :
    x ∈ finVec α a ↔ a (Fintype.equivFin α x) = true := by
  rw [finVec, Equiv.trans_apply, Lemmata.CommonInfoUDISJ.mem_vecSet]
  rfl

/-- The entries of the tensor powers of the disjointness matrix of one element. -/
theorem tensorPower_disjTwo (n : ℕ) (a b : Fin n → Bool) :
    tensorPower disjTwo n a b = if ∀ i, ¬(a i = true ∧ b i = true) then 1 else 0 := by
  unfold tensorPower disjTwo
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => by
      have := h i
      simp only [this, ↓reduceIte]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, and_self, ↓reduceIte])

/-- The disjointness matrix is a tensor power of the disjointness matrix of one element. -/
theorem disjMatrix_submatrix :
    (disjMatrix α).submatrix (finVec α) (finVec α) = tensorPower disjTwo (Fintype.card α) := by
  ext a b
  rw [Matrix.submatrix_apply, tensorPower_disjTwo, disjMatrix]
  have h : Disjoint (finVec α a) (finVec α b) ↔ ∀ i, ¬(a i = true ∧ b i = true) := by
    rw [Finset.disjoint_left]
    constructor
    · rintro h i ⟨ha, hb⟩
      have ha' : (Fintype.equivFin α).symm i ∈ finVec α a := by
        rw [mem_finVec, Equiv.apply_symm_apply]
        exact ha
      have hb' : (Fintype.equivFin α).symm i ∈ finVec α b := by
        rw [mem_finVec, Equiv.apply_symm_apply]
        exact hb
      exact h ha' hb'
    · intro h x hxa hxb
      exact h _ ⟨(mem_finVec a x).mp hxa, (mem_finVec b x).mp hxb⟩
  simp only [h]

omit [Fintype α] in
theorem disjMatrix_nonneg (a b : Finset α) : 0 ≤ disjMatrix α a b := by
  unfold disjMatrix
  split_ifs <;> norm_num

namespace Proof

/-- **The common information of the disjointness matrix** of an `n`-element set is
`n · (2/3) log 2`. -/
theorem commonInfo_disjMatrix :
    commonInfo (disjMatrix α) = Fintype.card α * (2 / 3 * log 2) := by
  rw [← commonInfo_submatrix (disjMatrix α) disjMatrix_nonneg (finVec α) (finVec α),
    disjMatrix_submatrix,
    commonInfo_tensorPower disjTwo disjTwo_nonneg (by rw [sum_disjTwo]; norm_num),
    commonInfo_disjTwo]

end Proof

end Disj

end Lemmata.InfoNonnegRank

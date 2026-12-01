module

public import Lemmata.InfoNonnegRank.Proof.Kronecker

@[expose] public section

/-!
# Seeds of Kronecker products: marginal factorizations

Adding up the rows and the columns of a nonnegative factorization along maps of the row and
column indices gives a nonnegative factorization of the matrix of the block sums, with the same
seed. For a Kronecker product `M ⊗ₖ N` the block sums along the first coordinates are a multiple
of `M`, so every seed of `M ⊗ₖ N` is a seed of `M` and of `N`, and its information is at least
the sum of the two common informations by the direct sum property.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations
open scoped Kronecker

section Push

variable {I J K I'' J'' Λ σ : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype I'']
  [Fintype J''] [Fintype Λ]

/-- The joint law of a function of the row and the column, the seed and the condition. -/
theorem law_fun_seed_condition [DecidableEq σ] (P : Λ × I × J × K → ℝ) (S : I → J → σ) (s : σ)
    (k : K) (c : Λ) :
    law P (fun x => (S x.2.1 x.2.2.1, x.2.2.2, x.1)) (s, k, c) =
      ∑ a, ∑ b, if S a b = s then P (c, a, b, k) else 0 := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hk']
    · simp
  · intro z _ hz
    simp [hz]
  · simp

variable [DecidableEq I] [DecidableEq J] (pI : I'' → I) (pJ : J'' → J)

/-- The sums of the rows of the first factor over the fibres of `pI`. -/
def pushRow (T : Matrix I'' K ℝ) : Matrix I K ℝ :=
  fun a k => ∑ a'', if pI a'' = a then T a'' k else 0

/-- The sums of the columns of the second factor over the fibres of `pJ`. -/
def pushCol (U : Matrix K J'' ℝ) : Matrix K J ℝ :=
  fun k b => ∑ b'', if pJ b'' = b then U k b'' else 0

omit [Fintype I] [Fintype J] [Fintype K] [Fintype J''] [DecidableEq J] in
theorem pushRow_nonneg {T : Matrix I'' K ℝ} (hT : ∀ a k, 0 ≤ T a k) (a : I) (k : K) :
    0 ≤ pushRow pI T a k :=
  Finset.sum_nonneg fun a'' _ => by
    split_ifs
    · exact hT _ _
    · exact le_rfl

omit [Fintype I] [Fintype J] [Fintype K] [Fintype I''] [DecidableEq I] in
theorem pushCol_nonneg {U : Matrix K J'' ℝ} (hU : ∀ k b, 0 ≤ U k b) (k : K) (b : J) :
    0 ≤ pushCol pJ U k b :=
  Finset.sum_nonneg fun b'' _ => by
    split_ifs
    · exact hU _ _
    · exact le_rfl

omit [Fintype I] [Fintype J] [Fintype K] in
/-- The product of a row sum and a column sum. -/
theorem pushRow_mul_pushCol (T : Matrix I'' K ℝ) (U : Matrix K J'' ℝ) (a : I) (b : J) (k : K) :
    pushRow pI T a k * pushCol pJ U k b =
      ∑ a'', ∑ b'', if (pI a'', pJ b'') = (a, b) then T a'' k * U k b'' else 0 := by
  rw [pushRow, pushCol, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => ?_
  by_cases h1 : pI a'' = a <;> by_cases h2 : pJ b'' = b <;> simp [h1, h2]

omit [Fintype J] [Fintype K] [Fintype J''] [DecidableEq J] in
/-- Adding up the row sums over all values of `pI` gives the sum of all rows. -/
theorem sum_pushRow (T : Matrix I'' K ℝ) (k : K) : ∑ a, pushRow pI T a k = ∑ a'', T a'' k := by
  simp only [pushRow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype I] [Fintype K] [Fintype I''] [DecidableEq I] in
theorem sum_pushCol (U : Matrix K J'' ℝ) (k : K) : ∑ b, pushCol pJ U k b = ∑ b'', U k b'' := by
  simp only [pushCol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b'' _ => ?_
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- The total weight of the seed distribution without condition, as a sum over the seed. -/
theorem sum_seedWeight_trivial_eq (T : Matrix I'' K ℝ) (U : Matrix K J'' ℝ) :
    ∑ x, seedWeight (trivialCondition (I := I'') (J := J'')) T U x =
      ∑ k, (∑ a, T a k) * ∑ b, U k b := by
  have h1 : ∀ (z : Unit) (a : I'') (b : J''), trivialCondition z a b = (1 : ℝ) := fun _ _ _ => rfl
  rw [sum_seedWeight]
  simp only [h1, one_mul, Finset.univ_unique, Finset.sum_singleton]
  calc ∑ a, ∑ b, ∑ k, T a k * U k b = ∑ a, ∑ k, ∑ b, T a k * U k b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, T a k * U k b := Finset.sum_comm
    _ = ∑ k, (∑ a, T a k) * ∑ b, U k b :=
        Finset.sum_congr rfl fun k _ => (Finset.sum_mul_sum _ _ _ _).symm

/-- The total weight of the seed distribution does not change. -/
theorem sum_seedWeight_push (T : Matrix I'' K ℝ) (U : Matrix K J'' ℝ) :
    ∑ x, seedWeight (trivialCondition (I := I) (J := J)) (pushRow pI T) (pushCol pJ U) x =
      ∑ x, seedWeight (trivialCondition (I := I'') (J := J'')) T U x := by
  rw [sum_seedWeight_trivial_eq, sum_seedWeight_trivial_eq]
  exact Finset.sum_congr rfl fun k _ => by rw [sum_pushRow, sum_pushCol]

/-- **The pushed factorization has the same seed.** Under the seed distribution of `(T, U)`, the
images of the row and the column under `pI` and `pJ`, the seed and the condition have the joint
law of the row, the column, the seed and the condition of the pushed factorization. -/
theorem law_push (T : Matrix I'' K ℝ) (U : Matrix K J'' ℝ) :
    law (seedLaw (trivialCondition (I := I'') (J := J'')) T U)
        (fun x => ((pI x.2.1, pJ x.2.2.1), x.2.2.2, x.1)) =
      law (seedLaw (trivialCondition (I := I) (J := J)) (pushRow pI T) (pushCol pJ U))
        (fun y => ((y.2.1, y.2.2.1), y.2.2.2, y.1)) := by
  funext t
  obtain ⟨⟨a, b⟩, k, u⟩ := t
  have hinj : Function.Injective fun y : Unit × I × J × K => ((y.2.1, y.2.2.1), y.2.2.2, y.1) := by
    rintro ⟨⟨⟩, a₁, b₁, k₁⟩ ⟨⟨⟩, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, h3]
  have hr := law_of_injective
    (seedLaw (trivialCondition (I := I) (J := J)) (pushRow pI T) (pushCol pJ U)) hinj (u, a, b, k)
  rw [hr, law_fun_seed_condition _ (fun a'' b'' => (pI a'', pJ b''))]
  simp only [seedLaw]
  rw [sum_seedWeight_push pI pJ T U]
  simp only [seedWeight, trivialCondition, one_mul]
  rw [pushRow_mul_pushCol, Finset.sum_div]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b'' _ => ?_
  split_ifs
  · rfl
  · rw [zero_div]

end Push

section Kron

variable {I J I' J' K : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype K]
  {M : Matrix I J ℝ} {N : Matrix I' J' ℝ} {T : Matrix (I × I') K ℝ} {U : Matrix K (J × J') ℝ}

/-- The block sums of a Kronecker product along the first coordinates. -/
theorem sum_kronecker_fst [DecidableEq I] [DecidableEq J] (M : Matrix I J ℝ)
    (N : Matrix I' J' ℝ) (a : I) (b : J) :
    ∑ p : I × I', ∑ q : J × J', (if (p.1, q.1) = (a, b) then (M ⊗ₖ N) p q else 0) =
      (∑ a', ∑ b', N a' b') * M a b := by
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single a (fun a₁ _ ha₁ => by simp [ha₁]) (by simp), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b (fun b₁ _ hb₁ => by simp [hb₁]) (by simp), Finset.sum_mul]
  exact Finset.sum_congr rfl fun b' _ => by simp [mul_comm]

/-- The block sums of a Kronecker product along the second coordinates. -/
theorem sum_kronecker_snd [DecidableEq I'] [DecidableEq J'] (M : Matrix I J ℝ)
    (N : Matrix I' J' ℝ) (a' : I') (b' : J') :
    ∑ p : I × I', ∑ q : J × J', (if (p.2, q.2) = (a', b') then (M ⊗ₖ N) p q else 0) =
      (∑ a, ∑ b, M a b) * N a' b' := by
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a' (fun a₁ _ ha₁ => by simp [ha₁]) (by simp), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b' (fun b₁ _ hb₁ => by simp [hb₁]) (by simp)]
  simp

/-- The sums of the terms of a pushed factorization are the block sums of the matrix. -/
theorem sum_pushRow_mul_pushCol {I₀ J₀ I'' J'' : Type*} [Fintype I''] [Fintype J'']
    [DecidableEq I₀] [DecidableEq J₀] (pI : I'' → I₀) (pJ : J'' → J₀) {M'' : Matrix I'' J'' ℝ}
    {T : Matrix I'' K ℝ} {U : Matrix K J'' ℝ} (h : IsNonnegFactorization M'' T U) (a : I₀)
    (b : J₀) :
    ∑ k, pushRow pI T a k * pushCol pJ U k b =
      ∑ p, ∑ q, if (pI p, pJ q) = (a, b) then M'' p q else 0 := by
  rw [Finset.sum_congr rfl fun k _ => pushRow_mul_pushCol pI pJ T U a b k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · exact (h.2.2 p q).symm
  · exact Finset.sum_const_zero

/-- The factorization pushed along the first coordinates is a factorization of a multiple of the
first factor of the Kronecker product. -/
theorem isNonnegFactorization_push_fst [DecidableEq I] [DecidableEq J]
    (h : IsNonnegFactorization (M ⊗ₖ N) T U) :
    IsNonnegFactorization ((∑ a', ∑ b', N a' b') • M) (pushRow Prod.fst T)
      (pushCol Prod.fst U) := by
  refine ⟨pushRow_nonneg _ h.1, pushCol_nonneg _ h.2.1, fun a b => ?_⟩
  rw [sum_pushRow_mul_pushCol Prod.fst Prod.fst h, sum_kronecker_fst]
  rfl

/-- The factorization pushed along the second coordinates is a factorization of a multiple of
the second factor of the Kronecker product. -/
theorem isNonnegFactorization_push_snd [DecidableEq I'] [DecidableEq J']
    (h : IsNonnegFactorization (M ⊗ₖ N) T U) :
    IsNonnegFactorization ((∑ a, ∑ b, M a b) • N) (pushRow Prod.snd T) (pushCol Prod.snd U) := by
  refine ⟨pushRow_nonneg _ h.1, pushCol_nonneg _ h.2.1, fun a' b' => ?_⟩
  rw [sum_pushRow_mul_pushCol Prod.snd Prod.snd h, sum_kronecker_snd]
  rfl

/-- Under a seed of a Kronecker product, the two blocks of the row and column are
independent. -/
theorem condMutualInfo_blocks (h : IsNonnegFactorization (M ⊗ₖ N) T U) :
    condMutualInfo (seedLaw (trivialCondition (I := I × I') (J := J × J')) T U)
      (fun x => (x.2.1.1, x.2.2.1.1)) (fun x => (x.2.1.2, x.2.2.1.2)) (fun x => x.1) = 0 := by
  have hω : ∀ (z : Unit) (a : I × I') (b : J × J'), 0 ≤ trivialCondition z a b :=
    fun _ _ _ => zero_le_one
  have hP := seedLaw_nonneg hω h.1 h.2.1
  refine condMutualInfo_eq_zero_of_prod hP _ _ _
    (fun (p : I × J) (_ : Unit) => M p.1 p.2 /
      ∑ z : Unit, ∑ a : I × I', ∑ b : J × J', trivialCondition z a b * (M ⊗ₖ N) a b)
    (fun (q : I' × J') (_ : Unit) => N q.1 q.2) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨⟩
  have hinj : Function.Injective fun t : Unit × (I × I') × (J × J') =>
      ((t.2.1.1, t.2.2.1), (t.2.1.2, t.2.2.2), t.1) := by
    rintro ⟨⟨⟩, ⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨⟩, ⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [h1, h2, h3, h4]
  have hl := Lemmata.CommonInfoUDISJ.law_comp_injective
    (seedLaw (trivialCondition (I := I × I') (J := J × J')) T U)
    (fun x => (x.1, x.2.1, x.2.2.1)) hinj ((), (a, a'), (b, b'))
  rw [law_seedLaw_condition _ h] at hl
  refine hl.trans ?_
  simp only [trivialCondition, one_mul, Matrix.kroneckerMap_apply]
  ring

/-- **Every seed of a Kronecker product** of two nonzero nonnegative matrices has at least the
sum of the common informations. -/
theorem seedInfo_kronecker_ge (hM : 0 < ∑ a, ∑ b, M a b) (hN : 0 < ∑ a', ∑ b', N a' b')
    (h : IsNonnegFactorization (M ⊗ₖ N) T U) :
    commonInfo M + commonInfo N ≤
      seedInfo (trivialCondition (I := I × I') (J := J × J')) T U := by
  classical
  have hω : ∀ (z : Unit) (a : I × I') (b : J × J'), 0 ≤ trivialCondition z a b :=
    fun _ _ _ => zero_le_one
  set P := seedLaw (trivialCondition (I := I × I') (J := J × J')) T U with hPdef
  have hP : ∀ x, 0 ≤ P x := seedLaw_nonneg hω h.1 h.2.1
  have e1 : condMutualInfo P (fun x => ((x.2.1.1, x.2.2.1.1), (x.2.1.2, x.2.2.1.2)))
      (fun x => x.2.2.2) (fun x => x.1) = seedInfo trivialCondition T U :=
    condMutualInfo_congr_left hP (X := fun x : Unit × (I × I') × (J × J') × K => (x.2.1, x.2.2.1))
      (X' := fun x => ((x.2.1.1, x.2.2.1.1), (x.2.1.2, x.2.2.1.2)))
      (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      (fun _ => rfl) (fun _ => rfl) _ _
  have e2 := condMutualInfo_pair_ge hP (fun x => (x.2.1.1, x.2.2.1.1))
    (fun x => (x.2.1.2, x.2.2.1.2)) (fun x => x.2.2.2) (fun x => x.1) (condMutualInfo_blocks h)
  have e3 : condMutualInfo P (fun x => (x.2.1.1, x.2.2.1.1)) (fun x => x.2.2.2) (fun x => x.1) =
      seedInfo (trivialCondition (I := I) (J := J)) (pushRow Prod.fst T) (pushCol Prod.fst U) :=
    condMutualInfo_eq_of_law _ _ _ _ _ _ _ _ (law_push Prod.fst Prod.fst T U)
  have e4 : condMutualInfo P (fun x => (x.2.1.2, x.2.2.1.2)) (fun x => x.2.2.2) (fun x => x.1) =
      seedInfo (trivialCondition (I := I') (J := J')) (pushRow Prod.snd T)
        (pushCol Prod.snd U) :=
    condMutualInfo_eq_of_law _ _ _ _ _ _ _ _ (law_push Prod.snd Prod.snd T U)
  have h3 := commonInfoGiven_le (ω := trivialCondition (I := I) (J := J))
    (fun _ _ _ => zero_le_one) (isNonnegFactorization_push_fst h)
  have h4 := commonInfoGiven_le (ω := trivialCondition (I := I') (J := J'))
    (fun _ _ _ => zero_le_one) (isNonnegFactorization_push_snd h)
  rw [(commonInfo_scale M trivialCondition _ hN).1] at h3
  rw [(commonInfo_scale N trivialCondition _ hM).1] at h4
  unfold commonInfo
  linarith

namespace Proof

/-- **Common information and tensoring.** For nonzero nonnegative matrices, the common
information of the Kronecker product is the sum of the common informations. -/
theorem commonInfo_kronecker (M : Matrix I J ℝ) (N : Matrix I' J' ℝ) (hM0 : ∀ a b, 0 ≤ M a b)
    (hN0 : ∀ a b, 0 ≤ N a b) (hM : 0 < ∑ a, ∑ b, M a b) (hN : 0 < ∑ a', ∑ b', N a' b') :
    commonInfo (M ⊗ₖ N) = commonInfo M + commonInfo N := by
  have hω : ∀ (z : Unit) (a : I × I') (b : J × J'), 0 ≤ trivialCondition z a b :=
    fun _ _ _ => zero_le_one
  refine le_antisymm ?_ ?_
  · have key : ∀ (k k' : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ)
        (T' : Matrix I' (Fin k') ℝ) (U' : Matrix (Fin k') J' ℝ), IsNonnegFactorization M T U →
        IsNonnegFactorization N T' U' →
        commonInfo (M ⊗ₖ N) ≤ seedInfo (trivialCondition (I := I) (J := J)) T U +
          seedInfo (trivialCondition (I := I') (J := J')) T' U' := by
      intro k k' T U T' U' h h'
      rw [← seedInfo_kronecker h h' hM hN]
      exact commonInfoGiven_le hω (h.kronecker h')
    have h1 : ∀ (k' : ℕ) (T' : Matrix I' (Fin k') ℝ) (U' : Matrix (Fin k') J' ℝ),
        IsNonnegFactorization N T' U' →
        commonInfo (M ⊗ₖ N) - seedInfo (trivialCondition (I := I') (J := J')) T' U' ≤
          commonInfo M := fun k' T' U' h' =>
      le_commonInfoGiven hM0 fun k T U h => by linarith [key k k' T U T' U' h h']
    have h2 : commonInfo (M ⊗ₖ N) - commonInfo M ≤ commonInfo N :=
      le_commonInfoGiven hN0 fun k' T' U' h' => by linarith [h1 k' T' U' h']
    linarith
  · exact le_commonInfoGiven (fun p q => mul_nonneg (hM0 _ _) (hN0 _ _))
      fun k T U h => seedInfo_kronecker_ge hM hN h

end Proof

end Kron

end Lemmata.InfoNonnegRank

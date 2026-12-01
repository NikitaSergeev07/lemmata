module

public import Lemmata.CommonInfoUDISJ.Proof.Split

@[expose] public section

/-!
# Seeds of matrices with the pattern of unique disjointness

For a matrix on 0/1 vectors that equals `1` on disjoint pairs and `1 - ε` on pairs with exactly
one common element, every seed has information at least `log 2 · ε · n / 8` given the condition
of unique disjointness. The coordinates are separated by the direct sum property, and each
coordinate is handled by the bound for one coordinate.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

section Laws

variable {Λ I J K : Type*} [Fintype Λ] [Fintype I] [Fintype J] [Fintype K]

/-- The joint law of a bit computed from the row and the column, the seed and the condition. -/
theorem law_bit_seed_condition (P : Λ × I × J × K → ℝ) (S : I → J → Bool) (s : Bool) (k : K)
    (c : Λ) :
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

/-- A double sum of products with a common factor. -/
theorem sum_sum_mul_div {ι κ : Type*} [Fintype ι] [Fintype κ] (c W : ℝ) (f : ι → ℝ)
    (g : κ → ℝ) : ∑ a, ∑ b, c * (f a * g b) / W = c * ((∑ a, f a) * ∑ b, g b) / W := by
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]

end Laws

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]

/-- A double sum over 0/1 vectors, split at a coordinate. -/
theorem sum_sum_split (j : α) (F : (α → Bool) → (α → Bool) → ℝ) :
    ∑ a, ∑ b, F a b =
      ∑ s, ∑ t, ∑ a' : {i // i ≠ j} → Bool, ∑ b' : {i // i ≠ j} → Bool,
        F (joinAt j s a') (joinAt j t b') := by
  rw [sum_split j]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∀ a' : {i // i ≠ j} → Bool, ∑ b, F (joinAt j s a') b =
      ∑ t, ∑ b' : {i // i ≠ j} → Bool, F (joinAt j s a') (joinAt j t b') := fun a' =>
    sum_split j _
  rw [Finset.sum_congr rfl fun a' _ => e a']
  exact Finset.sum_comm

/-- A matrix on 0/1 vectors has the **pattern of unique disjointness** with parameter `ε` if its
entries are `1` on disjoint pairs and `1 - ε` on pairs with exactly one common element. -/
def IsBoolPattern (ε : ℝ) (M : Matrix (α → Bool) (α → Bool) ℝ) : Prop :=
  (∀ a b, (∀ i, ¬(a i = true ∧ b i = true)) → M a b = 1) ∧
    ∀ a b j, a j = true → b j = true → (∀ i, i ≠ j → ¬(a i = true ∧ b i = true)) →
      M a b = 1 - ε

variable {M : Matrix (α → Bool) (α → Bool) ℝ} {T : Matrix (α → Bool) K ℝ}
  {U : Matrix K (α → Bool) ℝ} {ε : ℝ}

omit [DecidableEq α] in
/-- Where the condition has positive weight the matrix equals one. -/
theorem boolCond_mul (hM : IsBoolPattern ε M) (c a b : α → Bool) :
    boolCond α c a b * M a b = boolCond α c a b := by
  by_cases h0 : boolCond α c a b = 0
  · rw [h0, zero_mul]
  · rw [hM.1 a b (disjoint_of_weight_ne_zero h0), mul_one]

/-- The entries of the matrix on the vectors that are joined at `j` from disjoint parts. -/
theorem pattern_join (hM : IsBoolPattern ε M) (j : α) (s t : Bool)
    {c' a' b' : {i // i ≠ j} → Bool} (h0 : rowW c' a' * colW c' b' ≠ 0) :
    M (joinAt j s a') (joinAt j t b') = if s = true ∧ t = true then 1 - ε else 1 := by
  have hd := disjoint_of_weight_ne_zero h0
  split_ifs with hst
  · refine hM.2 _ _ j ?_ ?_ fun i hi => ?_
    · rw [joinAt_self, hst.1]
    · rw [joinAt_self, hst.2]
    · have := hd ⟨i, hi⟩
      rwa [← joinAt_ne j s a' ⟨i, hi⟩, ← joinAt_ne j t b' ⟨i, hi⟩] at this
  · refine hM.1 _ _ fun i => ?_
    by_cases hi : i = j
    · subst hi
      rwa [joinAt_self, joinAt_self]
    · have := hd ⟨i, hi⟩
      rwa [← joinAt_ne j s a' ⟨i, hi⟩, ← joinAt_ne j t b' ⟨i, hi⟩] at this

/-- The sums of the first factor over the rows with bit `s` at `j` that are allowed by the coins
`c'` at the other coordinates. -/
def rowSum (T : Matrix (α → Bool) K ℝ) (j : α) (s : Bool) (c' : {i // i ≠ j} → Bool)
    (k : K) : ℝ :=
  ∑ a', rowW c' a' * T (joinAt j s a') k

/-- The sums of the second factor over the columns with bit `t` at `j` that are allowed by the
coins `c'` at the other coordinates. -/
def colSum (U : Matrix K (α → Bool) ℝ) (j : α) (t : Bool) (c' : {i // i ≠ j} → Bool)
    (k : K) : ℝ :=
  ∑ b', colW c' b' * U k (joinAt j t b')

/-- The sums over the seed of the products of the row and column sums. -/
theorem sum_rowSum_mul_colSum (hM : IsBoolPattern ε M) (h : IsNonnegFactorization M T U)
    (j : α) (s t : Bool) (c' : {i // i ≠ j} → Bool) :
    ∑ k, rowSum T j s c' k * colSum U j t c' k =
      (if s = true ∧ t = true then 1 - ε else 1) *
        ((∑ a', rowW c' a') * ∑ b', colW c' b') := by
  have e1 : ∀ k, rowSum T j s c' k * colSum U j t c' k =
      ∑ a', ∑ b', rowW c' a' * colW c' b' * (T (joinAt j s a') k * U k (joinAt j t b')) := by
    intro k
    rw [rowSum, colSum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
  have e2 : ∀ a' : {i // i ≠ j} → Bool,
      ∑ k, ∑ b', rowW c' a' * colW c' b' * (T (joinAt j s a') k * U k (joinAt j t b')) =
        ∑ b', rowW c' a' * colW c' b' * (if s = true ∧ t = true then 1 - ε else 1) := by
    intro a'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.mul_sum, ← h.2.2]
    by_cases h0 : rowW c' a' * colW c' b' = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [pattern_join hM j s t h0]
  rw [Finset.sum_congr rfl fun a' _ => e2 a', Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b' _ => by ring

/-- The total weight of the seed distribution is positive. -/
theorem sum_seedWeight_pos (hM0 : ∀ a b, 0 ≤ M a b) (hM : IsBoolPattern ε M)
    (h : IsNonnegFactorization M T U) : 0 < ∑ y, seedWeight (boolCond α) T U y := by
  rw [sum_seedWeight_of_factorization _ h]
  have hterm : ∀ z a b, 0 ≤ boolCond α z a b * M a b := fun z a b =>
    mul_nonneg (boolCond_nonneg _ _ _) (hM0 a b)
  have h0 : boolCond α (fun _ => false) (fun _ => false) (fun _ => false) *
      M (fun _ => false) (fun _ => false) = 1 := by
    rw [hM.1 _ _ (by simp), boolCond_eq_prod]
    simp [rowBit, colBit]
  calc (0 : ℝ) < 1 := one_pos
    _ = boolCond α (fun _ => false) (fun _ => false) (fun _ => false) *
        M (fun _ => false) (fun _ => false) := h0.symm
    _ ≤ ∑ b, boolCond α (fun _ => false) (fun _ => false) b * M (fun _ => false) b :=
        Finset.single_le_sum
          (f := fun b => boolCond α (fun _ => false) (fun _ => false) b * M (fun _ => false) b)
          (fun b _ => hterm _ _ _) (Finset.mem_univ _)
    _ ≤ ∑ a, ∑ b, boolCond α (fun _ => false) a b * M a b :=
        Finset.single_le_sum (f := fun a => ∑ b, boolCond α (fun _ => false) a b * M a b)
          (fun a _ => Finset.sum_nonneg fun b _ => hterm _ _ _) (Finset.mem_univ _)
    _ ≤ ∑ z, ∑ a, ∑ b, boolCond α z a b * M a b :=
        Finset.single_le_sum (f := fun z => ∑ a, ∑ b, boolCond α z a b * M a b)
          (fun z _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hterm _ _ _)
          (Finset.mem_univ _)

/-- **The law of a coordinate.** Under the seed distribution, the joint law of the bit
`A_j ∨ B_j`, the seed and the coins, in terms of the row and column sums. -/
theorem law_coordinate (T : Matrix (α → Bool) K ℝ) (U : Matrix K (α → Bool) ℝ) (j : α)
    (cj s : Bool) (c' : {i // i ≠ j} → Bool) (k : K) :
    law (seedLaw (boolCond α) T U) (fun x => (x.2.1 j || x.2.2.1 j, x.2.2.2, x.1))
        (s, k, joinAt j cj c') =
      ∑ s', ∑ t', if (s' || t') = s then
        rowBit cj s' * colBit cj t' * (rowSum T j s' c' k * colSum U j t' c' k) /
          ∑ y, seedWeight (boolCond α) T U y else 0 := by
  rw [law_bit_seed_condition (seedLaw (boolCond α) T U) (fun a b => a j || b j), sum_sum_split j]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun t' _ => ?_
  simp only [joinAt_self]
  have e : ∀ a' b' : {i // i ≠ j} → Bool,
      seedLaw (boolCond α) T U (joinAt j cj c', joinAt j s' a', joinAt j t' b', k) =
        rowBit cj s' * colBit cj t' * ((rowW c' a' * T (joinAt j s' a') k) *
          (colW c' b' * U k (joinAt j t' b'))) / ∑ y, seedWeight (boolCond α) T U y := by
    intro a' b'
    simp only [seedLaw, seedWeight]
    rw [boolCond_join]
    ring
  by_cases hst : (s' || t') = s
  · simp only [hst, ↓reduceIte, e]
    rw [sum_sum_mul_div]
    rfl
  · simp only [hst, ↓reduceIte]
    simp

/-- **Seeds of unique disjointness.** For a nonnegative matrix on 0/1 vectors with the pattern
of unique disjointness, every seed has information at least `log 2 · ε · n / 8` given the
condition of unique disjointness. -/
theorem seedInfo_boolCond_ge (hM0 : ∀ a b, 0 ≤ M a b) (hM : IsBoolPattern ε M)
    (h : IsNonnegFactorization M T U) :
    log 2 * ε * Fintype.card α / 8 ≤ seedInfo (boolCond α) T U := by
  have hW := sum_seedWeight_pos hM0 hM h
  set P := seedLaw (boolCond α) T U with hPdef
  have hP : ∀ x, 0 ≤ P x := seedLaw_nonneg boolCond_nonneg h.1 h.2.1
  have hP1 : ∑ x, P x = 1 := (isDistribution_seedLaw boolCond_nonneg h.1 h.2.1 hW.ne').2
  have hW' := hW
  rw [sum_seedWeight_of_factorization _ h] at hW'
  set W₀ := ∑ z, ∑ a, ∑ b, boolCond α z a b * M a b with hW₀
  -- the pairs of bits
  set X : (α → Bool) × (α → Bool) × (α → Bool) × K → α → Bool × Bool :=
    fun x i => (x.2.1 i, x.2.2.1 i) with hX
  -- data processing
  have h1 : condMutualInfo P X (fun x => x.2.2.2) (fun x => x.1) ≤ seedInfo (boolCond α) T U :=
    condMutualInfo_comp_le hP (fun x => (x.2.1, x.2.2.1)) (fun p i => (p.1 i, p.2 i))
      (fun x => x.2.2.2) fun x => x.1
  -- the law of the pairs of bits and the coins
  have hlaw3 : ∀ c a b, law P (fun x => (x.1, x.2.1, x.2.2.1)) (c, a, b) =
      boolCond α c a b / W₀ := by
    intro c a b
    rw [hPdef, law_seedLaw_condition _ h, boolCond_mul hM]
  have hXZ : ∀ x c, law P (fun ω => (X ω, ω.1)) (x, c) =
      (∏ i, rowBit (c i) (x i).1 * colBit (c i) (x i).2) / W₀ := by
    intro x c
    have hf : Function.Injective fun t : (α → Bool) × (α → Bool) × (α → Bool) =>
        ((fun i => (t.2.1 i, t.2.2 i) : α → Bool × Bool), t.1) := by
      rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have ha : a₁ = a₂ := funext fun i => (Prod.mk.inj (congrFun h1 i)).1
      have hb : b₁ = b₂ := funext fun i => (Prod.mk.inj (congrFun h1 i)).2
      rw [h2, ha, hb]
    have hl := law_comp_injective P (fun x => (x.1, x.2.1, x.2.2.1)) hf
      (c, fun i => (x i).1, fun i => (x i).2)
    rw [hlaw3, boolCond_eq_prod] at hl
    exact hl
  have hZ : ∀ c, law P (fun ω => ω.1) c = 2 ^ Fintype.card α / W₀ := by
    intro c
    rw [← sum_law_pair_fst P X (fun ω => ω.1) c]
    simp only [hXZ]
    have e := Fintype.prod_sum fun (i : α) (p : Bool × Bool) => rowBit (c i) p.1 * colBit (c i) p.2
    rw [← Finset.sum_div, ← e]
    simp only [sum_rowBit_mul_colBit]
    rw [Finset.prod_const, Finset.card_univ]
  have hprod : ∀ x c, law P (fun ω => (X ω, ω.1)) (x, c) =
      law P (fun ω => ω.1) c * ∏ i, (rowBit (c i) (x i).1 * colBit (c i) (x i).2 / 2) := by
    intro x c
    rw [hXZ, hZ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    field_simp
  -- the direct sum
  have h2 : ∑ i, condMutualInfo P (fun x => X x i) (fun x => x.2.2.2) (fun x => x.1) ≤
      condMutualInfo P X (fun x => x.2.2.2) fun x => x.1 :=
    sum_condMutualInfo_le_of_prod hP X _ _
      (fun i p c => rowBit (c i) p.1 * colBit (c i) p.2 / 2) hprod
  -- one coordinate
  have h3 : ∀ j, log 2 * ε / 8 ≤
      condMutualInfo P (fun x => X x j) (fun x => x.2.2.2) fun x => x.1 := by
    intro j
    have hε1 : ε ≤ 1 := by
      have h0 := hM0 (fun i => decide (i = j)) (fun i => decide (i = j))
      rw [hM.2 _ _ j (by simp) (by simp) (fun i hi => by simp [hi])] at h0
      linarith
    have hdp := condMutualInfo_comp_le hP (fun x => X x j) (fun p : Bool × Bool => p.1 || p.2)
      (fun x => x.2.2.2) fun x => x.1
    refine le_trans ?_ hdp
    refine coordinate_bound P hP hP1 _ _ _ (splitAt j) (rowSum T j) (colSum U j) ?_ ?_
      (fun c' => (∑ a', rowW c' a') * ∑ b', colW c' b') hW hε1
      (fun s t c' => sum_rowSum_mul_colSum hM h j s t c') ?_ ?_
    · intro s c k
      exact Finset.sum_nonneg fun a' _ => mul_nonneg (rowW_nonneg _ _) (h.1 _ _)
    · intro s c k
      exact Finset.sum_nonneg fun b' _ => mul_nonneg (colW_nonneg _ _) (h.2.1 _ _)
    · intro s k c'
      rw [splitAt_symm_apply]
      refine (law_coordinate T U j true s c' k).trans ?_
      cases s <;> simp [rowBit, colBit]
    · intro s k c'
      rw [splitAt_symm_apply]
      refine (law_coordinate T U j false s c' k).trans ?_
      cases s <;> simp [rowBit, colBit]
  calc log 2 * ε * Fintype.card α / 8 = ∑ _j : α, log 2 * ε / 8 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ j, condMutualInfo P (fun x => X x j) (fun x => x.2.2.2) (fun x => x.1) :=
        Finset.sum_le_sum fun j _ => h3 j
    _ ≤ condMutualInfo P X (fun x => x.2.2.2) (fun x => x.1) := h2
    _ ≤ seedInfo (boolCond α) T U := h1

end Lemmata.CommonInfoUDISJ

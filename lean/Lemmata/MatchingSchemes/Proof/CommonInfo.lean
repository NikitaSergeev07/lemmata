module

public import Lemmata.MatchingSchemes.Proof.Formulation

@[expose] public section

/-!
# The common information of the slack matrix

The frame, the coins and the allowed pairs of the blocks form a condition in the sense of the
core. Under the seed distribution of a factorization of the slack matrix of the canonical
instance, the condition, the row, the column and the seed are distributed as the image of the
probability space of independent blocks, and the pair of the row and the column determines the
pairs of the blocks. Hence the common information of the slack matrix given the condition grows
linearly in the number of blocks: Proposition 3.2 of the paper.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations

variable {m q : ℕ}

/-! ### The matchings and sets of a frame -/

theorem frameMatching_eq (σ : Equiv.Perm (Pos m q)) (t : Fin m → Fin q × Bool → Fin q × Bool) :
    frameMatching σ t = pull σ (asm t) := by
  funext v
  simp only [frameMatching, pull]
  cases h : σ v.1 with
  | inl p =>
    obtain ⟨i, a⟩ := p
    simp [asm]
  | inr r =>
    simp [asm, ← h]

theorem frameSet_eq (σ : Equiv.Perm (Pos m q)) (t' : Fin m → Bool) :
    frameSet σ t' = pullSet σ (colC t') := by
  ext v
  rw [mem_pullSet, frameSet, colC, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases h : σ v.1 with
  | inl p =>
    obtain ⟨i, a⟩ := p
    simp [inC]
  | inr r =>
    simp [inC]

theorem isPerfectMatching_asm {t : Fin m → Fin q × Bool → Fin q × Bool}
    (ht : ∀ j, IsPerfectMatching (t j)) : IsPerfectMatching (asm t) := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨p, c⟩ := v
    rcases p with ⟨j, a⟩ | r
    · simp [asm, (ht j).1]
    · simp [asm]
  · obtain ⟨p, c⟩ := v
    rcases p with ⟨j, a⟩ | r
    · simp only [asm, Prod.mk.injEq, Sum.inl.injEq, true_and] at hv
      exact (ht j).2 (a, c) (Prod.ext hv.1 hv.2)
    · simp [asm] at hv

theorem asm_injective : Function.Injective (asm (m := m) (q := q)) := by
  intro t t₂ h
  funext j ⟨a, c⟩
  have h1 := congrFun h (Sum.inl (j, a), c)
  simp only [asm, Prod.mk.injEq, Sum.inl.injEq, true_and] at h1
  exact Prod.ext h1.1 h1.2

theorem pull_injective {Q : Type*} (σ : Equiv.Perm Q) : Function.Injective (pull σ) := by
  intro μ ν h
  funext w
  have h1 := congrFun h (σ.symm w.1, w.2)
  simp only [pull, Equiv.apply_symm_apply, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h1
  exact Prod.ext h1.1 h1.2

theorem mem_colC {t' : Fin m → Bool} {v : Pos m q × Bool} :
    v ∈ colC t' ↔ v.2 = false ∧ inC t' v.1 = true := by
  rw [colC, Finset.mem_filter]
  simp

theorem colC_injective (hq : 0 < q) : Function.Injective (colC (m := m) (q := q)) := by
  intro t' t₂ h
  funext j
  have h1 : ((Sum.inl (j, ⟨0, hq⟩), false) : Pos m q × Bool) ∈ colC t' ↔
      ((Sum.inl (j, ⟨0, hq⟩), false) : Pos m q × Bool) ∈ colC t₂ := by rw [h]
  rw [mem_colC, mem_colC] at h1
  simp only [inC, true_and] at h1
  cases h2 : t' j <;> cases h3 : t₂ j <;> simp_all

theorem pullSet_injective {Q : Type*} (σ : Equiv.Perm Q) : Function.Injective (pullSet σ) :=
  Finset.map_injective _

/-- The canonical sets have an odd number of elements. -/
theorem odd_card_colC (hq : Even q) (hm : 0 < m) (t' : Fin m → Bool) :
    Odd (colC (q := q) t').card := by
  rw [colC_eq_colLoc ⟨0, hm⟩]
  exact odd_card_colLoc hq _ (odd_card_uOf hq _) _

/-! ### Rows and columns of a frame -/

/-- The row of the slack matrix that belongs to a frame and the matchings of the blocks. -/
def rowOf (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) (x : Fin m → BMatch q × Bool) :
    {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} :=
  ⟨pull z.1 (asm fun j => (x j).1.1), (isPerfectMatching_asm fun j => (x j).1.2).pull z.1⟩

/-- The column of the slack matrix that belongs to a frame and the bits of the blocks. -/
def colOf (hq : Even q) (hm : 0 < m) (z : Equiv.Perm (Pos m q) × (Fin m → Bool))
    (x : Fin m → BMatch q × Bool) : {S : Finset (Pos m q × Bool) // Odd S.card} :=
  ⟨pullSet z.1 (colC fun j => (x j).2), by
    rw [card_pullSet]
    exact odd_card_colC hq hm _⟩

/-- A frame and the pair of the row and the column determine the pairs of the blocks. -/
theorem rowOf_colOf_injective (hq : Even q) (hm : 0 < m) (hq0 : 0 < q)
    (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) :
    Function.Injective fun x : Fin m → BMatch q × Bool => (rowOf z x, colOf hq hm z x) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  have h1 := asm_injective (pull_injective z.1 (congrArg Subtype.val h.1))
  have h2 := colC_injective hq0 (pullSet_injective z.1 (congrArg Subtype.val h.2))
  funext j
  exact Prod.ext (Subtype.ext (congrFun h1 j)) (congrFun h2 j)

/-- **The condition as a sum.** The weight of a pair under the condition is the sum of the
weights of the pairs of the blocks that give this row and this column; by injectivity there is
at most one. -/
theorem matchingCondition_eq_sum (hq : Even q) (hm : 0 < m) (hq0 : 0 < q)
    (z : Equiv.Perm (Pos m q) × (Fin m → Bool))
    (μ : {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ})
    (S : {S : Finset (Pos m q × Bool) // Odd S.card}) :
    matchingCondition m q z μ S = ∑ x : Fin m → BMatch q × Bool,
      if rowOf z x = μ ∧ colOf hq hm z x = S then
        ∏ i, coinM (z.2 i) (x i).1 * coinU (z.2 i) (x i).2 else 0 := by
  classical
  by_cases h : ∃ (t : Fin m → Fin q × Bool → Fin q × Bool) (t' : Fin m → Bool),
      (∀ i, IsPerfectMatching (t i)) ∧ (∀ i, z.2 i = false → t' i = false) ∧
        (∀ i, z.2 i = true → ∀ v, (t i v).2 = v.2) ∧
          μ.1 = frameMatching z.1 t ∧ S.1 = frameSet z.1 t'
  · have hL : matchingCondition m q z μ S = 1 := by
      simp only [matchingCondition, h, ↓reduceIte]
    obtain ⟨t, t', ht, h0, h1, hμ, hS⟩ := h
    set x₀ : Fin m → BMatch q × Bool := fun i => (⟨t i, ht i⟩, t' i) with hx₀
    have hrow : rowOf z x₀ = μ := Subtype.ext (by rw [hμ, frameMatching_eq]; rfl)
    have hcol : colOf hq hm z x₀ = S := Subtype.ext (by rw [hS, frameSet_eq]; rfl)
    rw [hL, Finset.sum_eq_single x₀]
    · rw [ite_eq_left ⟨hrow, hcol⟩]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      cases hN : z.2 i
      · simp [coinM, coinU, hx₀, h0 i hN]
      · have hs : SidePres (t i) := h1 i hN
        simp [coinM, coinU, hx₀, hs]
    · intro x _ hx
      rw [ite_eq_right]
      rintro ⟨h2, h3⟩
      exact hx (rowOf_colOf_injective hq hm hq0 z
        (Prod.ext (h2.trans hrow.symm) (h3.trans hcol.symm)))
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · have hL : matchingCondition m q z μ S = 0 := by
      simp only [matchingCondition, h, ↓reduceIte]
    rw [hL]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · by_contra hne
      have h1 : ∀ i, coinM (z.2 i) (x i).1 * coinU (z.2 i) (x i).2 ≠ 0 := fun i =>
        Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
      refine h ⟨fun i => (x i).1.1, fun i => (x i).2, fun i => (x i).1.2, fun i hN => ?_,
        fun i hN => ?_, ?_, ?_⟩
      · have h2 := h1 i
        rw [hN] at h2
        by_contra h3
        simp [coinU, h3] at h2
      · have h2 := h1 i
        rw [hN] at h2
        by_contra h3
        have h4 : ¬SidePres (x i).1.1 := h3
        simp [coinM, h4] at h2
      · rw [frameMatching_eq, ← hx.1]
        rfl
      · rw [frameSet_eq, ← hx.2]
        rfl
    · rfl

/-! ### The seed distribution -/

/-- The conditional mutual information under the law of a map is the conditional mutual
information of the composed random variables. -/
theorem condMutualInfo_law_comp {Ω Ω' α β γ : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α]
    [Fintype β] [Fintype γ] (P : Ω → ℝ) (Φ : Ω → Ω') (A : Ω' → α) (B : Ω' → β) (C : Ω' → γ) :
    condMutualInfo (law P Φ) A B C = condMutualInfo P (A ∘ Φ) (B ∘ Φ) (C ∘ Φ) := by
  unfold condMutualInfo
  rw [← law_comp, ← law_comp, ← law_comp, ← law_comp]
  rfl

variable {K : Type*} [Fintype K]

omit [Fintype K] in
/-- The weight of a point of the probability space of the blocks, in terms of the row and the
column. -/
theorem blockWeight_frame (hq : Even q) (hm : 0 < m)
    (T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ)
    (U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ)
    (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) (k : K) (x : Fin m → BMatch q × Bool) :
    blockWeight (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
        (fun z j y => coinU (z.2 j) y) (gA T) (gB U) (z, k, x) =
      (∏ i, coinM (z.2 i) (x i).1 * coinU (z.2 i) (x i).2) *
        (T (rowOf z x) k * U k (colOf hq hm z x)) := by
  have e1 : gA T z (fun i => (x i).1) k = T (rowOf z x) k := extT_apply T (rowOf z x).2 k
  have e2 : gB U z k (fun i => (x i).2) = U k (colOf hq hm z x) :=
    extU_apply U k (colOf hq hm z x).2
  rw [← e1, ← e2]
  rfl

/-- **The seed distribution is the image of the probability space of the blocks.** -/
theorem seedLaw_matching (hq : Even q) (hm : 0 < m) (hq0 : 0 < q)
    (T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ)
    (U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ) :
    seedLaw (matchingCondition m q) T U = law (frameLaw T U)
      fun ω : (Equiv.Perm (Pos m q) × (Fin m → Bool)) × K × (Fin m → BMatch q × Bool) =>
        (ω.1, rowOf ω.1 ω.2.2, colOf hq hm ω.1 ω.2.2, ω.2.1) := by
  classical
  set w := blockWeight (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
    (fun z j y => coinU (z.2 j) y) (gA T) (gB U) with hw
  set Φ : (Equiv.Perm (Pos m q) × (Fin m → Bool)) × K × (Fin m → BMatch q × Bool) →
      (Equiv.Perm (Pos m q) × (Fin m → Bool)) ×
        {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} ×
        {S : Finset (Pos m q × Bool) // Odd S.card} × K :=
    fun ω => (ω.1, rowOf ω.1 ω.2.2, colOf hq hm ω.1 ω.2.2, ω.2.1) with hΦ
  -- the weights of the seed are the image of the weights of the blocks
  have hsw : ∀ y, seedWeight (matchingCondition m q) T U y = law w Φ y := by
    rintro ⟨z, μ, S, k⟩
    have e1 : law w Φ (z, μ, S, k) = ∑ x : Fin m → BMatch q × Bool,
        if rowOf z x = μ ∧ colOf hq hm z x = S then w (z, k, x) else 0 := by
      rw [law, Fintype.sum_prod_type, Finset.sum_eq_single z]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
        · exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator_apply, hΦ]
        · intro k' _ hk'
          exact Finset.sum_eq_zero fun x _ => by simp [hΦ, hk']
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro z' _ hz'
        exact Finset.sum_eq_zero fun p _ => by simp [hΦ, hz']
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e1]
    simp only [seedWeight]
    rw [matchingCondition_eq_sum hq hm hq0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : rowOf z x = μ ∧ colOf hq hm z x = S
    · rw [ite_eq_left hx, ite_eq_left hx, hw, blockWeight_frame hq hm, hx.1, hx.2]
    · rw [ite_eq_right hx, ite_eq_right hx, zero_mul]
  have htot : ∑ y, seedWeight (matchingCondition m q) T U y = ∑ ω, w ω := by
    rw [Finset.sum_congr rfl fun y _ => hsw y, sum_law]
  funext y
  rw [seedLaw, hsw, htot]
  exact (law_div w _ Φ y).symm

/-- **The information of the seed.** The information of the seed of a factorization given the
condition is the information that the seed has about the pairs of the blocks, given the frame
and the coins. -/
theorem seedInfo_matching (hq : Even q) (hm : 0 < m) (hq0 : 0 < q)
    {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hP : IsDistribution (frameLaw T U)) :
    seedInfo (matchingCondition m q) T U =
      condMutualInfo (frameLaw T U) (fun ω => ω.2.2) (fun ω => ω.2.1) fun ω => ω.1 := by
  classical
  have hinj := rowOf_colOf_injective hq hm hq0
  have hne : Nonempty (Fin m → BMatch q × Bool) := ⟨fun _ => (vertB q, false)⟩
  unfold seedInfo
  rw [seedLaw_matching hq hm hq0, condMutualInfo_law_comp]
  change condMutualInfo (frameLaw T U)
    (fun ω => (rowOf ω.1 ω.2.2, colOf hq hm ω.1 ω.2.2)) (fun ω => ω.2.1) (fun ω => ω.1) = _
  unfold condMutualInfo
  have e1 := entropy_law_congr hP.1
    (X := fun ω : (Equiv.Perm (Pos m q) × (Fin m → Bool)) × K × (Fin m → BMatch q × Bool) =>
      (ω.2.2, ω.1))
    (Y := fun ω => ((rowOf ω.1 ω.2.2, colOf hq hm ω.1 ω.2.2), ω.1))
    (fun p => ((rowOf p.2 p.1, colOf hq hm p.2 p.1), p.2))
    (fun p => (Function.invFun (fun x : Fin m → BMatch q × Bool =>
      (rowOf p.2 x, colOf hq hm p.2 x)) p.1, p.2))
    (fun ω => rfl)
    (fun ω => by
      simp only
      rw [Function.leftInverse_invFun (hinj ω.1) ω.2.2])
  have e2 := entropy_law_congr hP.1
    (X := fun ω : (Equiv.Perm (Pos m q) × (Fin m → Bool)) × K × (Fin m → BMatch q × Bool) =>
      (ω.2.2, ω.2.1, ω.1))
    (Y := fun ω => ((rowOf ω.1 ω.2.2, colOf hq hm ω.1 ω.2.2), ω.2.1, ω.1))
    (fun p => ((rowOf p.2.2 p.1, colOf hq hm p.2.2 p.1), p.2.1, p.2.2))
    (fun p => (Function.invFun (fun x : Fin m → BMatch q × Bool =>
      (rowOf p.2.2 x, colOf hq hm p.2.2 x)) p.1, p.2.1, p.2.2))
    (fun ω => rfl)
    (fun ω => by
      simp only
      rw [Function.leftInverse_invFun (hinj ω.1) ω.2.2])
  rw [e1, e2]

/-- **The common information of the slack matrix.** If the blocks are large enough for `ε`, the
common information of the slack matrix of the canonical instance, given the frame, the coins
and the allowed pairs, is at least a positive multiple of the number of blocks. -/
theorem commonInfoGiven_matching_ge {ε : ℝ} (hq : Even q) (hq3 : 3 ≤ q) (hε : 0 ≤ ε)
    (hqε : 4 < (1 - ε) * ((q : ℝ) + 3)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ,
      c * m ≤ commonInfoGiven (matchingSlack (Pos m q × Bool) ε) (matchingCondition m q) := by
  obtain ⟨δ, θ, hδ0, hδ1, hθ, hkey⟩ := exists_params_matching hε (by omega) hqε
  have hr0 : 0 < (Fintype.card (BMatch q) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨vertB q⟩)
  have hr₁0 : 0 < ((sideMatchings q).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (sideMatchings_nonempty hq))
  have hε2 : 0 < 2 + ε := by linarith
  refine ⟨δ ^ 2 * (sideMatchings q).card * θ / (18 * Fintype.card (BMatch q) * (2 + ε)) /
    (Fintype.card (BMatch q) + 2 * (sideMatchings q).card), by positivity, fun m => ?_⟩
  have hω : ∀ z μ S, 0 ≤ matchingCondition m q z μ S := by
    intro z μ S
    unfold matchingCondition
    split_ifs <;> norm_num
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, mul_zero]
    exact commonInfoGiven_nonneg hω _
  refine le_commonInfoGiven (fun μ S => matchingSlack_nonneg hε μ S) fun k T U hf => ?_
  obtain ⟨hP, h⟩ := canonical_info_bound hq hq3 hm hε hδ0 hδ1 hkey hf
  rw [seedInfo_matching hq hm (by omega) hP, mul_comm]
  exact h

end Lemmata.MatchingSchemes

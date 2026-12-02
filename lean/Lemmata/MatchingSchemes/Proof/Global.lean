module

public import Lemmata.MatchingSchemes.Proof.Canon
public import Lemmata.MatchingSchemes.Proof.Blocks

@[expose] public section

/-!
# From a factorization to the local case

A nonnegative factorization of the slack matrix of the canonical instance, a frame and coins for
all blocks define the probability space of independent blocks. For a single block, the weights
of the block and the seed come from a factorization of a multiple of the slack matrix of the
local case, obtained by summing the factors over the matchings and the sets of the other blocks.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations

section Extension

variable {V K : Type*} [DecidableEq V]

open Classical in
/-- The left factor of a factorization, extended by zero to all maps. -/
noncomputable def extT (T : Matrix {μ : V → V // IsPerfectMatching μ} K ℝ) (μ : V → V) (k : K) :
    ℝ :=
  if h : IsPerfectMatching μ then T ⟨μ, h⟩ k else 0

open Classical in
/-- The right factor of a factorization, extended by zero to all sets. -/
noncomputable def extU (U : Matrix K {S : Finset V // Odd S.card} ℝ) (k : K) (S : Finset V) : ℝ :=
  if h : Odd S.card then U k ⟨S, h⟩ else 0

omit [DecidableEq V] in
theorem extT_nonneg {T : Matrix {μ : V → V // IsPerfectMatching μ} K ℝ} (hT : ∀ μ k, 0 ≤ T μ k)
    (μ : V → V) (k : K) : 0 ≤ extT T μ k := by
  unfold extT
  split_ifs
  · exact hT _ _
  · exact le_rfl

omit [DecidableEq V] in
theorem extU_nonneg {U : Matrix K {S : Finset V // Odd S.card} ℝ} (hU : ∀ k S, 0 ≤ U k S) (k : K)
    (S : Finset V) : 0 ≤ extU U k S := by
  unfold extU
  split_ifs
  · exact hU _ _
  · exact le_rfl

omit [DecidableEq V] in
theorem extT_apply (T : Matrix {μ : V → V // IsPerfectMatching μ} K ℝ) {μ : V → V}
    (hμ : IsPerfectMatching μ) (k : K) : extT T μ k = T ⟨μ, hμ⟩ k := by
  unfold extT
  split_ifs
  rfl

omit [DecidableEq V] in
theorem extU_apply (U : Matrix K {S : Finset V // Odd S.card} ℝ) (k : K) {S : Finset V}
    (hS : Odd S.card) : extU U k S = U k ⟨S, hS⟩ := by
  unfold extU
  split_ifs
  rfl

variable [Fintype K]

theorem sum_extT_mul_extU {ε : ℝ} {T : Matrix {μ : V → V // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset V // Odd S.card} ℝ}
    (hf : IsNonnegFactorization (matchingSlack V ε) T U) {μ : V → V} (hμ : IsPerfectMatching μ)
    {S : Finset V} (hS : Odd S.card) :
    ∑ k, extT T μ k * extU U k S = ((crossing μ S : ℝ) - 1 + ε) / 2 := by
  have e1 : ∀ k, extT T μ k = T ⟨μ, hμ⟩ k := fun k => by
    unfold extT
    split_ifs
    rfl
  have e2 : ∀ k, extU U k S = U k ⟨S, hS⟩ := fun k => by
    unfold extU
    split_ifs
    rfl
  simp only [e1, e2]
  exact (hf.2.2 ⟨μ, hμ⟩ ⟨S, hS⟩).symm

end Extension

/-- A sum over the tuples with a fixed coordinate does not depend on the value of the coordinate
if the summand does not. -/
theorem sum_ite_coord {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (i : ι) (x x' : A) (G : (ι → A) → ℝ)
    (hG : ∀ t t₂ : ι → A, (∀ j, j ≠ i → t j = t₂ j) → G t = G t₂) :
    ∑ t : ι → A, (if t i = x then G t else 0) = ∑ t : ι → A, if t i = x' then G t else 0 := by
  let e : (ι → A) ≃ (ι → A) :=
    { toFun := fun t => Function.update t i (Equiv.swap x x' (t i))
      invFun := fun t => Function.update t i (Equiv.swap x x' (t i))
      left_inv := fun t => by simp
      right_inv := fun t => by simp }
  refine Fintype.sum_equiv e _ _ fun t => ?_
  have h1 : (e t) i = Equiv.swap x x' (t i) := by simp [e]
  have h2 : G (e t) = G t := hG _ _ fun j hj => by simp [e, Function.update_of_ne hj]
  have h3 : Equiv.swap x x' (t i) = x' ↔ t i = x := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  rw [h1, h2]
  simp only [h3]

/-- Twice a sum over all coins is the sum over all coins of the two values with the coin `i`
set to `false` and to `true`. -/
theorem two_mul_sum_coins {m : ℕ} (i : Fin m) (H : (Fin m → Bool) → ℝ) :
    2 * ∑ N, H N = ∑ N, (H (Function.update N i false) + H (Function.update N i true)) := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun N => Function.update N i (!N i)
      invFun := fun N => Function.update N i (!N i)
      left_inv := fun N => by simp
      right_inv := fun N => by simp }
  have h1 : ∑ N, H (e N) = ∑ N, H N := Equiv.sum_comp e H
  have h2 : ∀ N, H N + H (e N) =
      H (Function.update N i false) + H (Function.update N i true) := by
    intro N
    cases h : N i
    · have e1 : Function.update N i false = N := by rw [← h]; exact Function.update_eq_self i N
      have e2 : e N = Function.update N i true := by simp [e, h]
      rw [e1, e2]
    · have e1 : Function.update N i true = N := by rw [← h]; exact Function.update_eq_self i N
      have e2 : e N = Function.update N i false := by simp [e, h]
      rw [e1, e2, add_comm]
  rw [two_mul]
  nth_rewrite 2 [← h1]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun N _ => h2 N

section Coins

variable {q : ℕ}

/-- The weight of a matching of a block: if the coin shows `1`, the matching keeps the sides. -/
def coinM (n : Bool) (x : BMatch q) : ℝ := if n then (if SidePres x.1 then 1 else 0) else 1

/-- The weight of the choice whether a block belongs to the set: if the coin shows `0`, it does
not. -/
def coinU (n y : Bool) : ℝ := if n then 1 else (if y then 0 else 1)

theorem coinM_nonneg (n : Bool) (x : BMatch q) : 0 ≤ coinM n x := by
  unfold coinM
  split_ifs <;> norm_num

theorem coinU_nonneg (n y : Bool) : 0 ≤ coinU n y := by
  unfold coinU
  split_ifs <;> norm_num

/-- A pair of positive weight whose block belongs to the set has a matching that keeps the
sides. -/
theorem sidePres_of_coin {n : Bool} {x : BMatch q} (h : coinM n x * coinU n true ≠ 0) :
    SidePres x.1 := by
  cases n
  · simp [coinU] at h
  · by_contra hx
    simp [coinM, hx] at h

/-- The mass of the pairs of a block for a value of the coin. -/
def coinMass (q : ℕ) (n : Bool) : ℝ := (∑ x : BMatch q, coinM n x) * ∑ y, coinU n y

theorem coinMass_false : coinMass q false = Fintype.card (BMatch q) := by
  simp [coinMass, coinM, coinU]

theorem coinMass_true : coinMass q true = 2 * (sideMatchings q).card := by
  have h1 : ∑ x : BMatch q, coinM true x = (sideMatchings q).card := by
    simp only [coinM, ↓reduceIte, sideMatchings]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [coinMass, h1]
  simp [coinU]
  ring

/-- The matching `F` of a block. -/
def vertB (q : ℕ) : BMatch q := ⟨vertM, isPerfectMatching_vertM⟩

theorem coinMass_pos (hq : Even q) (n : Bool) : 0 < coinMass q n := by
  cases n
  · rw [coinMass_false]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨vertB q⟩)
  · rw [coinMass_true]
    have := Finset.card_pos.mpr (sideMatchings_nonempty hq)
    positivity

end Coins

section Factors

variable {m q : ℕ} {K : Type*}

/-- The left factor on the tuples of matchings of the blocks, in a frame. -/
noncomputable def gA (T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ) :
    Equiv.Perm (Pos m q) × (Fin m → Bool) → (Fin m → BMatch q) → K → ℝ :=
  fun z t k => extT T (pull z.1 (asm fun j => (t j).1)) k

/-- The right factor on the choices of blocks, in a frame. -/
noncomputable def gB (U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ) :
    Equiv.Perm (Pos m q) × (Fin m → Bool) → K → (Fin m → Bool) → ℝ :=
  fun z k t' => extU U k (pullSet z.1 (colC t'))

/-- The left factor of the local case of the block `i`: the sum of the left factor over the
matchings of the other blocks. -/
noncomputable def locA (T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ)
    (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m) :
    (LPos q × Bool → LPos q × Bool) → K → ℝ :=
  fun μ k => ∑ t : Fin m → BMatch q, if t i = vertB q then
    (∏ j ∈ univ.erase i, coinM (N j) (t j)) * extT T (pull σ (asmLoc i μ fun j => (t j).1)) k
    else 0

/-- The right factor of the local case of the block `i`: the sum of the right factor over the
choices of the other blocks. -/
noncomputable def locB (U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ)
    (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m) : K → Finset (LPos q) → ℝ :=
  fun k u => ∑ t' : Fin m → Bool, if t' i = false then
    (∏ j ∈ univ.erase i, coinU (N j) (t' j)) * extU U k (pullSet σ (colLoc i u t')) else 0

/-- The mass of the other blocks. -/
noncomputable def locκ (q : ℕ) (N : Fin m → Bool) (i : Fin m) : ℝ :=
  (∑ t : Fin m → BMatch q, if t i = vertB q then ∏ j ∈ univ.erase i, coinM (N j) (t j) else 0) *
    ∑ t' : Fin m → Bool, if t' i = false then ∏ j ∈ univ.erase i, coinU (N j) (t' j) else 0

theorem locA_nonneg {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    (hT : ∀ μ k, 0 ≤ T μ k) (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m)
    (μ : LPos q × Bool → LPos q × Bool) (k : K) : 0 ≤ locA T σ N i μ k := by
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun j _ => coinM_nonneg _ _) (extT_nonneg hT _ _)
  · exact le_rfl

theorem locB_nonneg {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hU : ∀ k S, 0 ≤ U k S) (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m) (k : K)
    (u : Finset (LPos q)) : 0 ≤ locB U σ N i k u := by
  refine Finset.sum_nonneg fun t' _ => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun j _ => coinU_nonneg _ _) (extU_nonneg hU _ _)
  · exact le_rfl

/-- The local factors do not depend on the coin of their block. -/
theorem locA_update (T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ)
    (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m) (n : Bool) :
    locA T σ (Function.update N i n) i = locA T σ N i := by
  funext μ k
  unfold locA
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : ∏ j ∈ univ.erase i, coinM (Function.update N i n j) (t j) =
      ∏ j ∈ univ.erase i, coinM (N j) (t j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e]

theorem locB_update (U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ)
    (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m) (n : Bool) :
    locB U σ (Function.update N i n) i = locB U σ N i := by
  funext k u
  unfold locB
  refine Finset.sum_congr rfl fun t' _ => ?_
  have e : ∏ j ∈ univ.erase i, coinU (Function.update N i n j) (t' j) =
      ∏ j ∈ univ.erase i, coinU (N j) (t' j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e]

/-- The mass of the other blocks is positive. -/
theorem locκ_pos (hq : Even q) (N : Fin m → Bool) (i : Fin m) : 0 < locκ q N i := by
  obtain ⟨x₁, hx₁⟩ := sideMatchings_nonempty hq
  have hside : SidePres x₁.1 := (mem_filter.mp hx₁).2
  have h1 : (1 : ℝ) ≤ ∑ t : Fin m → BMatch q,
      if t i = vertB q then ∏ j ∈ univ.erase i, coinM (N j) (t j) else 0 := by
    have h := Finset.single_le_sum (f := fun t : Fin m → BMatch q =>
      if t i = vertB q then ∏ j ∈ univ.erase i, coinM (N j) (t j) else 0)
      (fun t _ => by
        split_ifs
        · exact Finset.prod_nonneg fun j _ => coinM_nonneg _ _
        · exact le_rfl) (Finset.mem_univ (Function.update (fun _ => x₁) i (vertB q)))
    refine le_trans (le_of_eq ?_) h
    simp only [Function.update_self, ↓reduceIte]
    symm
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    cases N j <;> simp [coinM, hside]
  have h2 : (1 : ℝ) ≤ ∑ t' : Fin m → Bool,
      if t' i = false then ∏ j ∈ univ.erase i, coinU (N j) (t' j) else 0 := by
    have h := Finset.single_le_sum (f := fun t' : Fin m → Bool =>
      if t' i = false then ∏ j ∈ univ.erase i, coinU (N j) (t' j) else 0)
      (fun t' _ => by
        split_ifs
        · exact Finset.prod_nonneg fun j _ => coinU_nonneg _ _
        · exact le_rfl) (Finset.mem_univ fun _ => false)
    refine le_trans (le_of_eq ?_) h
    simp only [↓reduceIte]
    symm
    refine Finset.prod_eq_one fun j _ => ?_
    cases N j <;> simp [coinU]
  unfold locκ
  positivity

variable [Fintype K]

/-- **Crossing edges of the assembled pairs.** For matchings and choices of positive weight on
the blocks other than `i`, the entry of the slack matrix depends only on the local case. -/
theorem sum_ext_asmLoc {ε : ℝ}
    {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hf : IsNonnegFactorization (matchingSlack (Pos m q × Bool) ε) T U) (hq : Even q)
    (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m)
    {μ : LPos q × Bool → LPos q × Bool} (hμ : IsPerfectMatching μ) {u : Finset (LPos q)}
    (hu : Odd u.card) (t : Fin m → BMatch q) (t' : Fin m → Bool)
    (h0 : (∏ j ∈ univ.erase i, coinM (N j) (t j)) * (∏ j ∈ univ.erase i, coinU (N j) (t' j)) ≠ 0) :
    ∑ k, extT T (pull σ (asmLoc i μ fun j => (t j).1)) k * extU U k (pullSet σ (colLoc i u t')) =
      ((crossing μ (u ×ˢ ({false} : Finset Bool)) : ℝ) - 1 + ε) / 2 := by
  have hc : ∀ j, j ≠ i → t' j = true → SidePres (t j).1 := by
    intro j hj hj'
    have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h0) j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h0) j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    rw [hj'] at h2
    exact sidePres_of_coin (mul_ne_zero h1 h2)
  have hM : IsPerfectMatching (pull σ (asmLoc i μ fun j => (t j).1)) :=
    isPerfectMatching_pull (isPerfectMatching_asmLoc hμ fun j _ => (t j).2) σ
  have hS : Odd (pullSet σ (colLoc i u t')).card := by
    rw [card_pullSet]
    exact odd_card_colLoc hq i hu t'
  rw [sum_extT_mul_extU hf hM hS, crossing_pull, crossing_asmLoc i μ _ u t' hc]

/-- **The local factors factor the local slack matrix.** -/
theorem sum_locA_mul_locB {ε : ℝ}
    {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hf : IsNonnegFactorization (matchingSlack (Pos m q × Bool) ε) T U) (hq : Even q)
    (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool) (i : Fin m)
    {μ : LPos q × Bool → LPos q × Bool} (hμ : IsPerfectMatching μ) {u : Finset (LPos q)}
    (hu : Odd u.card) :
    ∑ k, locA T σ N i μ k * locB U σ N i k u =
      locκ q N i / 2 * ((crossing μ (u ×ˢ ({false} : Finset Bool)) : ℝ) - 1 + ε) := by
  unfold locA locB locκ
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ (t : Fin m → BMatch q), ∑ k, ∑ t' : Fin m → Bool,
      (if t i = vertB q then (∏ j ∈ univ.erase i, coinM (N j) (t j)) *
        extT T (pull σ (asmLoc i μ fun j => (t j).1)) k else 0) *
      (if t' i = false then (∏ j ∈ univ.erase i, coinU (N j) (t' j)) *
        extU U k (pullSet σ (colLoc i u t')) else 0) =
      ∑ t' : Fin m → Bool,
        (if t i = vertB q then ∏ j ∈ univ.erase i, coinM (N j) (t j) else 0) *
        (if t' i = false then ∏ j ∈ univ.erase i, coinU (N j) (t' j) else 0) *
        (((crossing μ (u ×ˢ ({false} : Finset Bool)) : ℝ) - 1 + ε) / 2) := by
    intro t
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    by_cases h1 : t i = vertB q
    · by_cases h2 : t' i = false
      · simp only [h1, h2, ↓reduceIte]
        by_cases h0 : (∏ j ∈ univ.erase i, coinM (N j) (t j)) *
            (∏ j ∈ univ.erase i, coinU (N j) (t' j)) = 0
        · rw [h0, zero_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          have : (∏ j ∈ univ.erase i, coinM (N j) (t j)) *
              extT T (pull σ (asmLoc i μ fun j => (t j).1)) k *
              ((∏ j ∈ univ.erase i, coinU (N j) (t' j)) *
                extU U k (pullSet σ (colLoc i u t'))) =
              (∏ j ∈ univ.erase i, coinM (N j) (t j)) *
                (∏ j ∈ univ.erase i, coinU (N j) (t' j)) *
              (extT T (pull σ (asmLoc i μ fun j => (t j).1)) k *
                extU U k (pullSet σ (colLoc i u t'))) := by ring
          rw [this, h0, zero_mul]
        · rw [← sum_ext_asmLoc hf hq σ N i hμ hu t t' h0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      · simp [h2]
    · simp [h1]
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t' _ => ?_
  ring

/-- **The canonical pairs.** For matchings and choices of positive weight, the entry of the slack
matrix is `(2 + ε) / 2`: exactly the three edges of the root cross. -/
theorem sum_gA_mul_gB {ε : ℝ}
    {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hf : IsNonnegFactorization (matchingSlack (Pos m q × Bool) ε) T U) (hq : Even q)
    (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) (t : Fin m → BMatch q) (t' : Fin m → Bool)
    (i₀ : Fin m) (h0 : (∏ i, coinM (z.2 i) (t i)) * (∏ i, coinU (z.2 i) (t' i)) ≠ 0) :
    ∑ k, gA T z t k * gB U z k t' = (2 + ε) / 2 := by
  obtain ⟨σ, N⟩ := z
  have h1 : ∀ j, coinM (N j) (t j) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h0) j (Finset.mem_univ j)
  have h2 : ∀ j, coinU (N j) (t' j) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h0) j (Finset.mem_univ j)
  have h0' : (∏ j ∈ univ.erase i₀, coinM (N j) (t j)) *
      (∏ j ∈ univ.erase i₀, coinU (N j) (t' j)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => h1 j)
      (Finset.prod_ne_zero_iff.mpr fun j _ => h2 j)
  have hasm : asm (fun j => (t j).1) = asmLoc i₀ (hroot (t i₀).1) fun j => (t j).1 :=
    asm_eq_asmLoc i₀ _
  have hcr : crossing (hroot (t i₀).1) (uOf q (t' i₀) ×ˢ ({false} : Finset Bool)) = 3 := by
    cases h : t' i₀
    · simp only [uOf, Bool.false_eq_true, ↓reduceIte]
      exact crossing_hroot_root _
    · simp only [uOf, ↓reduceIte]
      refine crossing_hroot_univ (sidePres_of_coin (n := N i₀) ?_)
      have h3 := h2 i₀
      rw [h] at h3
      exact mul_ne_zero (h1 i₀) h3
  change ∑ k, extT T (pull σ (asm fun j => (t j).1)) k * extU U k (pullSet σ (colC t')) = _
  rw [hasm, colC_eq_colLoc i₀, sum_ext_asmLoc hf hq σ N i₀ (isPerfectMatching_hroot (t i₀).2)
    (odd_card_uOf hq _) t t' h0', hcr]
  push_cast
  ring

omit [Fintype K] in
/-- **The weights of a block in a frame of the block.** Changing the frame of all positions by a
frame of the block `i` changes the weights of the block to those of the local factors at the
matchings and sets of the frame. -/
theorem blockMarginal_frame
    (T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ)
    (U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ) (σ : Equiv.Perm (Pos m q))
    (N : Fin m → Bool) (i : Fin m) (τ : Equiv.Perm (LPos q)) (x : BMatch q) (y : Bool) (k : K) :
    blockMarginal (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
        (fun z j y => coinU (z.2 j) y) (gA T) (gB U) i (lift i τ * σ, N) ((x, y), k) =
      coinM (N i) x * locA T σ N i (pull τ (hroot x.1)) k *
        (coinU (N i) y * locB U σ N i k ((uOf q y).map τ.symm.toEmbedding)) := by
  have h1 : (∑ t : Fin m → BMatch q, if t i = x then (∏ j, coinM (N j) (t j)) *
      extT T (pull (lift i τ * σ) (asm fun j => (t j).1)) k else 0) =
      coinM (N i) x * locA T σ N i (pull τ (hroot x.1)) k := by
    have e : ∀ t : Fin m → BMatch q, (if t i = x then (∏ j, coinM (N j) (t j)) *
        extT T (pull (lift i τ * σ) (asm fun j => (t j).1)) k else 0) =
        coinM (N i) x * (if t i = x then (∏ j ∈ univ.erase i, coinM (N j) (t j)) *
          extT T (pull σ (asmLoc i (pull τ (hroot x.1)) fun j => (t j).1)) k else 0) := by
      intro t
      by_cases ht : t i = x
      · have hprod : ∏ j, coinM (N j) (t j) =
            coinM (N i) (t i) * ∏ j ∈ univ.erase i, coinM (N j) (t j) :=
          (Finset.mul_prod_erase univ (fun j => coinM (N j) (t j)) (Finset.mem_univ i)).symm
        have hasm : asm (fun j => (t j).1) = asmLoc i (hroot (t i).1) fun j => (t j).1 :=
          asm_eq_asmLoc i _
        subst ht
        simp only [↓reduceIte]
        rw [hprod, hasm, pull_mul, pull_lift_asmLoc, mul_assoc]
      · simp only [ht, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.mul_sum]
    congr 1
    exact sum_ite_coord i x (vertB q) (fun t : Fin m → BMatch q =>
      (∏ j ∈ univ.erase i, coinM (N j) (t j)) *
        extT T (pull σ (asmLoc i (pull τ (hroot x.1)) fun j => (t j).1)) k) fun t t₂ h => by
      have e1 : ∏ j ∈ univ.erase i, coinM (N j) (t j) = ∏ j ∈ univ.erase i, coinM (N j) (t₂ j) :=
        Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]
      have e2 : asmLoc i (pull τ (hroot x.1)) (fun j => (t j).1) =
          asmLoc i (pull τ (hroot x.1)) fun j => (t₂ j).1 :=
        asmLoc_congr i _ fun j hj => by rw [h j hj]
      simp only [e1, e2]
  have h2 : (∑ t' : Fin m → Bool, if t' i = y then (∏ j, coinU (N j) (t' j)) *
      extU U k (pullSet (lift i τ * σ) (colC t')) else 0) =
      coinU (N i) y * locB U σ N i k ((uOf q y).map τ.symm.toEmbedding) := by
    have e : ∀ t' : Fin m → Bool, (if t' i = y then (∏ j, coinU (N j) (t' j)) *
        extU U k (pullSet (lift i τ * σ) (colC t')) else 0) =
        coinU (N i) y * (if t' i = y then (∏ j ∈ univ.erase i, coinU (N j) (t' j)) *
          extU U k (pullSet σ (colLoc i ((uOf q y).map τ.symm.toEmbedding) t')) else 0) := by
      intro t'
      by_cases ht : t' i = y
      · have hprod : ∏ j, coinU (N j) (t' j) =
            coinU (N i) (t' i) * ∏ j ∈ univ.erase i, coinU (N j) (t' j) :=
          (Finset.mul_prod_erase univ (fun j => coinU (N j) (t' j)) (Finset.mem_univ i)).symm
        subst ht
        simp only [↓reduceIte]
        rw [hprod, pullSet_mul, colC_eq_colLoc i, pullSet_lift_colLoc, mul_assoc]
      · simp only [ht, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun t' _ => e t', ← Finset.mul_sum]
    congr 1
    exact sum_ite_coord i y false (fun t' : Fin m → Bool =>
      (∏ j ∈ univ.erase i, coinU (N j) (t' j)) *
        extU U k (pullSet σ (colLoc i ((uOf q y).map τ.symm.toEmbedding) t'))) fun t' t₂ h => by
      have e1 : ∏ j ∈ univ.erase i, coinU (N j) (t' j) = ∏ j ∈ univ.erase i, coinU (N j) (t₂ j) :=
        Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]
      have e2 : colLoc i ((uOf q y).map τ.symm.toEmbedding) t' =
          colLoc i ((uOf q y).map τ.symm.toEmbedding) t₂ := colLoc_congr i _ h
      simp only [e1, e2]
  change (∑ t : Fin m → BMatch q, if t i = x then (∏ j, coinM (N j) (t j)) *
      extT T (pull (lift i τ * σ) (asm fun j => (t j).1)) k else 0) *
    (∑ t' : Fin m → Bool, if t' i = y then (∏ j, coinU (N j) (t' j)) *
      extU U k (pullSet (lift i τ * σ) (colC t')) else 0) = _
  rw [h1, h2]

end Factors

section Canonical

variable {m q : ℕ} {K : Type*} [Fintype K]

theorem prod_coinMass_update (N : Fin m → Bool) (i : Fin m) (n : Bool) :
    ∏ j, coinMass q (Function.update N i n j) =
      coinMass q n * ∏ j ∈ univ.erase i, coinMass q (N j) := by
  rw [← Finset.mul_prod_erase univ (fun j => coinMass q (Function.update N i n j))
    (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Averaging over the frames of a block.** For fixed coins of the other blocks, the mutual
information of the block `i` and the seed, summed over all frames with the weights of the two
values of the coin of the block, is at least a positive multiple of the number of frames. -/
theorem sum_frames_ge (hq : Even q) (hq3 : 3 ≤ q) {ε δ θ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hkey : (1 + δ) ^ 2 * (((q : ℝ) + 1) * ((q : ℝ) + 2 + ε) + 3 * ε * (q + 3).choose 3) ≤
      (1 - δ) ^ 2 * ((2 + ε - θ) * (q + 3).choose 3))
    {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hf : IsNonnegFactorization (matchingSlack (Pos m q × Bool) ε) T U) (N : Fin m → Bool)
    (i : Fin m) :
    Fintype.card (Equiv.Perm (Pos m q)) *
        (δ ^ 2 * (sideMatchings q).card * θ / (18 * Fintype.card (BMatch q) * (2 + ε))) ≤
      ∑ σ : Equiv.Perm (Pos m q),
        (Fintype.card (BMatch q) * weightInfo (blockMarginal
            (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
            (fun z j y => coinU (z.2 j) y) (gA T) (gB U) i (σ, Function.update N i false)) +
          2 * (sideMatchings q).card * weightInfo (blockMarginal
            (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
            (fun z j y => coinU (z.2 j) y) (gA T) (gB U) i (σ, Function.update N i true))) := by
  classical
  choose! τ hτ using fun (s : Finset (LPos q)) (hs : s.card = 3) => exists_frame s hs
  set Q : Equiv.Perm (Pos m q) → ℝ := fun σ =>
    Fintype.card (BMatch q) * weightInfo (blockMarginal
        (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
        (fun z j y => coinU (z.2 j) y) (gA T) (gB U) i (σ, Function.update N i false)) +
      2 * (sideMatchings q).card * weightInfo (blockMarginal
        (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
        (fun z j y => coinU (z.2 j) y) (gA T) (gB U) i (σ, Function.update N i true)) with hQ
  set Cloc := δ ^ 2 * (sideMatchings q).card * θ / (18 * Fintype.card (BMatch q) * (2 + ε))
    with hCloc
  -- the sum over the frames is invariant under the frames of the block
  have htrans : ∀ s, ∑ σ, Q (lift i (τ s) * σ) = ∑ σ, Q σ := fun s =>
    Equiv.sum_comp (Equiv.mulLeft (lift i (τ s))) Q
  -- the local case, for every frame
  have hloc : ∀ σ, Cloc * (q + 3).choose 3 ≤
      ∑ s ∈ powersetCard 3 (univ : Finset (LPos q)), Q (lift i (τ s) * σ) := by
    intro σ
    have h := local_matching_bound hq hq3 (locA T σ N i) (locB U σ N i)
      (locA_nonneg hf.1 σ N i) (locB_nonneg hf.2.1 σ N i) (κ := locκ q N i / 2) (θ := θ)
      (half_pos (locκ_pos hq N i)) hε hδ0 hδ1
      (fun μ u hμ hu => sum_locA_mul_locB hf hq σ N i hμ hu) τ hτ hkey
    refine le_trans h (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
    have e0 : blockMarginal
        (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
        (fun z j y => coinU (z.2 j) y) (gA T) (gB U) i
        (lift i (τ s) * σ, Function.update N i false) =
        weightZero (localα (locA T σ N i) τ) (localβ (locB U σ N i) τ) s := by
      funext ⟨⟨x, y⟩, k⟩
      rw [blockMarginal_frame T U σ (Function.update N i false) i (τ s) x y k, locA_update,
        locB_update, Function.update_self]
      cases y <;> simp [weightZero, localα, localβ, coinM, coinU, uOf]
    have e1 : blockMarginal
        (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
        (fun z j y => coinU (z.2 j) y) (gA T) (gB U) i
        (lift i (τ s) * σ, Function.update N i true) =
        weightOne (sideMatchings q) (localα (locA T σ N i) τ) (localβ (locB U σ N i) τ)
          (fun k => locB U σ N i k univ) s := by
      funext ⟨⟨x, y⟩, k⟩
      rw [blockMarginal_frame T U σ (Function.update N i true) i (τ s) x y k, locA_update,
        locB_update, Function.update_self]
      by_cases hx : SidePres x.1 <;> cases y <;>
        simp [weightOne, localα, localβ, coinM, coinU, uOf, sideMatchings, hx]
    simp only [hQ]
    rw [e0, e1]
  have h1 : ((q + 3).choose 3 : ℝ) * ∑ σ, Q σ =
      ∑ σ, ∑ s ∈ powersetCard 3 (univ : Finset (LPos q)), Q (lift i (τ s) * σ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ => htrans s, Finset.sum_const,
      card_powersetCard, nsmul_eq_mul]
    simp
  have h2 : (Fintype.card (Equiv.Perm (Pos m q)) : ℝ) * (Cloc * (q + 3).choose 3) ≤
      ((q + 3).choose 3 : ℝ) * ∑ σ, Q σ := by
    rw [h1]
    calc (Fintype.card (Equiv.Perm (Pos m q)) : ℝ) * (Cloc * (q + 3).choose 3)
        = ∑ _σ : Equiv.Perm (Pos m q), Cloc * (q + 3).choose 3 := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun σ _ => hloc σ
  have hch : (0 : ℝ) < (q + 3).choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : ((q + 3).choose 3 : ℝ) * (Fintype.card (Equiv.Perm (Pos m q)) * Cloc) ≤
      ((q + 3).choose 3 : ℝ) * ∑ σ, Q σ := by
    refine le_trans (le_of_eq ?_) h2
    ring
  exact le_of_mul_le_mul_left h3 hch

/-- The distribution of the frame, the coins, the seed and the pairs of the blocks that a
factorization defines. -/
noncomputable def frameLaw
    (T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ)
    (U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ) :
    (Equiv.Perm (Pos m q) × (Fin m → Bool)) × K × (Fin m → BMatch q × Bool) → ℝ :=
  blockLaw (fun (z : Equiv.Perm (Pos m q) × (Fin m → Bool)) j x => coinM (z.2 j) x)
    (fun z j y => coinU (z.2 j) y) (gA T) (gB U)

/-- **The information of the seed in the canonical instance.** For a nonnegative factorization
of the slack matrix of the canonical instance with `m ≥ 1` blocks, the information that the seed
has about the pairs of the blocks, given the frame and the coins, is at least `c m`, for a
positive constant `c` that depends only on the size of the blocks and on `ε`. -/
theorem canonical_info_bound (hq : Even q) (hq3 : 3 ≤ q) (hm : 0 < m) {ε δ θ : ℝ} (hε : 0 ≤ ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hkey : (1 + δ) ^ 2 * (((q : ℝ) + 1) * ((q : ℝ) + 2 + ε) + 3 * ε * (q + 3).choose 3) ≤
      (1 - δ) ^ 2 * ((2 + ε - θ) * (q + 3).choose 3))
    {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hf : IsNonnegFactorization (matchingSlack (Pos m q × Bool) ε) T U) :
    IsDistribution (frameLaw T U) ∧
      m * (δ ^ 2 * (sideMatchings q).card * θ / (18 * Fintype.card (BMatch q) * (2 + ε)) /
          (Fintype.card (BMatch q) + 2 * (sideMatchings q).card)) ≤
        condMutualInfo (frameLaw T U) (fun ω => ω.2.2) (fun ω => ω.2.1) fun ω => ω.1 := by
  classical
  have i₀ : Fin m := ⟨0, hm⟩
  set r : ℝ := ((Fintype.card (BMatch q) : ℕ) : ℝ) with hr
  set r₁ : ℝ := (((sideMatchings q).card : ℕ) : ℝ) with hr₁
  have hr0 : 0 < r := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨vertB q⟩)
  have hr₁0 : 0 < r₁ := Nat.cast_pos.mpr (Finset.card_pos.mpr (sideMatchings_nonempty hq))
  set Cloc := δ ^ 2 * r₁ * θ / (18 * r * (2 + ε)) with hCloc
  set gf : Equiv.Perm (Pos m q) × (Fin m → Bool) → Fin m → BMatch q → ℝ :=
    fun z j x => coinM (z.2 j) x with hgf
  set gg : Equiv.Perm (Pos m q) × (Fin m → Bool) → Fin m → Bool → ℝ :=
    fun z j y => coinU (z.2 j) y with hgg
  obtain ⟨hdist, hagl⟩ := sum_blockInfo_le_info gf gg (gA T) (gB U) (lam := (2 + ε) / 2)
    (fun z i x => coinM_nonneg _ _) (fun z i y => coinU_nonneg _ _)
    (fun z t k => extT_nonneg hf.1 _ _) (fun z k t' => extU_nonneg hf.2.1 _ _) (by positivity)
    (fun z t t' h0 => sum_gA_mul_gB hf hq z t t' i₀ h0) (fun z j => coinMass_pos hq (z.2 j))
  have hmass : ∀ (σ : Equiv.Perm (Pos m q)) (N : Fin m → Bool),
      blockMass gf gg (σ, N) = ∏ j, coinMass q (N j) := fun σ N => rfl
  set G : ℝ := ((Fintype.card (Equiv.Perm (Pos m q)) : ℕ) : ℝ) with hG
  have hG0 : 0 < G := Nat.cast_pos.mpr Fintype.card_pos
  set DN : ℝ := ∑ N : Fin m → Bool, ∏ j, coinMass q (N j) with hDN
  have hDN0 : 0 < DN :=
    Finset.sum_pos (fun N _ => Finset.prod_pos fun j _ => coinMass_pos hq (N j))
      Finset.univ_nonempty
  have htotal : ∑ z, blockMass gf gg z = G * DN := by
    rw [Fintype.sum_prod_type]
    simp_rw [hmass]
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]
  -- one block
  have hblock : ∀ i : Fin m, G * DN * (Cloc / (r + 2 * r₁)) ≤
      ∑ z, blockMass gf gg z * weightInfo (blockMarginal gf gg (gA T) (gB U) i z) := by
    intro i
    set E : ℝ := ∑ N : Fin m → Bool, ∏ j ∈ univ.erase i, coinMass q (N j) with hE
    -- the mass of all coins in terms of the coins of the other blocks
    have hDE : 2 * DN = (r + 2 * r₁) * E := by
      rw [hDN, two_mul_sum_coins i fun N => ∏ j, coinMass q (N j), hE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [prod_coinMass_update, prod_coinMass_update, coinMass_false, coinMass_true]
      ring
    have hswap : ∑ z, blockMass gf gg z * weightInfo (blockMarginal gf gg (gA T) (gB U) i z) =
        ∑ N : Fin m → Bool, ∑ σ : Equiv.Perm (Pos m q), (∏ j, coinMass q (N j)) *
          weightInfo (blockMarginal gf gg (gA T) (gB U) i (σ, N)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have h2 : G * Cloc * E ≤ 2 * ∑ N : Fin m → Bool, ∑ σ : Equiv.Perm (Pos m q),
        (∏ j, coinMass q (N j)) * weightInfo (blockMarginal gf gg (gA T) (gB U) i (σ, N)) := by
      rw [two_mul_sum_coins i fun N => ∑ σ : Equiv.Perm (Pos m q), (∏ j, coinMass q (N j)) *
        weightInfo (blockMarginal gf gg (gA T) (gB U) i (σ, N)), hE, Finset.mul_sum]
      refine Finset.sum_le_sum fun N _ => ?_
      have h3 := sum_frames_ge hq hq3 hε hδ0 hδ1 hkey hf N i
      have h4 : 0 ≤ ∏ j ∈ univ.erase i, coinMass q (N j) :=
        Finset.prod_nonneg fun j _ => (coinMass_pos hq (N j)).le
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      refine le_trans (le_of_eq ?_) (le_trans h5 (le_of_eq ?_))
      · ring
      · rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [prod_coinMass_update, prod_coinMass_update, coinMass_false, coinMass_true]
        ring
    rw [hswap]
    have hpos : 0 < r + 2 * r₁ := by positivity
    have h6 : DN = (r + 2 * r₁) * E / 2 := by linarith
    have h8 : G * DN * (Cloc / (r + 2 * r₁)) = G * Cloc * E / 2 := by
      rw [h6]
      field_simp
    rw [h8]
    linarith
  have hsum : (m : ℝ) * (G * DN * (Cloc / (r + 2 * r₁))) ≤
      ∑ i : Fin m, ∑ z, blockMass gf gg z * weightInfo (blockMarginal gf gg (gA T) (gB U) i z) := by
    calc (m : ℝ) * (G * DN * (Cloc / (r + 2 * r₁)))
        = ∑ _i : Fin m, G * DN * (Cloc / (r + 2 * r₁)) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hblock i
  have hfin := hsum.trans hagl
  rw [htotal] at hfin
  have hGD : 0 < G * DN := mul_pos hG0 hDN0
  have h7 : G * DN * ((m : ℝ) * (Cloc / (r + 2 * r₁))) ≤ G * DN *
      condMutualInfo (blockLaw gf gg (gA T) (gB U)) (fun ω => ω.2.2) (fun ω => ω.2.1)
        fun ω => ω.1 := by
    refine le_trans (le_of_eq ?_) hfin
    ring
  exact ⟨hdist, le_of_mul_le_mul_left h7 hGD⟩

/-- **The canonical instance.** A nonnegative factorization of the slack matrix of the canonical
instance with `m` blocks has at least `exp (c m)` terms, for a positive constant `c` that depends
only on the size of the blocks and on `ε`. -/
theorem canonical_bound (hq : Even q) (hq3 : 3 ≤ q) {ε δ θ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hkey : (1 + δ) ^ 2 * (((q : ℝ) + 1) * ((q : ℝ) + 2 + ε) + 3 * ε * (q + 3).choose 3) ≤
      (1 - δ) ^ 2 * ((2 + ε - θ) * (q + 3).choose 3))
    {T : Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} K ℝ}
    {U : Matrix K {S : Finset (Pos m q × Bool) // Odd S.card} ℝ}
    (hf : IsNonnegFactorization (matchingSlack (Pos m q × Bool) ε) T U) :
    m * (δ ^ 2 * (sideMatchings q).card * θ / (18 * Fintype.card (BMatch q) * (2 + ε)) /
        (Fintype.card (BMatch q) + 2 * (sideMatchings q).card)) ≤
      Real.log (Fintype.card K) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, zero_mul]
    exact Real.log_natCast_nonneg _
  obtain ⟨hP, h⟩ := canonical_info_bound hq hq3 hm hε hδ0 hδ1 hkey hf
  refine h.trans ?_
  rw [condMutualInfo_comm hP.1]
  exact condMutualInfo_le_log_card hP _ _ _

end Canonical

end Lemmata.MatchingSchemes

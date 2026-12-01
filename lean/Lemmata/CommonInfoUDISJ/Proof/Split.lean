module

public import Lemmata.CommonInfoUDISJ.Proof.Hellinger
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# The condition of unique disjointness, one coordinate at a time

Rows, columns and coins are 0/1 vectors indexed by a finite set `α`. The condition has weight one
at `(c, a, b)` when `a` vanishes on the heads of `c` and `b` vanishes on its tails; it is a
product over the coordinates. For a fixed coordinate `j` everything is written in terms of the
value at `j` and the restriction to the other coordinates.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

variable {α : Type*} [DecidableEq α]

/-- The 0/1 vector with value `s` at `j` and the values of `a'` elsewhere. -/
def joinAt (j : α) (s : Bool) (a' : {i // i ≠ j} → Bool) : α → Bool :=
  fun i => if h : i = j then s else a' ⟨i, h⟩

theorem joinAt_self (j : α) (s : Bool) (a' : {i // i ≠ j} → Bool) : joinAt j s a' j = s := by
  simp [joinAt]

theorem joinAt_ne (j : α) (s : Bool) (a' : {i // i ≠ j} → Bool) (i : {i // i ≠ j}) :
    joinAt j s a' i = a' i := by
  simp [joinAt, i.2]

/-- Splitting a 0/1 vector into its value at `j` and its restriction to the other
coordinates. -/
def splitAt (j : α) : (α → Bool) ≃ Bool × ({i // i ≠ j} → Bool) where
  toFun a := (a j, fun i => a i)
  invFun p := joinAt j p.1 p.2
  left_inv a := by
    funext i
    by_cases h : i = j
    · subst h
      exact joinAt_self _ _ _
    · exact joinAt_ne j _ _ ⟨i, h⟩
  right_inv p := by
    refine Prod.ext (joinAt_self _ _ _) ?_
    funext i
    exact joinAt_ne j _ _ i

theorem splitAt_symm_apply (j : α) (s : Bool) (a' : {i // i ≠ j} → Bool) :
    (splitAt j).symm (s, a') = joinAt j s a' := rfl

/-- A sum over 0/1 vectors, split at a coordinate. -/
theorem sum_split [Fintype α] (j : α) (f : (α → Bool) → ℝ) :
    ∑ a, f a = ∑ s, ∑ a' : {i // i ≠ j} → Bool, f (joinAt j s a') := by
  rw [← Equiv.sum_comp (splitAt j).symm, Fintype.sum_prod_type]
  rfl

/-- A product over the coordinates, split at a coordinate. -/
theorem prod_split [Fintype α] (j : α) (f : α → ℝ) :
    ∏ i, f i = f j * ∏ i : {i // i ≠ j}, f i := by
  rw [← Equiv.prod_comp (Equiv.optionSubtypeNe j), Fintype.prod_option]
  rfl

/-- The weight of a row bit `s` at a coordinate where the coin shows `c`: heads forces the row
bit to vanish. -/
def rowBit (c s : Bool) : ℝ :=
  if c = true ∧ s = true then 0 else 1

/-- The weight of a column bit `t` at a coordinate where the coin shows `c`: tails forces the
column bit to vanish. -/
def colBit (c t : Bool) : ℝ :=
  if c = false ∧ t = true then 0 else 1

theorem rowBit_nonneg (c s : Bool) : 0 ≤ rowBit c s := by
  unfold rowBit
  split_ifs <;> norm_num

theorem colBit_nonneg (c t : Bool) : 0 ≤ colBit c t := by
  unfold colBit
  split_ifs <;> norm_num

/-- For either coin, the two bits cannot both be one. -/
theorem rowBit_mul_colBit_true (c : Bool) : rowBit c true * colBit c true = 0 := by
  cases c <;> simp [rowBit, colBit]

/-- For either coin, two of the four pairs of bits are allowed. -/
theorem sum_rowBit_mul_colBit (c : Bool) : ∑ p : Bool × Bool, rowBit c p.1 * colBit c p.2 = 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases c <;> simp [rowBit, colBit] <;> norm_num

section Weights

variable {β : Type*} [Fintype β]

/-- The row part of the condition: the product of the weights of the row bits. -/
def rowW (c a : β → Bool) : ℝ :=
  ∏ i, rowBit (c i) (a i)

/-- The column part of the condition: the product of the weights of the column bits. -/
def colW (c b : β → Bool) : ℝ :=
  ∏ i, colBit (c i) (b i)

theorem rowW_nonneg (c a : β → Bool) : 0 ≤ rowW c a :=
  Finset.prod_nonneg fun _ _ => rowBit_nonneg _ _

theorem colW_nonneg (c b : β → Bool) : 0 ≤ colW c b :=
  Finset.prod_nonneg fun _ _ => colBit_nonneg _ _

/-- Where the condition has positive weight, the row and the column are disjoint. -/
theorem disjoint_of_weight_ne_zero {c a b : β → Bool} (h : rowW c a * colW c b ≠ 0) (i : β) :
    ¬(a i = true ∧ b i = true) := by
  rintro ⟨ha, hb⟩
  apply h
  rw [rowW, colW, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [ha, hb]
  exact rowBit_mul_colBit_true _

end Weights

variable [Fintype α]

/-- The **condition of unique disjointness** for 0/1 vectors: the weight of the coins `c`, the
row `a` and the column `b` is one if `a` vanishes on the heads of `c` and `b` on its tails, and
zero otherwise. -/
def boolCond (α : Type*) [Fintype α] : (α → Bool) → Matrix (α → Bool) (α → Bool) ℝ :=
  fun c a b => rowW c a * colW c b

omit [DecidableEq α] in
theorem boolCond_nonneg (c a b : α → Bool) : 0 ≤ boolCond α c a b :=
  mul_nonneg (rowW_nonneg _ _) (colW_nonneg _ _)

theorem rowW_join (j : α) (cj s : Bool) (c' a' : {i // i ≠ j} → Bool) :
    rowW (joinAt j cj c') (joinAt j s a') = rowBit cj s * rowW c' a' := by
  rw [rowW, prod_split j, joinAt_self, joinAt_self]
  simp only [joinAt_ne]
  rfl

theorem colW_join (j : α) (cj t : Bool) (c' b' : {i // i ≠ j} → Bool) :
    colW (joinAt j cj c') (joinAt j t b') = colBit cj t * colW c' b' := by
  rw [colW, prod_split j, joinAt_self, joinAt_self]
  simp only [joinAt_ne]
  rfl

/-- **The condition, split at a coordinate.** -/
theorem boolCond_join (j : α) (cj s t : Bool) (c' a' b' : {i // i ≠ j} → Bool) :
    boolCond α (joinAt j cj c') (joinAt j s a') (joinAt j t b') =
      rowBit cj s * colBit cj t * (rowW c' a' * colW c' b') := by
  rw [boolCond, rowW_join, colW_join]
  ring

omit [DecidableEq α] in
/-- The condition as a product over the coordinates of the pairs of bits. -/
theorem boolCond_eq_prod (c a b : α → Bool) :
    boolCond α c a b = ∏ i, rowBit (c i) (a i) * colBit (c i) (b i) := by
  rw [boolCond, rowW, colW, Finset.prod_mul_distrib]

end Lemmata.CommonInfoUDISJ

module

public import Lemmata.AffineReductions.Proof.Zeros

@[expose] public section

/-!
# Juntas

For a set `a` of `k` variables the function `k² - (t - 1)²` of the number `t` of variables of `a`
that are true is a nonnegative `k`-junta with maximum `k²`. Its slack at an assignment with the
set `b` of true variables is `(1 - |a ∩ b|)²`. So the slack matrix of the problem of maximizing
nonnegative `k`-juntas contains the rows of the sets with `k` elements of the matrix
`(1 - |a ∩ b|)²`, and a rectangle in the support of this matrix contains at most `2ⁿ` of the
`C(n, k) · 2ⁿ⁻ᵏ` disjoint pairs.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

variable {n : ℕ}

/-- The assignment whose true variables are those of the set `b`. -/
def indicatorOf (b : Finset (Fin n)) : Assignment n :=
  fun i => decide (i ∈ b)

/-- The junta of the set `a`: `k² - (t - 1)²`, where `t` is the number of variables of `a` that
the assignment makes true. -/
def juntaOf (k : ℕ) (a : Finset (Fin n)) (s : Assignment n) : ℝ :=
  (k : ℝ) ^ 2 - (((a.filter fun i => s i = true).card : ℝ) - 1) ^ 2

namespace Proof

theorem juntaOf_nonneg {k : ℕ} (hk : 1 ≤ k) {a : Finset (Fin n)} (ha : a.card = k)
    (s : Assignment n) : 0 ≤ juntaOf k a s := by
  unfold juntaOf
  have h1 : ((a.filter fun i => s i = true).card : ℝ) ≤ k := by
    rw [← ha]
    exact_mod_cast Finset.card_filter_le a _
  have h2 : (0 : ℝ) ≤ (a.filter fun i => s i = true).card := Nat.cast_nonneg _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem juntaOf_le (k : ℕ) (a : Finset (Fin n)) (s : Assignment n) :
    juntaOf k a s ≤ (k : ℝ) ^ 2 := by
  unfold juntaOf
  nlinarith [sq_nonneg (((a.filter fun i => s i = true).card : ℝ) - 1)]

theorem juntaOf_indicatorOf (k : ℕ) (a b : Finset (Fin n)) :
    juntaOf k a (indicatorOf b) = (k : ℝ) ^ 2 - udisjMatrix (Fin n) a b := by
  unfold juntaOf indicatorOf udisjMatrix
  have e : (a.filter fun i => decide (i ∈ b) = true) = a ∩ b := by
    ext i
    simp
  rw [e]
  ring

/-- The junta of a set with `k` elements, as a nonnegative `k`-junta. -/
def juntaOfSet {k : ℕ} (hk : 1 ≤ k) (a : {a : Finset (Fin n) // a.card = k}) : Junta n k :=
  ⟨juntaOf k a.1, juntaOf_nonneg hk a.2, a.1, a.2.le, fun s t h => by
    unfold juntaOf
    have e : (a.1.filter fun i => s i = true) = a.1.filter fun i => t i = true :=
      Finset.filter_congr fun i hi => by rw [h i hi]
    rw [e]⟩

theorem juntaMax_juntaOfSet {k : ℕ} (hk : 1 ≤ k) (a : {a : Finset (Fin n) // a.card = k}) :
    juntaMax (juntaOfSet hk a) = (k : ℝ) ^ 2 := by
  have hne : a.1.Nonempty := Finset.card_pos.mp (by rw [a.2]; exact hk)
  obtain ⟨i, hi⟩ := hne
  refine le_antisymm (ciSup_le fun s => juntaOf_le k a.1 s) ?_
  have h1 : juntaOf k a.1 (indicatorOf {i}) = (k : ℝ) ^ 2 := by
    rw [juntaOf_indicatorOf]
    unfold udisjMatrix
    rw [Finset.inter_singleton_of_mem hi]
    simp
  rw [← h1]
  exact le_ciSup (Set.finite_range fun s => juntaOf k a.1 s).bddAbove (indicatorOf {i})

/-- The rows of the sets with `k` elements of the matrix `(1 - |a ∩ b|)²`. -/
def udisjRows (n k : ℕ) : Matrix {a : Finset (Fin n) // a.card = k} (Finset (Fin n)) ℝ :=
  fun a b => udisjMatrix (Fin n) a.1 b

/-- A rectangle cover of the support of the rows of the sets with `k` elements has at least
`C(n, k) / 2 ^ k` rectangles. -/
theorem cover_udisjRows {n k : ℕ} {κ : Type*} [Fintype κ]
    (A : κ → Set {a : Finset (Fin n) // a.card = k}) (B : κ → Set (Finset (Fin n)))
    (hc : IsRectangleCover (support (udisjRows n k)) A B) :
    n.choose k * 2 ^ (n - k) ≤ Fintype.card κ * 2 ^ n := by
  classical
  set w : {a : Finset (Fin n) // a.card = k} × Finset (Fin n) → ℝ :=
    fun p => if Disjoint p.1.1 p.2 then 1 else 0 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    simp only [hw]
    split_ifs <;> norm_num
  have hrect : ∀ (A' : Set {a : Finset (Fin n) // a.card = k}) (B' : Set (Finset (Fin n))),
      A' ×ˢ B' ⊆ support (udisjRows n k) →
        ∑ p, (A' ×ˢ B').indicator w p ≤ (2 : ℝ) ^ n := by
    intro A' B' h
    set Q := Finset.univ.filter fun p : {a : Finset (Fin n) // a.card = k} × Finset (Fin n) =>
      p ∈ A' ×ˢ B' ∧ Disjoint p.1.1 p.2 with hQ
    have e : ∑ p, (A' ×ˢ B').indicator w p = (Q.card : ℝ) := by
      rw [hQ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : p ∈ A' ×ˢ B'
      · rw [Set.indicator_of_mem h1]
        by_cases h2 : Disjoint p.1.1 p.2 <;> simp [hw, h1, h2]
      · rw [Set.indicator_of_notMem h1]
        simp [h1]
    rw [e]
    have hinj : Function.Injective
        fun p : {a : Finset (Fin n) // a.card = k} × Finset (Fin n) => (p.1.1, p.2) := by
      rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨a', ha'⟩, b'⟩ hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rfl
    have hsub : (Subtype.val '' A') ×ˢ B' ⊆ support (udisjMatrix (Fin n)) := by
      rintro ⟨a, b⟩ ⟨⟨a', ha', rfl⟩, hb⟩
      have h' := h (Set.mk_mem_prod ha' hb)
      rw [mem_support] at h' ⊢
      exact h'
    set emb : {a : Finset (Fin n) // a.card = k} × Finset (Fin n) ↪
        Finset (Fin n) × Finset (Fin n) := ⟨fun p => (p.1.1, p.2), hinj⟩ with hemb
    have hR : ∀ p ∈ Q.map emb, p ∈ (Subtype.val '' A') ×ˢ B' ∧ Disjoint p.1 p.2 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      rw [hQ, Finset.mem_filter] at hq
      exact ⟨⟨⟨q.1, hq.2.1.1, rfl⟩, hq.2.1.2⟩, hq.2.2⟩
    have h1 : (Q.map emb).card ≤ 2 ^ Fintype.card (Fin n) :=
      XCLowerBounds.Proof.card_disjoint_in_rectangle (Subtype.val '' A') B' hsub (Q.map emb) hR
    rw [Finset.card_map, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hbound := weightedCover_bound _ A B w _ hc hw0 hrect
  have e : ∑ p, (support (udisjRows n k)).indicator w p =
      ((n.choose k * 2 ^ (n - k) : ℕ) : ℝ) := by
    have e1 : ∑ p, (support (udisjRows n k)).indicator w p =
        ((Finset.univ.filter fun p : {a : Finset (Fin n) // a.card = k} × Finset (Fin n) =>
          Disjoint p.1.1 p.2).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h2 : Disjoint p.1.1 p.2
      · have h1 : p ∈ support (udisjRows n k) := by
          rw [mem_support]
          change udisjMatrix (Fin n) p.1.1 p.2 ≠ 0
          rw [udisjMatrix_of_disjoint h2]
          exact one_ne_zero
        rw [Set.indicator_of_mem h1]
        simp [hw, h2]
      · by_cases h1 : p ∈ support (udisjRows n k)
        · rw [Set.indicator_of_mem h1]
          simp [hw, h2]
        · rw [Set.indicator_of_notMem h1]
          simp [h2]
    have e2 : (Finset.univ.filter fun p : {a : Finset (Fin n) // a.card = k} ×
        Finset (Fin n) => Disjoint p.1.1 p.2).card =
          ∑ a : {a : Finset (Fin n) // a.card = k},
            (Finset.univ.filter fun b : Finset (Fin n) => Disjoint a.1 b).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
    rw [e1, e2]
    have e3 : ∀ a : {a : Finset (Fin n) // a.card = k},
        (Finset.univ.filter fun b : Finset (Fin n) => Disjoint a.1 b).card = 2 ^ (n - k) :=
      fun a => by rw [card_filter_disjoint, Fintype.card_fin, a.2]
    rw [Finset.sum_congr rfl fun a _ => e3 a, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul]
  rw [e] at hbound
  exact_mod_cast hbound

/-- **Juntas.** For `1 ≤ k ≤ n`, a linear program that maximizes the nonnegative `k`-juntas on
`n` Boolean variables exactly has at least `C(n, k) / 2 ^ k` inequalities. -/
theorem junta_lowerBound (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℕ)
    (h : fcLP 1 (fun (f : Junta n k) (s : Assignment n) => f.1 s) juntaMax juntaMax ≤ r) :
    (n.choose k : ℝ) / 2 ^ k ≤ r := by
  classical
  rw [(problem_factorization 1 one_ne_zero _ _ _).1] at h
  have hsound : ∀ f : Junta n k,
      IsSoundInstance 1 (fun (f : Junta n k) (s : Assignment n) => f.1 s) juntaMax f :=
    fun f s => by
      rw [one_mul, one_mul]
      exact le_ciSup (Set.finite_range fun s => f.1 s).bddAbove s
  have hsub : udisjRows n k =
      (problemSlack 1 (fun (f : Junta n k) (s : Assignment n) => f.1 s) juntaMax
        juntaMax).submatrix (fun a => ⟨juntaOfSet hk a, hsound _⟩) indicatorOf := by
    ext a b
    simp only [Matrix.submatrix_apply, problemSlack, one_mul, juntaMax_juntaOfSet hk a]
    change udisjMatrix (Fin n) a.1 b = (k : ℝ) ^ 2 - juntaOf k a.1 (indicatorOf b)
    rw [juntaOf_indicatorOf]
    ring
  have h1 : lpRank (udisjRows n k) ≤ r := by
    rw [hsub]
    exact ((rank_submatrix _ _ _).2).trans h
  have hzero : ∀ a : {a : Finset (Fin n) // a.card = k}, ∃ b, udisjRows n k a b = 0 := by
    intro a
    obtain ⟨i, hi⟩ : a.1.Nonempty := Finset.card_pos.mp (by rw [a.2]; exact hk)
    refine ⟨{i}, ?_⟩
    change udisjMatrix (Fin n) a.1 {i} = 0
    unfold udisjMatrix
    rw [Finset.inter_singleton_of_mem hi]
    simp
  rw [lpRank_eq_nonnegRank_of_zeros _ hzero] at h1
  have h2 := (rectangleCover_bound (udisjRows n k)).trans h1
  obtain ⟨A, B, hc⟩ := ((rectangleCover_spec.{_, _, 0} _).1 r).mp h2
  have h3 := cover_udisjRows A B hc
  rw [Fintype.card_fin] at h3
  have h4 : (n.choose k : ℝ) * 2 ^ (n - k) ≤ r * 2 ^ n := by exact_mod_cast h3
  have h5 : (2 : ℝ) ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [div_le_iff₀ (by positivity)]
  rw [h5] at h4
  have h6 : (0 : ℝ) < 2 ^ (n - k) := by positivity
  nlinarith

end Proof

end Lemmata.AffineReductions

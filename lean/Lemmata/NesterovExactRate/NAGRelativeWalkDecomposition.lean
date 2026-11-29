module

public import Lemmata.NesterovExactRate.NAGRelativeCycles

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Finite closed walks decompose into nontrivial simple cycles. The decomposition
is chosen from the vertices alone, and its identity holds for EVERY real edge
cost with zero diagonal. Repeated vertices and self-loops are retained until
split off; no length or vertex cutoff is introduced. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative

/-- Cost from a through the listed intermediate vertices to b. -/
def pathSum (e : ℕ → ℕ → ℝ) (a : ℕ) : List ℕ → ℕ → ℝ
  | [], b => e a b
  | c :: l, b => e a c + pathSum e c l b

/-- Cyclic cost of a vertex list; the empty list has cost zero. -/
def closedListSum (e : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: l => pathSum e a l a

theorem pathSum_append (e : ℕ → ℕ → ℝ) (a b c : ℕ) (l r : List ℕ) :
    pathSum e a (l ++ b :: r) c = pathSum e a l b + pathSum e b r c := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, pathSum, ih, add_assoc]

theorem closedListSum_rotate_cons (e : ℕ → ℕ → ℝ) (a : ℕ) (l : List ℕ) :
    closedListSum e (a :: l) = closedListSum e (l ++ [a]) := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [List.cons_append, closedListSum, pathSum_append, pathSum]
    exact add_comm _ _

theorem closedListSum_rotate_append (e : ℕ → ℕ → ℝ) (l r : List ℕ) :
    closedListSum e (l ++ r) = closedListSum e (r ++ l) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, closedListSum_rotate_cons, List.append_assoc, ih]
    simp only [List.append_assoc, List.singleton_append]

/-- Expose two occurrences without assuming that the repeated vertex is the head. -/
theorem not_nodup_split (l : List ℕ) (h : ¬ l.Nodup) :
    ∃ a : ℕ, ∃ u v w : List ℕ, l = u ++ a :: v ++ a :: w := by
  classical
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ l
    · obtain ⟨u, w, rfl⟩ := List.mem_iff_append.mp ha
      exact ⟨a, [], u, w, rfl⟩
    · obtain ⟨b, u, v, w, rfl⟩ := ih (fun hl ↦ h (List.nodup_cons.mpr ⟨ha, hl⟩))
      exact ⟨b, a :: u, v, w, rfl⟩

theorem closedListSum_split (e : ℕ → ℕ → ℝ) (a : ℕ) (u v w : List ℕ) :
    closedListSum e (u ++ a :: v ++ a :: w) =
      closedListSum e (a :: v) + closedListSum e (a :: (w ++ u)) := by
  rw [List.append_assoc, closedListSum_rotate_append]
  simp only [List.cons_append, List.append_assoc, closedListSum, pathSum_append]

/-- One finite decomposition works simultaneously for all zero-diagonal costs. -/
theorem closedList_decomposition (l : List ℕ) :
    ∃ D : List (List ℕ), (∀ c ∈ D, 2 ≤ c.length ∧ c.Nodup) ∧
      ∀ e : ℕ → ℕ → ℝ, (∀ a, e a a = 0) →
        closedListSum e l = (D.map (closedListSum e)).sum := by
  classical
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases hd : l.Nodup
    · by_cases hlen : 2 ≤ l.length
      · exact ⟨[l], by simpa using And.intro hlen hd, by simp⟩
      · refine ⟨[], by simp, ?_⟩
        intro e he
        cases l with
        | nil => rfl
        | cons a l =>
          cases l with
          | nil => simpa only [closedListSum, pathSum, List.map_nil, List.sum_nil] using he a
          | cons b l => simp at hlen
    · obtain ⟨a, u, v, w, rfl⟩ := not_nodup_split l hd
      have hv : (a :: v).length < n := by simp only [List.length_append, List.length_cons] at hn ⊢; omega
      have hw : (a :: (w ++ u)).length < n := by
        simp only [List.length_append, List.length_cons] at hn ⊢; omega
      obtain ⟨D, hD, heD⟩ := ih _ hv (a :: v) rfl
      obtain ⟨E, hE, heE⟩ := ih _ hw (a :: (w ++ u)) rfl
      refine ⟨D ++ E, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hD c hc
        · exact hE c hc
      · intro e he
        rw [List.map_append, List.sum_append, ← heD e he, ← heE e he]
        exact closedListSum_split e a u v w

/-- A path over Fin has the ordinary consecutive-edge sum and one closing edge. -/
theorem pathSum_ofFn (e : ℕ → ℕ → ℝ) (n : ℕ) (v : Fin (n+1) → ℕ) (b : ℕ) :
    pathSum e (v 0) (List.ofFn (fun k : Fin n ↦ v k.succ)) b =
      (∑ k : Fin n, e (v k.castSucc) (v k.succ)) + e (v (Fin.last n)) b := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    rw [List.ofFn_succ, pathSum, Fin.sum_univ_succ]
    rw [ih (fun k ↦ v k.succ)]
    simp only [Fin.succ_castSucc, Fin.castSucc_zero, Fin.succ_last, add_assoc]

/-- Exact bridge to the frozen modular successor convention, including self-loops. -/
theorem closedListSum_ofFn (e : ℕ → ℕ → ℝ) (n : ℕ) (v : Fin (n+1) → ℕ) :
    closedListSum e (List.ofFn v) = ∑ k : Fin (n+1), e (v k) (v (k+1)) := by
  rw [List.ofFn_succ, closedListSum, pathSum_ofFn, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    congr 2
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ,
      Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (show k.val + 1 < n + 1 by omega)]
  · simp

end NAGRelative

end

end Lemmata.NesterovExactRate

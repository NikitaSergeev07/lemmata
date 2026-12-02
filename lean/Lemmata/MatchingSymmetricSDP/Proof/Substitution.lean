module

public import Lemmata.MatchingSymmetricSDP.Proof.JuntaPoly
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# The substitution from a large even clique to an odd clique

Label the vertices of the complete graph by two copies of an `m`-element set and a set of `2 r`
further vertices that are matched in pairs. The substitution sends the variable of an edge
inside one of the two copies to the variable of the corresponding edge of the complete graph on
`m` vertices, the variable of an edge of the fixed matching to one, and all other variables to
zero. It maps every matching constraint of the large graph to a matching constraint of the
complete graph on `m` vertices or to zero, so it maps derivations to derivations of the same
degree.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

/-- The labels: two copies of `Fin m`, and `r` pairs. -/
abbrev Label (m r : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin r ⊕ Fin r)

variable {m r : ℕ}

/-- The image of the variable of the edge between two vertices with the given labels. -/
noncomputable def labelVar : Label m r → Label m r → MvPolynomial (Edge (Fin m)) ℝ
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => edgeVar i j
  | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => edgeVar i j
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => if i = j then 1 else 0
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => if i = j then 1 else 0
  | _, _ => 0

theorem labelVar_comm (a b : Label m r) : labelVar a b = labelVar b a := by
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
    simp only [labelVar]
  all_goals first
    | exact edgeVar_comm _ _
    | exact if_congr eq_comm rfl rfl

theorem labelVar_self (a : Label m r) : labelVar a a = 0 := by
  rcases a with (i | i) | (i | i) <;> simp only [labelVar, edgeVar_self]

theorem totalDegree_labelVar_le (a b : Label m r) : (labelVar a b).totalDegree ≤ 1 := by
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
    simp only [labelVar] <;>
    first
    | exact totalDegree_edgeVar_le _ _
    | (rw [totalDegree_zero]; exact Nat.zero_le 1)
    | (split_ifs
       · rw [totalDegree_one]; exact Nat.zero_le 1
       · rw [totalDegree_zero]; exact Nat.zero_le 1)

/-- Two different edges at a vertex go to a constraint of degree two or to zero. -/
theorem labelVar_mul_labelVar (a b c : Label m r) (hbc : b ≠ c) :
    labelVar a b * labelVar a c ∈ quadConstraints (Finset.univ : Finset (Fin m)) ∨
      labelVar a b * labelVar a c = 0 := by
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
    rcases c with (l | l) | (l | l) <;> simp only [labelVar, zero_mul, mul_zero, or_true]
  · exact Or.inl (Or.inl ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, l, Finset.mem_univ _,
      fun h => hbc (by rw [h]), rfl⟩)
  · exact Or.inl (Or.inl ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, l, Finset.mem_univ _,
      fun h => hbc (by rw [h]), rfl⟩)
  · right
    have hjl : j ≠ l := fun h => hbc (by rw [h])
    by_cases h1 : i = j
    · have h2 : i ≠ l := fun h => hjl (h1.symm.trans h)
      simp [h2]
    · simp [h1]
  · right
    have hjl : j ≠ l := fun h => hbc (by rw [h])
    by_cases h1 : i = j
    · have h2 : i ≠ l := fun h => hjl (h1.symm.trans h)
      simp [h2]
    · simp [h1]

/-- The square constraint of an edge goes to a constraint of degree two or to zero. -/
theorem labelVar_sq_sub (a b : Label m r) :
    labelVar a b ^ 2 - labelVar a b ∈ quadConstraints (Finset.univ : Finset (Fin m)) ∨
      labelVar a b ^ 2 - labelVar a b = 0 := by
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
    simp only [labelVar]
  all_goals first
    | (right; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self])
    | (right; split_ifs <;> simp)
    | exact Or.inl (Or.inr ⟨_, Finset.mem_univ _, _, Finset.mem_univ _, rfl⟩)

/-- The sum of the images of the variables at a vertex with a label in one of the two copies is
the sum of the variables at the corresponding vertex of the small graph, and for a matched
vertex it is one. -/
theorem sum_labelVar (b : Label m r) :
    (∃ j : Fin m, ∑ t : Label m r, labelVar t b = ∑ i : Fin m, edgeVar i j) ∨
      ∑ t : Label m r, labelVar t b = 1 := by
  rcases b with (j | j) | (j | j)
  · left
    refine ⟨j, ?_⟩
    simp [Fintype.sum_sum_type, labelVar]
  · left
    refine ⟨j, ?_⟩
    simp [Fintype.sum_sum_type, labelVar]
  · right
    simp [Fintype.sum_sum_type, labelVar]
  · right
    simp [Fintype.sum_sum_type, labelVar]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The substitution** for a labelling `e` of the vertices. -/
noncomputable def subst (e : V ≃ Label m r) :
    MvPolynomial (Edge V) ℝ →ₐ[ℝ] MvPolynomial (Edge (Fin m)) ℝ :=
  aeval fun ed : Edge V =>
    Sym2.lift ⟨fun x y => labelVar (e x) (e y), fun _ _ => labelVar_comm _ _⟩ ed.1

omit [Fintype V] in
theorem subst_edgeVar (e : V ≃ Label m r) (x y : V) :
    subst e (edgeVar x y) = labelVar (e x) (e y) := by
  by_cases h : x = y
  · rw [h, edgeVar_self, map_zero, labelVar_self]
  · rw [edgeVar_of_ne h, subst, aeval_X]
    rfl

omit [Fintype V] [DecidableEq V] in
theorem subst_C (e : V ≃ Label m r) (a : ℝ) : subst e (C a) = C a := by
  rw [subst, aeval_C, algebraMap_eq]

omit [Fintype V] [DecidableEq V] in
theorem totalDegree_subst_le (e : V ≃ Label m r) (F : MvPolynomial (Edge V) ℝ) :
    (subst e F).totalDegree ≤ F.totalDegree := by
  refine totalDegree_aeval_le _ (fun ed => ?_) F
  obtain ⟨_, _, _, rfl⟩ := Edge.exists_eq ed
  exact totalDegree_labelVar_le _ _

/-- **The substitution maps derivations to derivations.** -/
theorem subst_mem_derivations (e : V ≃ Label m r) {d : ℕ} {F : MvPolynomial (Edge V) ℝ}
    (hF : F ∈ derivations (Finset.univ : Finset V) d) :
    subst e F ∈ derivations (Finset.univ : Finset (Fin m)) d := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q, p, hp, hq, rfl⟩ | ⟨q, p, hp, hq, rfl⟩
    · rw [map_mul]
      have hq' : (subst e q).totalDegree + 2 ≤ d :=
        (Nat.add_le_add_right (totalDegree_subst_le e q) 2).trans hq
      have hp' : subst e p ∈ quadConstraints (Finset.univ : Finset (Fin m)) ∨ subst e p = 0 := by
        rcases hp with ⟨u, -, v, -, w, -, hvw, rfl⟩ | ⟨u, -, v, -, rfl⟩
        · rw [map_mul, subst_edgeVar, subst_edgeVar]
          exact labelVar_mul_labelVar _ _ _ fun h => hvw (e.injective h)
        · rw [map_sub, map_pow, subst_edgeVar]
          exact labelVar_sq_sub _ _
      rcases hp' with h | h
      · exact mul_quad_mem h hq'
      · rw [h, mul_zero]
        exact Submodule.zero_mem _
    · rw [map_mul]
      have hq' : (subst e q).totalDegree + 1 ≤ d :=
        (Nat.add_le_add_right (totalDegree_subst_le e q) 1).trans hq
      obtain ⟨v, -, rfl⟩ := hp
      have hsum : subst e (∑ u, edgeVar u v - 1) = ∑ t : Label m r, labelVar t (e v) - 1 := by
        rw [map_sub, map_sum, map_one, ← Equiv.sum_comp e]
        congr 1
        exact Finset.sum_congr rfl fun u _ => subst_edgeVar e u v
      rw [hsum]
      rcases sum_labelVar (e v) with ⟨j, hj⟩ | h
      · rw [hj]
        exact mul_sum_sub_one_mem (Finset.mem_univ j) hq'
      · rw [h, sub_self, mul_zero]
        exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

end Lemmata.MatchingSymmetricSDP

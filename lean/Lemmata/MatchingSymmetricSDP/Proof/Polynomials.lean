module

public import Lemmata.MatchingSymmetricSDP.Defs

@[expose] public section

/-!
# The matching polynomials: variables and derivations

The variable of an edge, its value at a matching, and the first rules for derivations of bounded
degree: they form an increasing family of subspaces, a derivation times a polynomial is a
derivation of the sum of the degrees, and derivations vanish at the perfect matchings.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial

variable {V : Type*} [DecidableEq V]

/-! ### The variables -/

theorem edgeVar_self (u : V) : edgeVar u u = 0 := by
  simp [edgeVar]

theorem edgeVar_of_ne {u v : V} (h : u ≠ v) :
    edgeVar u v = X ⟨s(u, v), by simpa using h⟩ := by
  simp [edgeVar, h]

theorem edgeVar_comm (u v : V) : edgeVar u v = edgeVar v u := by
  by_cases h : u = v
  · rw [h]
  · rw [edgeVar_of_ne h, edgeVar_of_ne (Ne.symm h)]
    congr 2
    exact Sym2.eq_swap

theorem totalDegree_edgeVar_le (u v : V) : (edgeVar u v).totalDegree ≤ 1 := by
  by_cases h : u = v
  · rw [h, edgeVar_self, totalDegree_zero]
    exact Nat.zero_le 1
  · rw [edgeVar_of_ne h, totalDegree_X]

theorem eval_edgeVar (μ : V → V) (u v : V) :
    eval (edgeIndicator μ) (edgeVar u v) = if u ≠ v ∧ μ u = v ∧ μ v = u then 1 else 0 := by
  by_cases h : u = v
  · simp [h, edgeVar_self]
  · rw [edgeVar_of_ne h, eval_X]
    simp [edgeIndicator, h]

/-- At a perfect matching of `S`, the variable of `{u, v}` is one exactly if `v` is the partner
of `u`, for a vertex `u` of `S`. -/
theorem eval_edgeVar_of_mem {S : Finset V} {μ : V → V} (hμ : IsPerfectMatchingOn S μ) {u : V}
    (hu : u ∈ S) (v : V) :
    eval (edgeIndicator μ) (edgeVar u v) = if μ u = v then 1 else 0 := by
  rw [eval_edgeVar]
  by_cases h : μ u = v
  · have h1 : u ≠ v := fun e => (hμ.2.1 u hu).2 (by rw [h, e])
    have h2 : μ v = u := by rw [← h, hμ.1]
    simp [h, h1, h2]
  · simp [h]

/-! ### Derivations -/

theorem derivations_mono (S : Finset V) {d d' : ℕ} (h : d ≤ d') :
    derivations S d ≤ derivations S d' := by
  refine Submodule.span_mono (Set.union_subset_union ?_ ?_)
  · rintro f ⟨q, p, hp, hq, rfl⟩
    exact ⟨q, p, hp, hq.trans h, rfl⟩
  · rintro f ⟨q, p, hp, hq, rfl⟩
    exact ⟨q, p, hp, hq.trans h, rfl⟩

theorem mul_quad_mem {S : Finset V} {d : ℕ} {q p : MvPolynomial (Edge V) ℝ}
    (hp : p ∈ quadConstraints S) (hq : q.totalDegree + 2 ≤ d) : q * p ∈ derivations S d :=
  Submodule.subset_span (Or.inl ⟨q, p, hp, hq, rfl⟩)

theorem mul_lin_mem {S : Finset V} {d : ℕ} {q p : MvPolynomial (Edge V) ℝ}
    (hp : p ∈ linConstraints S) (hq : q.totalDegree + 1 ≤ d) : q * p ∈ derivations S d :=
  Submodule.subset_span (Or.inr ⟨q, p, hp, hq, rfl⟩)

/-- A polynomial of degree at most `e` times a derivation of degree `d` is a derivation of degree
`e + d`. -/
theorem mul_mem_derivations {S : Finset V} {d e : ℕ} {F q : MvPolynomial (Edge V) ℝ}
    (hF : F ∈ derivations S d) (hq : q.totalDegree ≤ e) : q * F ∈ derivations S (e + d) := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q', p, hp, hq', rfl⟩ | ⟨q', p, hp, hq', rfl⟩
    · rw [← mul_assoc]
      refine mul_quad_mem hp ?_
      have := totalDegree_mul q q'
      omega
    · rw [← mul_assoc]
      refine mul_lin_mem hp ?_
      have := totalDegree_mul q q'
      omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hf

theorem mul_mem_derivations' {S : Finset V} {d e : ℕ} {F q : MvPolynomial (Edge V) ℝ}
    (hF : F ∈ derivations S d) (hq : q.totalDegree ≤ e) : F * q ∈ derivations S (d + e) := by
  rw [mul_comm, add_comm]
  exact mul_mem_derivations hF hq

/-- Two different edges at a vertex: `q * x_{uv} * x_{uw}` is a derivation. -/
theorem mul_edgeVar_mul_edgeVar_mem {S : Finset V} {d : ℕ} {u v w : V} (hu : u ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (hvw : v ≠ w) {q : MvPolynomial (Edge V) ℝ} (hq : q.totalDegree + 2 ≤ d) :
    q * (edgeVar u v * edgeVar u w) ∈ derivations S d :=
  mul_quad_mem (Or.inl ⟨u, hu, v, hv, w, hw, hvw, rfl⟩) hq

/-- The square of a variable: `q * (x_{uv}² - x_{uv})` is a derivation. -/
theorem mul_sq_sub_mem {S : Finset V} {d : ℕ} {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    {q : MvPolynomial (Edge V) ℝ} (hq : q.totalDegree + 2 ≤ d) :
    q * (edgeVar u v ^ 2 - edgeVar u v) ∈ derivations S d :=
  mul_quad_mem (Or.inr ⟨u, hu, v, hv, rfl⟩) hq

/-- The degree constraint of a vertex: `q * (∑_u x_{uv} - 1)` is a derivation. -/
theorem mul_sum_sub_one_mem {S : Finset V} {d : ℕ} {v : V} (hv : v ∈ S)
    {q : MvPolynomial (Edge V) ℝ} (hq : q.totalDegree + 1 ≤ d) :
    q * (∑ u ∈ S, edgeVar u v - 1) ∈ derivations S d :=
  mul_lin_mem ⟨v, hv, rfl⟩ hq

/-! ### Derivations vanish at perfect matchings -/

theorem eval_quadConstraint {S : Finset V} {μ : V → V} (hμ : IsPerfectMatchingOn S μ)
    {p : MvPolynomial (Edge V) ℝ} (hp : p ∈ quadConstraints S) :
    eval (edgeIndicator μ) p = 0 := by
  rcases hp with ⟨u, hu, v, _, w, _, hvw, rfl⟩ | ⟨u, hu, v, _, rfl⟩
  · rw [map_mul, eval_edgeVar_of_mem hμ hu, eval_edgeVar_of_mem hμ hu]
    by_cases h : μ u = v
    · have h' : μ u ≠ w := fun e => hvw (h.symm.trans e)
      simp [h']
    · simp [h]
  · rw [map_sub, map_pow, eval_edgeVar_of_mem hμ hu]
    by_cases h : μ u = v <;> simp [h]

theorem eval_linConstraint {S : Finset V} {μ : V → V} (hμ : IsPerfectMatchingOn S μ)
    {p : MvPolynomial (Edge V) ℝ} (hp : p ∈ linConstraints S) :
    eval (edgeIndicator μ) p = 0 := by
  obtain ⟨v, hv, rfl⟩ := hp
  rw [map_sub, map_sum, map_one, sub_eq_zero]
  have h1 : ∀ u ∈ S, eval (edgeIndicator μ) (edgeVar u v) = if u = μ v then 1 else 0 := by
    intro u hu
    rw [eval_edgeVar_of_mem hμ hu]
    have e : μ u = v ↔ u = μ v := ⟨fun h => by rw [← h, hμ.1], fun h => by rw [h, hμ.1]⟩
    simp only [e]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' S (μ v), ite_eq_left (hμ.2.1 v hv).1]

/-- **Derivations vanish at the perfect matchings.** -/
theorem eval_of_mem_derivations {S : Finset V} {d : ℕ} {μ : V → V}
    (hμ : IsPerfectMatchingOn S μ) {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ derivations S d) :
    eval (edgeIndicator μ) F = 0 := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q, p, hp, -, rfl⟩ | ⟨q, p, hp, -, rfl⟩
    · rw [map_mul, eval_quadConstraint hμ hp, mul_zero]
    · rw [map_mul, eval_linConstraint hμ hp, mul_zero]
  | zero => exact map_zero _
  | add f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
  | smul a f _ hf => rw [smul_eq_C_mul, map_mul, hf, mul_zero]

end Lemmata.MatchingSymmetricSDP

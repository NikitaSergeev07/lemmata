module

public import Lemmata.MatchingSymmetricSDP.Proof.Polynomials
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# The degree of a term of a derivation

The paper counts the degree of a term `q p` of a derivation as the degree of the product. Here
it is counted as the degree of `q` plus the degree two or one of the type of the constraint `p`.
For a clique with at least two vertices the two counts give the same derivations: the polynomial
ring has no zero divisors, and a constraint that is not zero has exactly the degree of its type.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- A polynomial with two different values has degree at least one. -/
theorem one_le_totalDegree_of_eval_ne {p : MvPolynomial (Edge V) ℝ} {f g : Edge V → ℝ}
    (h : eval f p ≠ eval g p) : 1 ≤ p.totalDegree := by
  by_contra h0
  have h1 : p.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h1
  apply h
  rw [h1, eval_C, eval_C]

theorem totalDegree_quadConstraint_le {S : Finset V} {p : MvPolynomial (Edge V) ℝ}
    (hp : p ∈ quadConstraints S) : p.totalDegree ≤ 2 := by
  rcases hp with ⟨u, -, v, -, w, -, -, rfl⟩ | ⟨u, -, v, -, rfl⟩
  · have h1 := totalDegree_edgeVar_le u v
    have h2 := totalDegree_edgeVar_le u w
    have := totalDegree_mul (edgeVar u v) (edgeVar u w)
    omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · have h1 := totalDegree_edgeVar_le u v
      have := totalDegree_pow (edgeVar u v) 2
      omega
    · have h1 := totalDegree_edgeVar_le u v
      omega

theorem totalDegree_linConstraint_le {S : Finset V} {p : MvPolynomial (Edge V) ℝ}
    (hp : p ∈ linConstraints S) : p.totalDegree ≤ 1 := by
  obtain ⟨v, -, rfl⟩ := hp
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact totalDegree_finsetSum_le fun u _ => totalDegree_edgeVar_le u v
  · rw [totalDegree_one]
    exact Nat.zero_le 1

/-- A matching constraint of degree two that is not zero has degree two. -/
theorem two_le_totalDegree_quadConstraint {S : Finset V} {p : MvPolynomial (Edge V) ℝ}
    (hp : p ∈ quadConstraints S) (h0 : p ≠ 0) : 2 ≤ p.totalDegree := by
  rcases hp with ⟨u, -, v, -, w, -, -, rfl⟩ | ⟨u, -, v, -, rfl⟩
  · have huv : u ≠ v := fun h => h0 (by rw [h, edgeVar_self, zero_mul])
    have huw : u ≠ w := fun h => h0 (by rw [h, edgeVar_self, mul_zero])
    rw [edgeVar_of_ne huv, edgeVar_of_ne huw, totalDegree_mul_of_isDomain (X_ne_zero _)
      (X_ne_zero _), totalDegree_X, totalDegree_X]
  · have huv : u ≠ v := fun h => h0 (by rw [h, edgeVar_self]; ring)
    rw [edgeVar_of_ne huv]
    set e : Edge V := ⟨s(u, v), by simpa using huv⟩
    have hne : eval (fun _ => (0 : ℝ)) (X e - 1 : MvPolynomial (Edge V) ℝ) ≠
        eval (fun _ => (1 : ℝ)) (X e - 1 : MvPolynomial (Edge V) ℝ) := by
      simp
    have h1 := one_le_totalDegree_of_eval_ne hne
    have h2 : (X e - 1 : MvPolynomial (Edge V) ℝ) ≠ 0 := fun h => by
      rw [h, totalDegree_zero] at h1
      omega
    have e1 : (X e ^ 2 - X e : MvPolynomial (Edge V) ℝ) = X e * (X e - 1) := by ring
    rw [e1, totalDegree_mul_of_isDomain (X_ne_zero _) h2, totalDegree_X]
    omega

/-- A degree constraint of a clique with at least two vertices has degree one. -/
theorem one_le_totalDegree_linConstraint {S : Finset V} (hS : 2 ≤ S.card)
    {p : MvPolynomial (Edge V) ℝ} (hp : p ∈ linConstraints S) : 1 ≤ p.totalDegree := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨u₀, hu₀, hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
  refine one_le_totalDegree_of_eval_ne (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ)) ?_
  have h0 : eval (fun _ : Edge V => (0 : ℝ)) (∑ u ∈ S, edgeVar u v - 1) = -1 := by
    rw [map_sub, map_sum, map_one, Finset.sum_eq_zero, zero_sub]
    intro u _
    by_cases h : u = v
    · rw [h, edgeVar_self, map_zero]
    · rw [edgeVar_of_ne h, eval_X]
  have h1 : (0 : ℝ) ≤ eval (fun _ : Edge V => (1 : ℝ)) (∑ u ∈ S, edgeVar u v - 1) := by
    rw [map_sub, map_sum, map_one, sub_nonneg]
    have hterm : ∀ u ∈ S, (0 : ℝ) ≤ eval (fun _ : Edge V => (1 : ℝ)) (edgeVar u v) := by
      intro u _
      by_cases h : u = v
      · rw [h, edgeVar_self, map_zero]
      · rw [edgeVar_of_ne h, eval_X]
        exact zero_le_one
    calc (1 : ℝ) = eval (fun _ : Edge V => (1 : ℝ)) (edgeVar u₀ v) := by
          rw [edgeVar_of_ne hne, eval_X]
      _ ≤ ∑ u ∈ S, eval (fun _ : Edge V => (1 : ℝ)) (edgeVar u v) :=
          Finset.single_le_sum hterm hu₀
  rw [h0]
  intro h
  rw [← h] at h1
  linarith

/-- **The two ways to count the degree agree.** For a clique with at least two vertices, the
derivations of degree `d` are the combinations of the products `q p` of a polynomial `q` and a
matching constraint `p` with `deg (q p) ≤ d`. -/
theorem derivations_eq_span_mul {S : Finset V} (hS : 2 ≤ S.card) (d : ℕ) :
    derivations S d = Submodule.span ℝ {f | ∃ q p,
      (p ∈ quadConstraints S ∨ p ∈ linConstraints S) ∧ (q * p).totalDegree ≤ d ∧ f = q * p} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro f (⟨q, p, hp, hq, rfl⟩ | ⟨q, p, hp, hq, rfl⟩)
    · refine Submodule.subset_span ⟨q, p, Or.inl hp, ?_, rfl⟩
      have h1 := totalDegree_quadConstraint_le hp
      have := totalDegree_mul q p
      omega
    · refine Submodule.subset_span ⟨q, p, Or.inr hp, ?_, rfl⟩
      have h1 := totalDegree_linConstraint_le hp
      have := totalDegree_mul q p
      omega
  · rintro f ⟨q, p, hp, hd, rfl⟩
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul]
      exact Submodule.zero_mem _
    by_cases hp0 : p = 0
    · rw [hp0, mul_zero]
      exact Submodule.zero_mem _
    rw [totalDegree_mul_of_isDomain hq0 hp0] at hd
    rcases hp with hp | hp
    · have := two_le_totalDegree_quadConstraint hp hp0
      exact mul_quad_mem hp (by omega)
    · have := one_le_totalDegree_linConstraint hS hp
      exact mul_lin_mem hp (by omega)

end Lemmata.MatchingSymmetricSDP

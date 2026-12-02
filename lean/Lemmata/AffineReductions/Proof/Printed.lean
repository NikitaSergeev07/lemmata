module

public import Lemmata.AffineReductions.Proof.Simple

@[expose] public section

/-!
# The corollary on simple reductions as printed

The corollary is printed with the size condition `|β f| = (|α| + μ) |f|` and the completeness
guarantee `(α τ₁ + μ) |g|` for the second problem. In this form it fails. The example is the
square `[-1, 1]²` with the four linear functions `± x_k`: maximizing them exactly needs four
inequalities, and the printed guarantee for the shifted functions `± x_k + 1` is satisfied by a
triangle between the square and its dilate by `3`.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

/-- The value of the instance `(k, b)` at the solution `s` in the example: `1` if `s k = b` and
`-1` otherwise. If the solutions are read as the vertices of the square `[-1, 1]²`, the instances
are the four linear functions `± x_k`. -/
def squareValue (f : Fin 2 × Bool) (s : Fin 2 → Bool) : ℝ :=
  if s f.1 = f.2 then 1 else -1

/-- The column of the fooling set in the row `f`. -/
def squareFool (f : Fin 2 × Bool) : Fin 2 → Bool :=
  fun i => if i = f.1 then !f.2 else if f.1 = 0 then f.2 else !f.2

/-- The coordinate `± 1` of a vertex of the square. -/
def squareCoord (s : Fin 2 → Bool) (k : Fin 2) : ℝ :=
  if s k then 1 else -1

namespace Proof

/-- Maximizing the four functions `± x_k` over the vertices of the square exactly needs four
inequalities. -/
theorem four_le_fcLP_square :
    (4 : ℕ∞) ≤ fcLP 1 squareValue (fun _ => 1) (fun _ => 1) := by
  rw [(problem_factorization 1 one_ne_zero squareValue _ _).1]
  set M : Matrix (Fin 2 × Bool) (Fin 2 → Bool) ℝ := fun f s => if s f.1 = f.2 then 0 else 2
    with hM
  have hsound : ∀ f, IsSoundInstance 1 squareValue (fun _ => 1) f := fun f s => by
    unfold squareValue
    split_ifs <;> norm_num
  have hsub : M = (problemSlack 1 squareValue (fun _ => 1) (fun _ => 1)).submatrix
      (fun f => ⟨f, hsound f⟩) id := by
    ext f s
    simp only [hM, Matrix.submatrix_apply, problemSlack, squareValue, id]
    split_ifs <;> norm_num
  have h1 : lpRank M ≤ lpRank (problemSlack 1 squareValue (fun _ => 1) (fun _ => 1)) := by
    rw [hsub]
    exact (rank_submatrix _ _ _).2
  have h2 : lpRank M = nonnegRank M := by
    refine lpRank_eq_nonnegRank M (0, true) (0, false) 2 (fun s => ?_)
      ⟨fun _ => true, fun _ => false, ?_⟩
    · cases h : s 0 <;> simp [hM, h]
    · simp [hM]
  have key : ∀ f f' : Fin 2 × Bool, f ≠ f' →
      squareFool f' f.1 = f.2 ∨ squareFool f f'.1 = f'.2 := by
    decide
  have key' : ∀ f : Fin 2 × Bool, squareFool f f.1 ≠ f.2 := by
    decide
  have h4 : (Set.range fun f : Fin 2 × Bool => (f, squareFool f)).encard ≤
      rectangleCoverNumber (support M) := by
    refine foolingSet_bound _ _ ⟨?_, ?_⟩
    · rintro _ ⟨f, rfl⟩
      simp only [support, Set.mem_ofPred_eq, hM, ne_eq, ite_eq_left_iff, not_forall]
      exact ⟨key' f, by norm_num⟩
    · rintro _ ⟨f, rfl⟩ _ ⟨f', rfl⟩ hne
      have hff : f ≠ f' := fun h => hne (by rw [h])
      rcases key f f' hff with h | h
      · exact Or.inl (by simp [support, hM, h])
      · exact Or.inr (by simp [support, hM, h])
  have h5 : (Set.range fun f : Fin 2 × Bool => (f, squareFool f)).encard = 4 := by
    rw [← Set.image_univ, Set.InjOn.encard_image fun a _ b _ h => (Prod.ext_iff.mp h).1,
      Set.encard_univ]
    simp
  calc (4 : ℕ∞) = _ := h5.symm
    _ ≤ rectangleCoverNumber (support M) := h4
    _ ≤ nonnegRank M := rectangleCover_bound M
    _ = lpRank M := h2.symm
    _ ≤ _ := h1

/-- The functions `± x_k + 1`, with the completeness guarantee `4` and the soundness guarantee
`2`, have an LP formulation with three inequalities. -/
theorem fcLP_shifted_square_le :
    fcLP 1 (fun f s => squareValue f s + 1) (fun _ => 4) (fun _ => 2) ≤ 3 := by
  rw [(problem_factorization 1 one_ne_zero _ _ _).1]
  have h := (lpRank_spec (problemSlack 1 (fun f s => squareValue f s + 1) (fun _ => 4)
    (fun _ => 2))).2 (κ := Fin 3)
    (fun f j => if f.1.1 = 0 then (if f.1.2 then ![1, 1, 0] j else ![1, 0, 1] j)
      else (if f.1.2 then ![0, 1 / 2, 1 / 2] j else ![1, 0, 0] j))
    (fun j s => ![squareCoord s 1 + 1, 2 - squareCoord s 0 - squareCoord s 1,
      2 + squareCoord s 0 - squareCoord s 1] j)
    (fun f => if f.1.1 = 0 then 0 else if f.1.2 then 1 else 2) ⟨?_, ?_, ?_, ?_⟩
  · simpa using h
  · rintro ⟨⟨k, b⟩, -⟩ j
    fin_cases k <;> cases b <;> fin_cases j <;> simp
  · intro j s
    fin_cases j <;> cases h0 : s 0 <;> cases h1 : s 1 <;> simp [squareCoord, h0, h1] <;>
      norm_num
  · rintro ⟨⟨k, b⟩, -⟩
    fin_cases k <;> cases b <;> simp
  · rintro ⟨⟨k, b⟩, -⟩ s
    fin_cases k <;> cases b <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp [problemSlack, squareValue, squareCoord, Fin.sum_univ_three, h0, h1] <;> norm_num

end Proof

end Lemmata.AffineReductions

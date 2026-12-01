module

public import Lemmata.KnapsackXC.Defs
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section

/-!
# Weights without integer relations

For every `m` there are `m` positive real numbers with no nontrivial integer relation: the
powers of a positive transcendental number. With such weights, an integer solution of the sum of
`m` equations solves every one of them.
-/

namespace Lemmata.KnapsackXC

open Polynomial

/-- A positive real number that is transcendental over the integers: the square of Liouville's
number. -/
theorem exists_pos_transcendental : ∃ s : ℝ, 0 < s ∧ Transcendental ℤ s := by
  have ht := transcendental_liouvilleNumber (m := 2) le_rfl
  have ht0 : liouvilleNumber ((2 : ℕ) : ℝ) ≠ 0 := by
    intro h0
    refine ht ⟨X, X_ne_zero, ?_⟩
    rw [aeval_X]
    exact h0
  exact ⟨liouvilleNumber ((2 : ℕ) : ℝ) ^ 2, by positivity, ht.pow (by norm_num)⟩

namespace Proof

/-- **Weights without integer relations.** -/
theorem aggregation_weights (m : ℕ) :
    ∃ w : Fin m → ℝ, (∀ c, 0 < w c) ∧
      ∀ d : Fin m → ℤ, ∑ c, w c * d c = 0 → ∀ c, d c = 0 := by
  obtain ⟨s, hs, hts⟩ := exists_pos_transcendental
  refine ⟨fun c => s ^ (c : ℕ), fun c => pow_pos hs _, fun d hd c₀ => ?_⟩
  have hp : (∑ c : Fin m, C (d c) * X ^ (c : ℕ) : ℤ[X]) = 0 := by
    refine transcendental_iff.mp hts _ ?_
    rw [map_sum]
    rw [← hd]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, eq_intCast, mul_comm]
  have hc := congrArg (fun p : ℤ[X] => p.coeff (c₀ : ℕ)) hp
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single c₀] at hc
  · simpa using hc
  · intro c _ hne
    have : (c₀ : ℕ) ≠ c := fun h => hne (Fin.ext h.symm)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ c₀) h

end Proof

/-- Weights without integer relations, indexed by any finite type. -/
theorem exists_weights (ι : Type*) [Fintype ι] :
    ∃ w : ι → ℝ, (∀ c, 0 < w c) ∧ ∀ d : ι → ℤ, ∑ c, w c * d c = 0 → ∀ c, d c = 0 := by
  obtain ⟨w, hw, hind⟩ := Proof.aggregation_weights (Fintype.card ι)
  refine ⟨fun c => w (Fintype.equivFin ι c), fun c => hw _, fun d hd c => ?_⟩
  have h := hind (fun j => d ((Fintype.equivFin ι).symm j)) (by
    rw [← hd, ← Equiv.sum_comp (Fintype.equivFin ι)]
    simp) (Fintype.equivFin ι c)
  simpa using h

end Lemmata.KnapsackXC

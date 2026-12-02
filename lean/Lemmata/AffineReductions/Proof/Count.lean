module

public import Lemmata.AffineReductions.Proof.Simple

@[expose] public section

/-!
# Counting satisfied constraints

The value of an instance of a constraint satisfaction problem is a sum over its constraints. A
transformation of instances that replaces every constraint by one or two constraints, with the
number of satisfied new constraints an affine function of the old truth value, is a simple
reduction with the identity on the solutions.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

namespace Proof

variable {Γ Γ₁ Γ₂ S : Type*}

/-- The indicator of a truth value as a real number. -/
def ind (b : Bool) : ℝ :=
  if b = true then 1 else 0

@[simp] theorem ind_true : ind true = 1 := rfl

@[simp] theorem ind_false : ind false = 0 := rfl

theorem satCount_eq_sum (holds : Γ → S → Bool) (L : Finset Γ) (s : S) :
    satCount holds L s = ∑ c ∈ L, ind (holds c s) := by
  unfold satCount ind
  rw [Finset.card_filter]
  push_cast
  rfl

theorem satCount_add_unsatCount (holds : Γ → S → Bool) (L : Finset Γ) (s : S) :
    satCount holds L s + unsatCount holds L s = L.card := by
  unfold satCount unsatCount
  have e : (L.filter fun c => holds c s = false) = L.filter fun c => ¬holds c s = true := by
    refine Finset.filter_congr fun c _ => ?_
    simp
  rw [e]
  exact_mod_cast Finset.card_filter_add_card_filter_not (s := L) fun c => holds c s = true

theorem unsatCount_eq (holds : Γ → S → Bool) (L : Finset Γ) (s : S) :
    unsatCount holds L s = L.card - satCount holds L s := by
  have := satCount_add_unsatCount holds L s
  linarith

/-- The value of the image of an instance under an injective map of the constraints. -/
theorem satCount_map (holds : Γ₂ → S → Bool) (g : Γ₁ ↪ Γ₂) (L : Finset Γ₁) (s : S) :
    satCount holds (L.map g) s = ∑ c ∈ L, ind (holds (g c) s) := by
  rw [satCount_eq_sum, Finset.sum_map]

/-- The value of an instance in which every constraint is replaced by two. -/
theorem satCount_double [DecidableEq Γ₂] (holds : Γ₂ → S → Bool) (g₁ g₂ : Γ₁ ↪ Γ₂)
    (hd : ∀ c c', g₁ c ≠ g₂ c') (L : Finset Γ₁) (s : S) :
    satCount holds (L.map g₁ ∪ L.map g₂) s =
      ∑ c ∈ L, (ind (holds (g₁ c) s) + ind (holds (g₂ c) s)) := by
  have hdisj : Disjoint (L.map g₁) (L.map g₂) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨c', -, h⟩ := Finset.mem_map.mp hx'
    exact hd c c' h.symm
  rw [satCount_eq_sum, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map,
    Finset.sum_add_distrib]

/-- Replacing every constraint by two doubles the number of constraints. -/
theorem card_double [DecidableEq Γ₂] (g₁ g₂ : Γ₁ ↪ Γ₂) (hd : ∀ c c', g₁ c ≠ g₂ c')
    (L : Finset Γ₁) : ((L.map g₁ ∪ L.map g₂).card : ℝ) = 2 * L.card := by
  have hdisj : Disjoint (L.map g₁) (L.map g₂) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨c', -, h⟩ := Finset.mem_map.mp hx'
    exact hd c c' h.symm
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  push_cast
  ring

/-- A transformation of the instances of a maximum constraint satisfaction problem into those of
another one, with the same solutions, that multiplies the number of constraints by `ν` and
changes the value to `a · value + m |L|` with `a > 0`. -/
theorem fcMax_le_fcMax (h₁ : Γ₁ → S → Bool) (h₂ : Γ₂ → S → Bool)
    (β : Finset Γ₁ → Finset Γ₂) (a m ν : ℝ) (ha : 0 < a) (hν : ν ≠ 0)
    (hval : ∀ L s, satCount h₂ (β L) s = a * satCount h₁ L s + m * L.card)
    (hcard : ∀ L, ((β L).card : ℝ) = ν * L.card) (τ σ : ℝ) :
    fcMax h₁ τ σ ≤ fcMax h₂ ((a * τ + m) / ν) ((a * σ + m) / ν) ∧
      fcMaxSDP h₁ τ σ ≤ fcMaxSDP h₂ ((a * τ + m) / ν) ((a * σ + m) / ν) :=
  simple_reduction_exact 1 1 one_ne_zero one_ne_zero (satCount h₁) (satCount h₂)
    (fun L => (L.card : ℝ)) (fun L => (L.card : ℝ)) β id a m ν τ σ (by simpa using ha) hν hval
    hcard fun _ u => ⟨u, le_rfl⟩

/-- A transformation of the instances of a maximum constraint satisfaction problem into those of
a minimum constraint satisfaction problem, with the same solutions, that multiplies the number of
constraints by `ν` and turns the value into `m |L| - a · value` with `a > 0`. -/
theorem fcMax_le_fcMin (h₁ : Γ₁ → S → Bool) (h₂ : Γ₂ → S → Bool)
    (β : Finset Γ₁ → Finset Γ₂) (a m ν : ℝ) (ha : 0 < a) (hν : ν ≠ 0)
    (hval : ∀ L s, unsatCount h₂ (β L) s = -a * satCount h₁ L s + m * L.card)
    (hcard : ∀ L, ((β L).card : ℝ) = ν * L.card) (τ σ : ℝ) :
    fcMax h₁ τ σ ≤ fcMin h₂ ((-a * τ + m) / ν) ((-a * σ + m) / ν) ∧
      fcMaxSDP h₁ τ σ ≤ fcMinSDP h₂ ((-a * τ + m) / ν) ((-a * σ + m) / ν) :=
  simple_reduction_exact 1 (-1) one_ne_zero (by norm_num) (satCount h₁) (unsatCount h₂)
    (fun L => (L.card : ℝ)) (fun L => (L.card : ℝ)) β id (-a) m ν τ σ (by simpa using ha) hν
    hval hcard fun _ u => ⟨u, le_rfl⟩

end Proof

end Lemmata.AffineReductions

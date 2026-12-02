module

public import Lemmata.ExtendedFormulations.Main
public import Lemmata.SmallIndex.Main
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

/-!
# Subgroups and permutations for the quadratic lower bounds

The points are `0, …, n - 1`. For `1 ≤ j < n`, the first `j` points are those below `j`. The
quadratic lower bounds for symmetric extensions use, for every `j`, a subgroup of the alternating
group whose orbits are the first `j` points and the remaining points, and an even permutation
that exchanges the last of the first `j` points for the next point.
-/

namespace Lemmata.AlgebraicSymmetricEF

open Equiv Equiv.Perm

variable {n : ℕ}

/-- The subgroup `H` of the alternating group **has the segment orbits** for `j`: its elements
map the first `j` points to the first `j` points, and `H` is transitive on the first `j` points
and on the remaining points. -/
def HasSegmentOrbits (H : Subgroup (alternatingGroup (Fin n))) (j : ℕ) : Prop :=
  (∀ h ∈ H, ∀ i : Fin n, (((h : Perm (Fin n)) i : Fin n) : ℕ) < j ↔ (i : ℕ) < j) ∧
    (∀ i i' : Fin n, (i : ℕ) < j → (i' : ℕ) < j → ∃ h ∈ H, (h : Perm (Fin n)) i = i') ∧
    ∀ i i' : Fin n, j ≤ (i : ℕ) → j ≤ (i' : ℕ) → ∃ h ∈ H, (h : Perm (Fin n)) i = i'

/-- The **segment group** for `j`: the even permutations that map the first `j` points to the
first `j` points. -/
def segmentGroup (n j : ℕ) : Subgroup (alternatingGroup (Fin n)) where
  carrier := {g | ∀ i : Fin n, (((g : Perm (Fin n)) i : Fin n) : ℕ) < j ↔ (i : ℕ) < j}
  one_mem' := fun i => Iff.rfl
  mul_mem' := by
    intro a b ha hb i
    rw [Subgroup.coe_mul, Perm.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha i
    have h1 := ha (((a⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i)
    have h2 : (a : Perm (Fin n)) (((a⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i) = i := by
      simp
    rw [h2] at h1
    exact h1.symm

/-- The even permutation `ζ` is an **exchange** for `j`: the points that `ζ` maps to the first
`j` points are the first `j - 1` points and the point `j`. In the numbering `1, …, n` of the
paper this is `ζ⁻¹ [j] = [j - 1] ∪ {j + 1}`. -/
def IsExchange (ζ : alternatingGroup (Fin n)) (j : ℕ) : Prop :=
  ∀ i : Fin n, (((ζ : Perm (Fin n)) i : Fin n) : ℕ) < j ↔ ((i : ℕ) + 1 < j ∨ (i : ℕ) = j)

/-- The vertex of the permutahedron that belongs to the permutation `σ`: its coordinate `i` is
`σ i + 1`, for the points `0, …, n - 1`. -/
def permVertex (σ : Perm (Fin n)) : Fin n → ℝ := fun i => ((σ i : ℕ) : ℝ) + 1

/-- The **permutahedron**: the convex hull of the vectors that arise from `(1, 2, …, n)` by
permuting the coordinates. -/
def permutahedron (n : ℕ) : Set (Fin n → ℝ) := convexHull ℝ (Set.range (permVertex (n := n)))

end Lemmata.AlgebraicSymmetricEF

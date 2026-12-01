module

public import Lemmata.ExtendedFormulations.Defs.Formulation
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

/-!
# Extensions of sets and extension complexity

An extension of a set `P` is a polyhedron in another space together with an affine map whose image
of the polyhedron is `P`. Its size is the number of inequalities of the polyhedron; equations are
free. The extension complexity of `P` is the least size of an extension of `P`.
-/

namespace Lemmata.ExtendedFormulations

variable {E F I J κ ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The **slack matrix** of the points `v j` with respect to the affine functions `h i`: its entry
at `(i, j)` is `h i (v j)`. For `h i x = b i - ⟨a i, x⟩` this is the slack of the point `v j` in
the inequality `⟨a i, x⟩ ≤ b i`. -/
def slackMatrix (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) : Matrix I J ℝ :=
  fun i j => h i (v j)

/-- The affine subspace of the common zeros of a family of affine functions. -/
def zeroLocus (g : ι → F →ᵃ[ℝ] ℝ) : AffineSubspace ℝ F where
  carrier := {x | ∀ i, g i x = 0}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ h₁ h₂ h₃ i
    have e₁ := h₁ i
    have e₂ := h₂ i
    have e₃ := h₃ i
    rw [AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub, e₁, e₂, e₃]
    simp

/-- The polyhedron `polyhedron L s` with the affine map `π` is an **extension** of the set `P`:
the image of the polyhedron under `π` is `P`. Its size is the number of inequalities, the number
of elements of `κ`. -/
def IsExtension (P : Set E) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (π : F →ᵃ[ℝ] E) : Prop :=
  π '' polyhedron L s = P

/-- The set `P` has an extension with `r` inequalities, in some `ℝ^d`. -/
def HasExtension (P : Set E) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (π : (Fin d → ℝ) →ᵃ[ℝ] E), IsExtension P L s π

/-- The **extension complexity** of the set `P`: the least number of inequalities of an extension
of `P`, and `⊤` if `P` has no extension. -/
noncomputable def xc (P : Set E) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasExtension P r), (r : ℕ∞)

/-- The **extension complexity of a pair** `P ⊆ Q`: the least extension complexity of a set `K`
with `P ⊆ K ⊆ Q`. -/
noncomputable def xcPair (P Q : Set E) : ℕ∞ :=
  ⨅ (K : Set E) (_ : P ⊆ K ∧ K ⊆ Q), xc K

/-- The equation `h i x = ∑ k, T i k * y k + μ i` in the variables `(x, y)`, as an affine function
that vanishes on its solutions. -/
def liftEq [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (T : Matrix I κ ℝ) (μ : I → ℝ) (i : I) :
    (E × (κ → ℝ)) →ᵃ[ℝ] ℝ :=
  (h i).comp AffineMap.fst - (affineForm (T i) (μ i)).comp AffineMap.snd

/-- The **relaxation defined by a factorization**: the set of all `x` for which some `y ≥ 0`
satisfies `h i x = ∑ k, T i k * y k + μ i` for all `i`. -/
def factorRelaxation [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (T : Matrix I κ ℝ) (μ : I → ℝ) : Set E :=
  {x | ∃ y : κ → ℝ, (∀ k, 0 ≤ y k) ∧ ∀ i, h i x = ∑ k, T i k * y k + μ i}

end Lemmata.ExtendedFormulations

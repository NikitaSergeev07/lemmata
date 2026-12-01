module

public import Lemmata.ExtendedFormulations.Defs.PSD

@[expose] public section

/-!
# Optimization problems and their formulations

An optimization problem is a function `val` of an instance and a feasible solution. It comes with
two guarantees, functions of the instance: a formulation has to certify the completeness
guarantee `C f` on the instances `f` whose optimum is bounded by the soundness guarantee `Sd f`.
A sign `τ` selects maximization (`τ = 1`) or minimization (`τ = -1`).
-/

namespace Lemmata.ExtendedFormulations

variable {Inst Sol V κ : Type*} [AddCommGroup V] [Module ℝ V]

/-- The instance `f` **satisfies the soundness guarantee** `Sd`: `τ * val f s ≤ τ * Sd f` for all
solutions `s`. For `τ = 1` the values of `f` are at most `Sd f`, and for `τ = -1` they are at
least `Sd f`. -/
def IsSoundInstance (τ : ℝ) (val : Inst → Sol → ℝ) (Sd : Inst → ℝ) (f : Inst) : Prop :=
  ∀ s, τ * val f s ≤ τ * Sd f

/-- The **slack matrix of an optimization problem** with objective `val`, completeness guarantee
`C` and soundness guarantee `Sd`. Its rows are the instances that satisfy the soundness
guarantee, its columns are the solutions, and its entries are `τ * (C f - val f s)`: for `τ = 1`
this is `C f - val f s`, and for `τ = -1` it is `val f s - C f`. -/
def problemSlack (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    Matrix {f : Inst // IsSoundInstance τ val Sd f} Sol ℝ :=
  fun f s => τ * (C f - val f s)

/-- An **LP formulation of an optimization problem**: a polyhedron `polyhedron L s`, a point
`p t` of it for every solution `t`, and for every instance `f` that satisfies the soundness
guarantee an affine function `w f` with `w f (p t) = val f t` whose values on the polyhedron
respect the completeness guarantee: `τ * w f x ≤ τ * C f`. Its size is the number of
inequalities, the number of elements of `κ`. -/
def IsLPFormulationOf (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (L : AffineSubspace ℝ V) (s : κ → V →ᵃ[ℝ] ℝ) (p : Sol → V) (w : Inst → V →ᵃ[ℝ] ℝ) : Prop :=
  (∀ t, p t ∈ polyhedron L s) ∧
    ∀ f, IsSoundInstance τ val Sd f →
      (∀ t, w f (p t) = val f t) ∧ ∀ x ∈ polyhedron L s, τ * w f x ≤ τ * C f

/-- An **SDP formulation of an optimization problem**: as an LP formulation, with a spectrahedron
`spectrahedron L G` in place of the polyhedron. Its size is the size of the matrices `G x`, the
number of elements of `κ`. -/
def IsSDPFormulationOf (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (L : AffineSubspace ℝ V) (G : V →ᵃ[ℝ] Matrix κ κ ℝ) (p : Sol → V)
    (w : Inst → V →ᵃ[ℝ] ℝ) : Prop :=
  (∀ t, p t ∈ spectrahedron L G) ∧
    ∀ f, IsSoundInstance τ val Sd f →
      (∀ t, w f (p t) = val f t) ∧ ∀ x ∈ spectrahedron L G, τ * w f x ≤ τ * C f

/-- The **LP formulation complexity** of an optimization problem with guarantees `C` and `Sd`:
the least number of inequalities of an LP formulation in some `ℝ^d`, and `⊤` if there is none. -/
noncomputable def fcLP (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
    (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : Sol → Fin d → ℝ)
    (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsLPFormulationOf τ val C Sd L s p w), (r : ℕ∞)

/-- The **SDP formulation complexity** of an optimization problem with guarantees `C` and `Sd`:
the least size of an SDP formulation in some `ℝ^d`, and `⊤` if there is none. -/
noncomputable def fcSDP (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
    (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
    (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulationOf τ val C Sd L G p w), (r : ℕ∞)

end Lemmata.ExtendedFormulations

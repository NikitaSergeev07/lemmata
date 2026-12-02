module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# Fractional optimization problems

A fractional optimization problem has objectives that are quotients `valn f s / vald f s` of a
numerator and a nonnegative denominator, as in the sparsest cut problem. A formulation represents
numerator and denominator separately by affine functions and certifies the guarantee in the form
`valn ≤ C · vald`, so that no quotient has to be linearized.
-/

namespace Lemmata.StrongReductions

open Lemmata.ExtendedFormulations

variable {Inst Sol V κ : Type*} [AddCommGroup V] [Module ℝ V]

/-- The instance `f` of a fractional problem **satisfies the soundness guarantee** `Sd`:
`τ * valn f s ≤ τ * (Sd f * vald f s)` for all solutions `s`. For a positive denominator and
`τ = 1` the quotients are at most `Sd f`, and for `τ = -1` they are at least `Sd f`. -/
def IsSoundFractional (τ : ℝ) (valn vald : Inst → Sol → ℝ) (Sd : Inst → ℝ) (f : Inst) : Prop :=
  ∀ s, τ * valn f s ≤ τ * (Sd f * vald f s)

/-- The **slack matrix of a fractional optimization problem**. For every instance `f` that
satisfies the soundness guarantee it has two rows: the row `(f, false)` with the entries
`τ * (C f * vald f s - valn f s)` and the row `(f, true)` with the entries `vald f s`. -/
def fractionalSlack (τ : ℝ) (valn vald : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    Matrix ({f : Inst // IsSoundFractional τ valn vald Sd f} × Bool) Sol ℝ :=
  fun i s => if i.2 = true then vald i.1 s else τ * (C i.1 * vald i.1 s - valn i.1 s)

/-- An **LP formulation of a fractional optimization problem**: a polyhedron `polyhedron L s`, a
point `p t` of it for every solution `t`, and for every instance `f` that satisfies the
soundness guarantee two affine functions `wn f` and `wd f` that take the values of the numerator
and the denominator at the points, such that on the polyhedron `wd f` is nonnegative and
`τ * wn f x ≤ τ * (C f * wd f x)`. Its size is the number of inequalities. -/
def IsFractionalLPFormulation (τ : ℝ) (valn vald : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (L : AffineSubspace ℝ V) (s : κ → V →ᵃ[ℝ] ℝ) (p : Sol → V) (wn wd : Inst → V →ᵃ[ℝ] ℝ) :
    Prop :=
  (∀ t, p t ∈ polyhedron L s) ∧
    ∀ f, IsSoundFractional τ valn vald Sd f →
      (∀ t, wn f (p t) = valn f t) ∧ (∀ t, wd f (p t) = vald f t) ∧
        ∀ x ∈ polyhedron L s, 0 ≤ wd f x ∧ τ * wn f x ≤ τ * (C f * wd f x)

/-- An **SDP formulation of a fractional optimization problem**: as an LP formulation, with a
spectrahedron `spectrahedron L G` in place of the polyhedron. Its size is the size of the
matrices `G x`. -/
def IsFractionalSDPFormulation (τ : ℝ) (valn vald : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (L : AffineSubspace ℝ V) (G : V →ᵃ[ℝ] Matrix κ κ ℝ) (p : Sol → V)
    (wn wd : Inst → V →ᵃ[ℝ] ℝ) : Prop :=
  (∀ t, p t ∈ spectrahedron L G) ∧
    ∀ f, IsSoundFractional τ valn vald Sd f →
      (∀ t, wn f (p t) = valn f t) ∧ (∀ t, wd f (p t) = vald f t) ∧
        ∀ x ∈ spectrahedron L G, 0 ≤ wd f x ∧ τ * wn f x ≤ τ * (C f * wd f x)

/-- The **LP formulation complexity of a fractional optimization problem**: the least number of
inequalities of an LP formulation in some `ℝ^d`, and `⊤` if there is none. -/
noncomputable def fcFracLP (τ : ℝ) (valn vald : Inst → Sol → ℝ) (C Sd : Inst → ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
    (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : Sol → Fin d → ℝ)
    (wn wd : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
    IsFractionalLPFormulation τ valn vald C Sd L s p wn wd), (r : ℕ∞)

/-- The **SDP formulation complexity of a fractional optimization problem**: the least size of
an SDP formulation in some `ℝ^d`, and `⊤` if there is none. -/
noncomputable def fcFracSDP (τ : ℝ) (valn vald : Inst → Sol → ℝ) (C Sd : Inst → ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
    (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
    (wn wd : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
    IsFractionalSDPFormulation τ valn vald C Sd L G p wn wd), (r : ℕ∞)

/-- Two matrices with the same rows and columns **stacked**: the row `(i, false)` is the row `i`
of `N`, and the row `(i, true)` is the row `i` of `D`. -/
def stack {I J : Type*} (N D : Matrix I J ℝ) : Matrix (I × Bool) J ℝ :=
  fun i j => if i.2 = true then D i.1 j else N i.1 j

end Lemmata.StrongReductions

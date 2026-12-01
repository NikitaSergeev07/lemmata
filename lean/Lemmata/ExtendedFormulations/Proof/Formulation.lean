module

public import Lemmata.ExtendedFormulations.Defs.Formulation
public import Lemmata.ExtendedFormulations.Proof.Farkas
public import Lemmata.ExtendedFormulations.Proof.Rank

@[expose] public section

/-!
# The factorization theorem

An LP formulation of a matrix with `r` inequalities gives an LP factorization of size `r`: by the
affine form of Farkas' lemma each row is a nonnegative combination of the constraints plus a
constant, and the columns are the slacks of the points. Conversely an LP factorization of size
`r` gives an LP formulation over the nonnegative orthant of `ℝ^r`.
-/

namespace Lemmata.ExtendedFormulations

variable {I J κ F : Type*} [AddCommGroup F] [Module ℝ F]

theorem coord_apply (k : κ) (x : κ → ℝ) : coord k x = x k := rfl

theorem affineForm_apply [Fintype κ] (c : κ → ℝ) (c₀ : ℝ) (x : κ → ℝ) :
    affineForm c c₀ x = ∑ k, c k * x k + c₀ := by
  simp [affineForm]

/-- Membership in a polyhedron. -/
theorem mem_polyhedron {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {x : F} :
    x ∈ polyhedron L s ↔ x ∈ L ∧ ∀ k, 0 ≤ s k x :=
  Iff.rfl

namespace Proof

variable [Fintype κ]

/-- **From a formulation to a factorization.** In an LP formulation of `M`, every row function is
a nonnegative combination of the constraints plus a nonnegative constant. With the slacks of the
points as the right factor this is an LP factorization of `M`. -/
theorem formulation_factorization (M : Matrix I J ℝ) (L : AffineSubspace ℝ F)
    (s : κ → F →ᵃ[ℝ] ℝ) (p : J → F) (w : I → F →ᵃ[ℝ] ℝ) (h : IsLPFormulation M L s p w) :
    ∃ (T : Matrix I κ ℝ) (μ : I → ℝ), IsLPFactorization M T (fun k j => s k (p j)) μ := by
  classical
  by_cases hJ : IsEmpty J
  · exact ⟨fun _ _ => 0, fun _ => 0, fun _ _ => le_rfl, fun _ j => (hJ.false j).elim,
      fun _ => le_rfl, fun _ j => (hJ.false j).elim⟩
  · rw [not_isEmpty_iff] at hJ
    obtain ⟨j₀⟩ := hJ
    have hne : ∃ x ∈ L, ∀ k, 0 ≤ s k x := ⟨p j₀, (h.1 j₀).1, (h.1 j₀).2⟩
    have hF := fun i => affine_farkas_on L s (w i) hne (fun x hx hs => h.2.1 i x ⟨hx, hs⟩)
    choose T μ hT hμ hrep using hF
    exact ⟨T, μ, hT, fun k j => (h.1 j).2 k, hμ, fun i j => by
      rw [← h.2.2 i j, hrep i (p j) (h.1 j).1]⟩

/-- **From a factorization to a formulation.** An LP factorization `M = T U + μ 𝟙ᵀ` is an LP
formulation over the nonnegative orthant: the columns of `U` are the points and the rows of `T`,
shifted by `μ`, are the functions. -/
theorem factorization_formulation (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ)
    (μ : I → ℝ) (h : IsLPFactorization M T U μ) :
    IsLPFormulation M ⊤ coord (fun j k => U k j) (fun i => affineForm (T i) (μ i)) := by
  refine ⟨fun j => ⟨AffineSubspace.mem_top ℝ _ _, fun k => h.2.1 k j⟩, fun i x hx => ?_,
    fun i j => ?_⟩
  · rw [affineForm_apply]
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (hx.2 k)) (h.2.2.1 i)
  · rw [affineForm_apply, h.2.2.2 i j]

end Proof

/-- An LP formulation bounds the LP rank by its number of inequalities, whatever the ambient
space. -/
theorem IsLPFormulation.lpRank_le [Fintype κ] {M : Matrix I J ℝ} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {p : J → F} {w : I → F →ᵃ[ℝ] ℝ} (h : IsLPFormulation M L s p w) :
    lpRank M ≤ Fintype.card κ := by
  obtain ⟨T, μ, hf⟩ := Proof.formulation_factorization M L s p w h
  exact hf.lpRank_le

namespace Proof

/-- **Formulation complexity.** The LP rank of `M` is at most `r` if and only if `M` has an LP
formulation with `r` inequalities in some `ℝ^d`. -/
theorem formulation_complexity (M : Matrix I J ℝ) (r : ℕ) :
    lpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsLPFormulation M L s p w := by
  constructor
  · intro h
    obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp h
    exact ⟨r, ⊤, coord, _, _, factorization_formulation M T U μ hf⟩
  · rintro ⟨d, L, s, p, w, h⟩
    simpa using h.lpRank_le

end Proof

end Lemmata.ExtendedFormulations

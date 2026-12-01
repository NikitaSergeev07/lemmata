module

public import Lemmata.ExtendedFormulations.Proof.PSDRank
public import Lemmata.ExtendedFormulations.Proof.Formulation
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Module

@[expose] public section

/-!
# The factorization theorem, semidefinite case

An SDP formulation of a matrix of size `r` gives an SDP factorization of size `r`: by Farkas'
lemma for spectrahedra each row function is, on the spectrahedron, the trace against a positive
semidefinite matrix plus a constant, and the matrices of the points are the right factor.
Conversely an SDP factorization is an SDP formulation over the cone of positive semidefinite
matrices itself.
-/

namespace Lemmata.ExtendedFormulations

open Matrix

variable {I J κ F F' : Type*} [Fintype κ] [AddCommGroup F] [Module ℝ F] [AddCommGroup F']
  [Module ℝ F']

omit [Fintype κ] in
theorem mem_spectrahedron {L : AffineSubspace ℝ F} {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {x : F} :
    x ∈ spectrahedron L G ↔ x ∈ L ∧ (G x).PosSemidef :=
  Iff.rfl

theorem traceForm_apply (C : Matrix κ κ ℝ) (c₀ : ℝ) (X : Matrix κ κ ℝ) :
    traceForm C c₀ X = (C * X).trace + c₀ := by
  simp [traceForm]

omit [Fintype κ] in
/-- An SDP formulation can be moved along a linear isomorphism of the ambient space. -/
theorem IsSDPFormulation.map_equiv {M : Matrix I J ℝ} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {p : J → F} {w : I → F →ᵃ[ℝ] ℝ}
    (h : IsSDPFormulation M L G p w) (φ : F ≃ₗ[ℝ] F') :
    IsSDPFormulation M (L.comap φ.symm.toAffineMap) (G.comp φ.symm.toAffineMap)
      (fun j => φ (p j)) (fun i => (w i).comp φ.symm.toAffineMap) := by
  refine ⟨fun j => ?_, fun i x hx => ?_, fun i j => ?_⟩
  · have := h.1 j
    simpa [mem_spectrahedron, AffineSubspace.mem_comap] using this
  · have hx' : φ.symm x ∈ spectrahedron L G := by
      simpa [mem_spectrahedron, AffineSubspace.mem_comap] using hx
    simpa using h.2.1 i _ hx'
  · simpa using h.2.2 i j

namespace Proof

/-- **From a formulation to a factorization.** In an SDP formulation of `M`, every row function
is, on the spectrahedron, the trace against a positive semidefinite matrix plus a nonnegative
constant. With the matrices of the points as the right factor this is an SDP factorization. -/
theorem sdp_formulation_factorization (M : Matrix I J ℝ) (L : AffineSubspace ℝ F)
    (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : J → F) (w : I → F →ᵃ[ℝ] ℝ)
    (h : IsSDPFormulation M L G p w) :
    ∃ (A : I → Matrix κ κ ℝ) (μ : I → ℝ), IsSDPFactorization M A (fun j => G (p j)) μ := by
  classical
  by_cases hJ : IsEmpty J
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => Matrix.PosSemidef.zero, fun j => (hJ.false j).elim,
      fun _ => le_rfl, fun _ j => (hJ.false j).elim⟩
  · rw [not_isEmpty_iff] at hJ
    obtain ⟨j₀⟩ := hJ
    have hne : ∃ x ∈ L, (G x).PosSemidef := ⟨p j₀, (h.1 j₀).1, (h.1 j₀).2⟩
    have hF := fun i => sdp_farkas L G (w i) hne (fun x hx hp => h.2.1 i x ⟨hx, hp⟩)
    choose A μ hA hμ hrep using hF
    exact ⟨A, μ, hA, fun j => (h.1 j).2, hμ, fun i j => by
      rw [← h.2.2 i j, hrep i (p j) (h.1 j).1 (h.1 j).2]⟩

/-- **From a factorization to a formulation.** An SDP factorization `M i j = tr (A i * B j) + μ i`
is an SDP formulation over the cone of positive semidefinite matrices: the matrices `B j` are the
points, and the function of row `i` is `X ↦ tr (A i * X) + μ i`. -/
theorem sdp_factorization_formulation (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ)
    (B : J → Matrix κ κ ℝ) (μ : I → ℝ) (h : IsSDPFactorization M A B μ) :
    IsSDPFormulation M ⊤ (AffineMap.id ℝ (Matrix κ κ ℝ)) B (fun i => traceForm (A i) (μ i)) := by
  refine ⟨fun j => ⟨AffineSubspace.mem_top ℝ _ _, h.2.1 j⟩, fun i X hX => ?_, fun i j => ?_⟩
  · rw [traceForm_apply]
    exact add_nonneg (trace_mul_nonneg (h.1 i) hX.2) (h.2.2.1 i)
  · rw [traceForm_apply, h.2.2.2 i j]

end Proof

/-- An SDP formulation bounds the SDP rank by its size, whatever the ambient space. -/
theorem IsSDPFormulation.sdpRank_le {M : Matrix I J ℝ} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {p : J → F} {w : I → F →ᵃ[ℝ] ℝ}
    (h : IsSDPFormulation M L G p w) : sdpRank M ≤ Fintype.card κ := by
  obtain ⟨A, μ, hf⟩ := Proof.sdp_formulation_factorization M L G p w h
  exact hf.sdpRank_le

namespace Proof

/-- **Formulation complexity, semidefinite case.** The SDP rank of `M` is at most `r` if and only
if `M` has an SDP formulation of size `r` in some `ℝ^d`. -/
theorem sdp_formulation_complexity (M : Matrix I J ℝ) (r : ℕ) :
    sdpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulation M L G p w := by
  constructor
  · intro h
    obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp h
    let φ : Matrix (Fin r) (Fin r) ℝ ≃ₗ[ℝ]
        (Fin (Module.finrank ℝ (Matrix (Fin r) (Fin r) ℝ)) → ℝ) :=
      (Module.finBasis ℝ (Matrix (Fin r) (Fin r) ℝ)).equivFun
    exact ⟨_, _, _, _, _, (sdp_factorization_formulation M A B μ hf).map_equiv φ⟩
  · rintro ⟨d, L, G, p, w, h⟩
    simpa using h.sdpRank_le

end Proof

end Lemmata.ExtendedFormulations

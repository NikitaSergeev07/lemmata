module

public import Lemmata.StrongReductions.Defs

@[expose] public section

/-!
# The factorization theorem and reductions for fractional problems

An LP formulation of a fractional problem is an LP formulation of its slack matrix: the row
`(f, true)` is represented by the function of the denominator and the row `(f, false)` by
`τ (C f · wd f - wn f)`. So the formulation complexity is the LP rank of the slack matrix, and a
reduction with distortion between fractional problems is one between their slack matrices.
-/

namespace Lemmata.StrongReductions

open Lemmata.ExtendedFormulations
open Matrix

variable {Inst Sol Inst₁ Sol₁ Inst₂ Sol₂ V κ : Type*} [AddCommGroup V] [Module ℝ V]
variable {τ : ℝ} {valn vald : Inst → Sol → ℝ} {C Sd : Inst → ℝ}

/-- An LP formulation of a fractional problem is an LP formulation of its slack matrix. -/
theorem IsFractionalLPFormulation.toMatrix {L : AffineSubspace ℝ V} {s : κ → V →ᵃ[ℝ] ℝ}
    {p : Sol → V} {wn wd : Inst → V →ᵃ[ℝ] ℝ}
    (h : IsFractionalLPFormulation τ valn vald C Sd L s p wn wd) :
    IsLPFormulation (fractionalSlack τ valn vald C Sd) L s p
      (fun i => if i.2 = true then wd i.1.1 else τ • (C i.1.1 • wd i.1.1 - wn i.1.1)) := by
  refine ⟨h.1, ?_, ?_⟩
  · rintro ⟨f, b⟩ x hx
    have h1 := (h.2 f.1 f.2).2.2 x hx
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, AffineMap.coe_smul, AffineMap.coe_sub,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
      linarith [h1.2]
    · simpa using h1.1
  · rintro ⟨f, b⟩ t
    cases b
    · simp [fractionalSlack, (h.2 f.1 f.2).1 t, (h.2 f.1 f.2).2.1 t]
    · simp [fractionalSlack, (h.2 f.1 f.2).2.1 t]

/-- An LP formulation of the slack matrix of a fractional problem gives an LP formulation of the
problem in the same polyhedron with the same points. -/
theorem lpFormulation_toFractional (hτ : τ ≠ 0) {L : AffineSubspace ℝ V}
    {s : κ → V →ᵃ[ℝ] ℝ} {p : Sol → V}
    {w' : {f : Inst // IsSoundFractional τ valn vald Sd f} × Bool → V →ᵃ[ℝ] ℝ}
    (h : IsLPFormulation (fractionalSlack τ valn vald C Sd) L s p w') :
    ∃ wn wd : Inst → V →ᵃ[ℝ] ℝ, IsFractionalLPFormulation τ valn vald C Sd L s p wn wd := by
  classical
  let wd : Inst → V →ᵃ[ℝ] ℝ := fun f => if hf : IsSoundFractional τ valn vald Sd f then
    w' (⟨f, hf⟩, true) else 0
  let wn : Inst → V →ᵃ[ℝ] ℝ := fun f => if hf : IsSoundFractional τ valn vald Sd f then
    C f • w' (⟨f, hf⟩, true) - τ⁻¹ • w' (⟨f, hf⟩, false) else 0
  have hwd : ∀ f (hf : IsSoundFractional τ valn vald Sd f), wd f = w' (⟨f, hf⟩, true) :=
    fun f hf => by
      change (if hf : IsSoundFractional τ valn vald Sd f then w' (⟨f, hf⟩, true) else 0) = _
      split_ifs
      rfl
  have hwn : ∀ f (hf : IsSoundFractional τ valn vald Sd f),
      wn f = C f • w' (⟨f, hf⟩, true) - τ⁻¹ • w' (⟨f, hf⟩, false) := fun f hf => by
    change (if hf : IsSoundFractional τ valn vald Sd f then
      C f • w' (⟨f, hf⟩, true) - τ⁻¹ • w' (⟨f, hf⟩, false) else 0) = _
    split_ifs
    rfl
  refine ⟨wn, wd, h.1, fun f hf => ⟨fun t => ?_, fun t => ?_, fun x hx => ⟨?_, ?_⟩⟩⟩
  · have h1 : w' (⟨f, hf⟩, true) (p t) = vald f t := by
      rw [h.2.2 (⟨f, hf⟩, true) t]
      simp [fractionalSlack]
    have h2 : w' (⟨f, hf⟩, false) (p t) = τ * (C f * vald f t - valn f t) := by
      rw [h.2.2 (⟨f, hf⟩, false) t]
      simp [fractionalSlack]
    rw [hwn f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      h1, h2]
    field_simp
    ring
  · rw [hwd f hf, h.2.2 (⟨f, hf⟩, true) t]
    simp [fractionalSlack]
  · rw [hwd f hf]
    exact h.2.1 (⟨f, hf⟩, true) x hx
  · have h1 : 0 ≤ w' (⟨f, hf⟩, false) x := h.2.1 (⟨f, hf⟩, false) x hx
    rw [hwn f hf, hwd f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub]
    rw [← mul_assoc τ τ⁻¹, mul_inv_cancel₀ hτ, one_mul]
    linarith

/-- An SDP formulation of a fractional problem is an SDP formulation of its slack matrix. -/
theorem IsFractionalSDPFormulation.toMatrix {L : AffineSubspace ℝ V}
    {G : V →ᵃ[ℝ] Matrix κ κ ℝ} {p : Sol → V} {wn wd : Inst → V →ᵃ[ℝ] ℝ}
    (h : IsFractionalSDPFormulation τ valn vald C Sd L G p wn wd) :
    IsSDPFormulation (fractionalSlack τ valn vald C Sd) L G p
      (fun i => if i.2 = true then wd i.1.1 else τ • (C i.1.1 • wd i.1.1 - wn i.1.1)) := by
  refine ⟨h.1, ?_, ?_⟩
  · rintro ⟨f, b⟩ x hx
    have h1 := (h.2 f.1 f.2).2.2 x hx
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, AffineMap.coe_smul, AffineMap.coe_sub,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
      linarith [h1.2]
    · simpa using h1.1
  · rintro ⟨f, b⟩ t
    cases b
    · simp [fractionalSlack, (h.2 f.1 f.2).1 t, (h.2 f.1 f.2).2.1 t]
    · simp [fractionalSlack, (h.2 f.1 f.2).2.1 t]

/-- An SDP formulation of the slack matrix of a fractional problem gives an SDP formulation of
the problem in the same spectrahedron with the same points. -/
theorem sdpFormulation_toFractional (hτ : τ ≠ 0) {L : AffineSubspace ℝ V}
    {G : V →ᵃ[ℝ] Matrix κ κ ℝ} {p : Sol → V}
    {w' : {f : Inst // IsSoundFractional τ valn vald Sd f} × Bool → V →ᵃ[ℝ] ℝ}
    (h : IsSDPFormulation (fractionalSlack τ valn vald C Sd) L G p w') :
    ∃ wn wd : Inst → V →ᵃ[ℝ] ℝ, IsFractionalSDPFormulation τ valn vald C Sd L G p wn wd := by
  classical
  let wd : Inst → V →ᵃ[ℝ] ℝ := fun f => if hf : IsSoundFractional τ valn vald Sd f then
    w' (⟨f, hf⟩, true) else 0
  let wn : Inst → V →ᵃ[ℝ] ℝ := fun f => if hf : IsSoundFractional τ valn vald Sd f then
    C f • w' (⟨f, hf⟩, true) - τ⁻¹ • w' (⟨f, hf⟩, false) else 0
  have hwd : ∀ f (hf : IsSoundFractional τ valn vald Sd f), wd f = w' (⟨f, hf⟩, true) :=
    fun f hf => by
      change (if hf : IsSoundFractional τ valn vald Sd f then w' (⟨f, hf⟩, true) else 0) = _
      split_ifs
      rfl
  have hwn : ∀ f (hf : IsSoundFractional τ valn vald Sd f),
      wn f = C f • w' (⟨f, hf⟩, true) - τ⁻¹ • w' (⟨f, hf⟩, false) := fun f hf => by
    change (if hf : IsSoundFractional τ valn vald Sd f then
      C f • w' (⟨f, hf⟩, true) - τ⁻¹ • w' (⟨f, hf⟩, false) else 0) = _
    split_ifs
    rfl
  refine ⟨wn, wd, h.1, fun f hf => ⟨fun t => ?_, fun t => ?_, fun x hx => ⟨?_, ?_⟩⟩⟩
  · have h1 : w' (⟨f, hf⟩, true) (p t) = vald f t := by
      rw [h.2.2 (⟨f, hf⟩, true) t]
      simp [fractionalSlack]
    have h2 : w' (⟨f, hf⟩, false) (p t) = τ * (C f * vald f t - valn f t) := by
      rw [h.2.2 (⟨f, hf⟩, false) t]
      simp [fractionalSlack]
    rw [hwn f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      h1, h2]
    field_simp
    ring
  · rw [hwd f hf, h.2.2 (⟨f, hf⟩, true) t]
    simp [fractionalSlack]
  · rw [hwd f hf]
    exact h.2.1 (⟨f, hf⟩, true) x hx
  · have h1 : 0 ≤ w' (⟨f, hf⟩, false) x := h.2.1 (⟨f, hf⟩, false) x hx
    rw [hwn f hf, hwd f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub]
    rw [← mul_assoc τ τ⁻¹, mul_inv_cancel₀ hτ, one_mul]
    linarith

namespace Proof

/-- The LP rank of the slack matrix of a fractional problem is at most `r` if and only if the
problem has an LP formulation with `r` inequalities in some `ℝ^d`. -/
theorem lpRank_fractionalSlack_le_iff (hτ : τ ≠ 0) (valn vald : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ) (r : ℕ) :
    lpRank (fractionalSlack τ valn vald C Sd) ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
        (p : Sol → Fin d → ℝ) (wn wd : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsFractionalLPFormulation τ valn vald C Sd L s p wn wd := by
  rw [formulation_complexity]
  constructor
  · rintro ⟨d, L, s, p, w', h⟩
    obtain ⟨wn, wd, hw⟩ := lpFormulation_toFractional hτ h
    exact ⟨d, L, s, p, wn, wd, hw⟩
  · rintro ⟨d, L, s, p, wn, wd, h⟩
    exact ⟨d, L, s, p, _, h.toMatrix⟩

/-- The SDP rank of the slack matrix of a fractional problem is at most `r` if and only if the
problem has an SDP formulation of size `r` in some `ℝ^d`. -/
theorem sdpRank_fractionalSlack_le_iff (hτ : τ ≠ 0) (valn vald : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ) (r : ℕ) :
    sdpRank (fractionalSlack τ valn vald C Sd) ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
        (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
        (wn wd : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsFractionalSDPFormulation τ valn vald C Sd L G p wn wd := by
  rw [sdp_formulation_complexity]
  constructor
  · rintro ⟨d, L, G, p, w', h⟩
    obtain ⟨wn, wd, hw⟩ := sdpFormulation_toFractional hτ h
    exact ⟨d, L, G, p, wn, wd, hw⟩
  · rintro ⟨d, L, G, p, wn, wd, h⟩
    exact ⟨d, L, G, p, _, h.toMatrix⟩

/-- **The factorization theorem for fractional problems, LP case.** -/
theorem fcFracLP_eq (hτ : τ ≠ 0) (valn vald : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    fcFracLP τ valn vald C Sd = lpRank (fractionalSlack τ valn vald C Sd) := by
  refine le_antisymm (enat_le_of_forall_nat fun r hr => ?_) (le_iInf₂ fun r hr => ?_)
  · exact iInf₂_le r ((lpRank_fractionalSlack_le_iff hτ valn vald C Sd r).mp hr)
  · exact (lpRank_fractionalSlack_le_iff hτ valn vald C Sd r).mpr hr

/-- **The factorization theorem for fractional problems, SDP case.** -/
theorem fcFracSDP_eq (hτ : τ ≠ 0) (valn vald : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    fcFracSDP τ valn vald C Sd = sdpRank (fractionalSlack τ valn vald C Sd) := by
  refine le_antisymm (enat_le_of_forall_nat fun r hr => ?_) (le_iInf₂ fun r hr => ?_)
  · exact iInf₂_le r ((sdpRank_fractionalSlack_le_iff hτ valn vald C Sd r).mp hr)
  · exact (sdpRank_fractionalSlack_le_iff hτ valn vald C Sd r).mpr hr

end Proof

end Lemmata.StrongReductions

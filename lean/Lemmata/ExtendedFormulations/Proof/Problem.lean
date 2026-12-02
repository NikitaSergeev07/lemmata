module

public import Lemmata.ExtendedFormulations.Defs.Problem
public import Lemmata.ExtendedFormulations.Proof.Reduction
public import Lemmata.ExtendedFormulations.Proof.SDPFormulation
public import Lemmata.ExtendedFormulations.Proof.PSDExtension

@[expose] public section

/-!
# Formulation complexity and reductions of optimization problems

A formulation of an optimization problem is a formulation of its slack matrix, so the LP
formulation complexity is the LP rank of the slack matrix and the SDP formulation complexity is
its SDP rank. For any linear encoding of the problem they are the extension complexities of a
pair of sets. A reduction between two problems relates their slack matrices and so bounds the
formulation complexity of the first problem by that of the second.
-/

namespace Lemmata.ExtendedFormulations

open Matrix

variable {Inst Sol Inst₁ Sol₁ Inst₂ Sol₂ V E κ : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E]
variable {τ : ℝ} {val : Inst → Sol → ℝ} {C Sd : Inst → ℝ}

/-- An LP formulation of a problem is an LP formulation of its slack matrix. -/
theorem IsLPFormulationOf.toMatrix {L : AffineSubspace ℝ V} {s : κ → V →ᵃ[ℝ] ℝ} {p : Sol → V}
    {w : Inst → V →ᵃ[ℝ] ℝ} (h : IsLPFormulationOf τ val C Sd L s p w) :
    IsLPFormulation (problemSlack τ val C Sd) L s p
      (fun f => τ • (AffineMap.const ℝ V (C f) - w f)) := by
  refine ⟨h.1, fun f x hx => ?_, fun f t => ?_⟩
  · have h1 := (h.2 f f.2).2 x hx
    simp only [AffineMap.coe_smul, AffineMap.coe_sub, Pi.smul_apply, Pi.sub_apply,
      AffineMap.const_apply, smul_eq_mul, mul_sub]
    linarith
  · simp [problemSlack, (h.2 f f.2).1 t]

/-- An LP formulation of the slack matrix of a problem gives an LP formulation of the problem in
the same polyhedron with the same points. -/
theorem IsLPFormulation.toProblem (hτ : τ ≠ 0) {L : AffineSubspace ℝ V} {s : κ → V →ᵃ[ℝ] ℝ}
    {p : Sol → V} {w' : {f : Inst // IsSoundInstance τ val Sd f} → V →ᵃ[ℝ] ℝ}
    (h : IsLPFormulation (problemSlack τ val C Sd) L s p w') :
    ∃ w : Inst → V →ᵃ[ℝ] ℝ, IsLPFormulationOf τ val C Sd L s p w := by
  classical
  let w : Inst → V →ᵃ[ℝ] ℝ := fun f => if hf : IsSoundInstance τ val Sd f then
    AffineMap.const ℝ V (C f) - τ⁻¹ • w' ⟨f, hf⟩ else 0
  have hw : ∀ f (hf : IsSoundInstance τ val Sd f),
      w f = AffineMap.const ℝ V (C f) - τ⁻¹ • w' ⟨f, hf⟩ := fun f hf => by
    change (if hf : IsSoundInstance τ val Sd f then
      AffineMap.const ℝ V (C f) - τ⁻¹ • w' ⟨f, hf⟩ else 0) = _
    split_ifs
    rfl
  refine ⟨w, h.1, fun f hf => ⟨fun t => ?_, ?_⟩⟩
  · have h1 : w' ⟨f, hf⟩ (p t) = τ * (C f - val f t) := h.2.2 ⟨f, hf⟩ t
    rw [hw f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      AffineMap.const_apply, smul_eq_mul, h1]
    field_simp
    ring
  · intro x hx
    have h1 : 0 ≤ w' ⟨f, hf⟩ x := h.2.1 ⟨f, hf⟩ x hx
    rw [hw f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      AffineMap.const_apply, smul_eq_mul, mul_sub]
    rw [← mul_assoc, mul_inv_cancel₀ hτ, one_mul]
    linarith

/-- An SDP formulation of a problem is an SDP formulation of its slack matrix. -/
theorem IsSDPFormulationOf.toMatrix {L : AffineSubspace ℝ V} {G : V →ᵃ[ℝ] Matrix κ κ ℝ}
    {p : Sol → V} {w : Inst → V →ᵃ[ℝ] ℝ} (h : IsSDPFormulationOf τ val C Sd L G p w) :
    IsSDPFormulation (problemSlack τ val C Sd) L G p
      (fun f => τ • (AffineMap.const ℝ V (C f) - w f)) := by
  refine ⟨h.1, fun f x hx => ?_, fun f t => ?_⟩
  · have h1 := (h.2 f f.2).2 x hx
    simp only [AffineMap.coe_smul, AffineMap.coe_sub, Pi.smul_apply, Pi.sub_apply,
      AffineMap.const_apply, smul_eq_mul, mul_sub]
    linarith
  · simp [problemSlack, (h.2 f f.2).1 t]

/-- An SDP formulation of the slack matrix of a problem gives an SDP formulation of the problem in
the same spectrahedron with the same points. -/
theorem IsSDPFormulation.toProblem (hτ : τ ≠ 0) {L : AffineSubspace ℝ V}
    {G : V →ᵃ[ℝ] Matrix κ κ ℝ} {p : Sol → V}
    {w' : {f : Inst // IsSoundInstance τ val Sd f} → V →ᵃ[ℝ] ℝ}
    (h : IsSDPFormulation (problemSlack τ val C Sd) L G p w') :
    ∃ w : Inst → V →ᵃ[ℝ] ℝ, IsSDPFormulationOf τ val C Sd L G p w := by
  classical
  let w : Inst → V →ᵃ[ℝ] ℝ := fun f => if hf : IsSoundInstance τ val Sd f then
    AffineMap.const ℝ V (C f) - τ⁻¹ • w' ⟨f, hf⟩ else 0
  have hw : ∀ f (hf : IsSoundInstance τ val Sd f),
      w f = AffineMap.const ℝ V (C f) - τ⁻¹ • w' ⟨f, hf⟩ := fun f hf => by
    change (if hf : IsSoundInstance τ val Sd f then
      AffineMap.const ℝ V (C f) - τ⁻¹ • w' ⟨f, hf⟩ else 0) = _
    split_ifs
    rfl
  refine ⟨w, h.1, fun f hf => ⟨fun t => ?_, ?_⟩⟩
  · have h1 : w' ⟨f, hf⟩ (p t) = τ * (C f - val f t) := h.2.2 ⟨f, hf⟩ t
    rw [hw f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      AffineMap.const_apply, smul_eq_mul, h1]
    field_simp
    ring
  · intro x hx
    have h1 : 0 ≤ w' ⟨f, hf⟩ x := h.2.1 ⟨f, hf⟩ x hx
    rw [hw f hf]
    simp only [AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      AffineMap.const_apply, smul_eq_mul, mul_sub]
    rw [← mul_assoc, mul_inv_cancel₀ hτ, one_mul]
    linarith

namespace Proof

/-- For a sign `τ ≠ 0`, the LP rank of the slack matrix of an optimization problem is at most `r`
if and only if the problem has an LP formulation with `r` inequalities in some `ℝ^d`. -/
theorem lpRank_problemSlack_le_iff (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (r : ℕ) :
    lpRank (problemSlack τ val C Sd) ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
        (p : Sol → Fin d → ℝ) (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsLPFormulationOf τ val C Sd L s p w := by
  rw [formulation_complexity]
  constructor
  · rintro ⟨d, L, s, p, w', h⟩
    obtain ⟨w, hw⟩ := h.toProblem hτ
    exact ⟨d, L, s, p, w, hw⟩
  · rintro ⟨d, L, s, p, w, h⟩
    exact ⟨d, L, s, p, _, h.toMatrix⟩

/-- For a sign `τ ≠ 0`, the SDP rank of the slack matrix of an optimization problem is at most
`r` if and only if the problem has an SDP formulation of size `r` in some `ℝ^d`. -/
theorem sdpRank_problemSlack_le_iff (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (r : ℕ) :
    sdpRank (problemSlack τ val C Sd) ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
        (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
        (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulationOf τ val C Sd L G p w := by
  rw [sdp_formulation_complexity]
  constructor
  · rintro ⟨d, L, G, p, w', h⟩
    obtain ⟨w, hw⟩ := h.toProblem hτ
    exact ⟨d, L, G, p, w, hw⟩
  · rintro ⟨d, L, G, p, w, h⟩
    exact ⟨d, L, G, p, _, h.toMatrix⟩

/-- **The factorization theorem for formulation complexity, LP case.** For a sign `τ ≠ 0`, the LP
formulation complexity of an optimization problem is the LP rank of its slack matrix. -/
theorem fcLP_eq (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    fcLP τ val C Sd = lpRank (problemSlack τ val C Sd) := by
  refine le_antisymm (enat_le_of_forall_nat fun r hr => ?_) (le_iInf₂ fun r hr => ?_)
  · exact iInf₂_le r ((lpRank_problemSlack_le_iff hτ val C Sd r).mp hr)
  · exact (lpRank_problemSlack_le_iff hτ val C Sd r).mpr hr

/-- **The factorization theorem for formulation complexity, SDP case.** For a sign `τ ≠ 0`, the
SDP formulation complexity of an optimization problem is the SDP rank of its slack matrix. -/
theorem fcSDP_eq (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    fcSDP τ val C Sd = sdpRank (problemSlack τ val C Sd) := by
  refine le_antisymm (enat_le_of_forall_nat fun r hr => ?_) (le_iInf₂ fun r hr => ?_)
  · exact iInf₂_le r ((sdpRank_problemSlack_le_iff hτ val C Sd r).mp hr)
  · exact (sdpRank_problemSlack_le_iff hτ val C Sd r).mpr hr

/-- The LP formulation complexity is at most `r` exactly when there is an LP formulation with `r`
inequalities. -/
theorem fcLP_le_iff (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) (r : ℕ) :
    fcLP τ val C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
        (p : Sol → Fin d → ℝ) (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsLPFormulationOf τ val C Sd L s p w := by
  rw [fcLP_eq hτ]
  exact lpRank_problemSlack_le_iff hτ val C Sd r

/-- The SDP formulation complexity is at most `r` exactly when there is an SDP formulation of
size `r`. -/
theorem fcSDP_le_iff (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) (r : ℕ) :
    fcSDP τ val C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
        (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
        (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulationOf τ val C Sd L G p w := by
  rw [fcSDP_eq hτ]
  exact sdpRank_problemSlack_le_iff hτ val C Sd r

/-- An LP formulation in any space bounds the LP formulation complexity by its number of
inequalities. -/
theorem fcLP_le_card (hτ : τ ≠ 0) [Fintype κ] {L : AffineSubspace ℝ V} {s : κ → V →ᵃ[ℝ] ℝ}
    {p : Sol → V} {w : Inst → V →ᵃ[ℝ] ℝ} (h : IsLPFormulationOf τ val C Sd L s p w) :
    fcLP τ val C Sd ≤ Fintype.card κ := by
  rw [fcLP_eq hτ]
  exact h.toMatrix.lpRank_le

/-- An SDP formulation in any space bounds the SDP formulation complexity by its size. -/
theorem fcSDP_le_card (hτ : τ ≠ 0) [Fintype κ] {L : AffineSubspace ℝ V}
    {G : V →ᵃ[ℝ] Matrix κ κ ℝ} {p : Sol → V} {w : Inst → V →ᵃ[ℝ] ℝ}
    (h : IsSDPFormulationOf τ val C Sd L G p w) : fcSDP τ val C Sd ≤ Fintype.card κ := by
  rw [fcSDP_eq hτ]
  exact h.toMatrix.sdpRank_le

/-- The slack matrix of a problem with a linear encoding is the slack matrix of the encoded
solutions with respect to the completeness guarantees. -/
theorem problemSlack_eq_slackMatrix (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ)
    (hw : ∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s) :
    problemSlack τ val C Sd = slackMatrix
      (fun f : {f : Inst // IsSoundInstance τ val Sd f} =>
        τ • (AffineMap.const ℝ E (C f.1) - w f.1)) p := by
  ext f s
  simp [problemSlack, slackMatrix, hw f.1 f.2 s]

/-- The set on which all completeness guarantees hold, through the slack functions. -/
theorem guaranteeSet_eq (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (w : Inst → E →ᵃ[ℝ] ℝ) :
    {x : E | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} =
      {x | ∀ f : {f : Inst // IsSoundInstance τ val Sd f},
        0 ≤ (τ • (AffineMap.const ℝ E (C f.1) - w f.1)) x} := by
  ext x
  simp only [Set.mem_ofPred_eq, AffineMap.coe_smul, AffineMap.coe_sub, Pi.smul_apply,
    Pi.sub_apply, AffineMap.const_apply, smul_eq_mul, mul_sub, sub_nonneg, Subtype.forall]

/-- **Encodings, for the ranks.** For a linear encoding of an optimization problem in a
finite-dimensional space, the LP rank of the slack matrix is the extension complexity of the pair
formed by the convex hull of the encoded solutions and the set on which all completeness
guarantees hold, and the SDP rank is the semidefinite extension complexity of this pair. -/
theorem problemSlack_encoding [FiniteDimensional ℝ E] (τ : ℝ) (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ) (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ)
    (hw : ∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s) :
    lpRank (problemSlack τ val C Sd) =
        xcPair (convexHull ℝ (Set.range p))
          {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} ∧
      sdpRank (problemSlack τ val C Sd) =
        xcPSDPair (convexHull ℝ (Set.range p))
          {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} := by
  rw [problemSlack_eq_slackMatrix τ val C Sd p w hw, guaranteeSet_eq τ val C Sd w]
  exact ⟨(sandwich _ _).symm, (psd_sandwich _ _).symm⟩

/-- **Formulation complexity through an encoding.** For a sign `τ ≠ 0` and a linear encoding of
an optimization problem in a finite-dimensional space, the LP formulation complexity is the
extension complexity of the pair formed by the convex hull of the encoded solutions and the set
on which all completeness guarantees hold, and the SDP formulation complexity is the
semidefinite extension complexity of this pair. -/
theorem problem_encoding [FiniteDimensional ℝ E] (hτ : τ ≠ 0) (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ) (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ)
    (hw : ∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s) :
    fcLP τ val C Sd =
        xcPair (convexHull ℝ (Set.range p))
          {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} ∧
      fcSDP τ val C Sd =
        xcPSDPair (convexHull ℝ (Set.range p))
          {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} := by
  rw [fcLP_eq hτ, fcSDP_eq hτ]
  exact problemSlack_encoding τ val C Sd p w hw

/-- **Exact formulations.** If, in addition, the completeness guarantees describe the convex hull
of the encoded solutions, then the LP formulation complexity is the extension complexity of this
convex hull and the SDP formulation complexity is its semidefinite extension complexity. -/
theorem problem_exact [FiniteDimensional ℝ E] (hτ : τ ≠ 0) (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ) (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ)
    (hw : ∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s)
    (hP : convexHull ℝ (Set.range p) =
      {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f}) :
    fcLP τ val C Sd = xc (convexHull ℝ (Set.range p)) ∧
      fcSDP τ val C Sd = xcPSD (convexHull ℝ (Set.range p)) := by
  obtain ⟨h1, h2⟩ := problem_encoding hτ val C Sd p w hw
  rw [← hP] at h1 h2
  rw [h1, h2, xcPair_self, xcPSDPair_self]
  exact ⟨rfl, rfl⟩

/-- The slack matrix of the first problem of a reduction with distortion. -/
theorem problemSlack_eq_of_reduction (τ₁ τ₂ : ℝ) (val₁ : Inst₁ → Sol₁ → ℝ)
    (C₁ Sd₁ : Inst₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (N₁ N₂ : Matrix Inst₁ Sol₁ ℝ)
    (h : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f → IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s)) * N₁ f s + N₂ f s) :
    problemSlack τ₁ val₁ C₁ Sd₁ =
      ((problemSlack τ₂ val₂ C₂ Sd₂).submatrix (fun f => ⟨inst f.1, (h f.1 f.2).1⟩) sol) ⊙
        (N₁.submatrix Subtype.val id) + N₂.submatrix Subtype.val id := by
  ext f s
  exact (h f.1 f.2).2 s

/-- **Reductions with distortion, for the ranks.** Let instances and solutions of a first problem
be mapped to those of a second one, so that instances satisfying the first soundness guarantee
are mapped to instances satisfying the second, and on these instances the slack of the first
problem is the slack of the second times `N₁` plus `N₂`. Then the LP rank of the first slack
matrix is at most `rank_LP N₂ + rank_LP N₁ + rank₊ N₁` times that of the second, and its SDP
rank is at most `rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁` times that of the second. -/
theorem problemSlack_reduction (τ₁ τ₂ : ℝ) (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂)
    (N₁ N₂ : Matrix Inst₁ Sol₁ ℝ)
    (h : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f → IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s)) * N₁ f s + N₂ f s) :
    lpRank (problemSlack τ₁ val₁ C₁ Sd₁) ≤
        lpRank N₂ + lpRank N₁ + nonnegRank N₁ * lpRank (problemSlack τ₂ val₂ C₂ Sd₂) ∧
      sdpRank (problemSlack τ₁ val₁ C₁ Sd₁) ≤
        sdpRank N₂ + sdpRank N₁ + psdRank N₁ * sdpRank (problemSlack τ₂ val₂ C₂ Sd₂) := by
  rw [problemSlack_eq_of_reduction τ₁ τ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ inst sol N₁ N₂ h]
  constructor
  · refine (lpRank_reduction _ _ _ _ _).trans ?_
    exact add_le_add (add_le_add (lpRank_submatrix_le N₂ _ _) (lpRank_submatrix_le N₁ _ _))
      (mul_le_mul' (nonnegRank_submatrix_le N₁ _ _) le_rfl)
  · refine (sdpRank_reduction _ _ _ _ _).trans ?_
    exact add_le_add (add_le_add (sdpRank_submatrix_le N₂ _ _) (sdpRank_submatrix_le N₁ _ _))
      (mul_le_mul' (psdRank_submatrix_le N₁ _ _) le_rfl)

/-- **Reductions with distortion.** For signs `τ₁, τ₂ ≠ 0`, a reduction with distortion matrices
`N₁` and `N₂` bounds the formulation complexities:
`fc_LP 𝒫₁ ≤ rank_LP N₂ + rank_LP N₁ + rank₊ N₁ * fc_LP 𝒫₂` and
`fc_SDP 𝒫₁ ≤ rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁ * fc_SDP 𝒫₂`. -/
theorem problem_reduction {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (val₁ : Inst₁ → Sol₁ → ℝ)
    (C₁ Sd₁ : Inst₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (N₁ N₂ : Matrix Inst₁ Sol₁ ℝ)
    (h : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f → IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s)) * N₁ f s + N₂ f s) :
    fcLP τ₁ val₁ C₁ Sd₁ ≤ lpRank N₂ + lpRank N₁ + nonnegRank N₁ * fcLP τ₂ val₂ C₂ Sd₂ ∧
      fcSDP τ₁ val₁ C₁ Sd₁ ≤
        sdpRank N₂ + sdpRank N₁ + psdRank N₁ * fcSDP τ₂ val₂ C₂ Sd₂ := by
  rw [fcLP_eq hτ₁, fcLP_eq hτ₂, fcSDP_eq hτ₁, fcSDP_eq hτ₂]
  exact problemSlack_reduction τ₁ τ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ inst sol N₁ N₂ h

/-- **Affine reductions, for the ranks.** Let the objective of every instance of a first problem
that satisfies its soundness guarantee be a nonnegative combination of the objectives of finitely
many instances of a second problem that satisfy the second soundness guarantee, evaluated at
convex combinations of finitely many solutions, plus a shift `μ f`; and let the completeness
guarantees satisfy the same relation as an inequality. Then the LP rank and the SDP rank of the
first slack matrix are at most those of the second. -/
theorem problemSlack_affine_reduction (τ₁ τ₂ : ℝ) (val₁ : Inst₁ → Sol₁ → ℝ)
    (C₁ Sd₁ : Inst₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ)
    (A : Inst₁ → Finset Inst₂) (B : Sol₁ → Finset Sol₂) (b : Inst₁ → Inst₂ → ℝ)
    (a : Sol₁ → Sol₂ → ℝ) (μ : Inst₁ → ℝ)
    (ha : ∀ s, (∀ u ∈ B s, 0 ≤ a s u) ∧ ∑ u ∈ B s, a s u = 1)
    (h : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      (∀ g ∈ A f, IsSoundInstance τ₂ val₂ Sd₂ g ∧ 0 ≤ b f g) ∧
      (∀ s, τ₁ * val₁ f s =
        ∑ g ∈ A f, ∑ u ∈ B s, b f g * a s u * (τ₂ * val₂ g u) + μ f) ∧
      ∑ g ∈ A f, b f g * (τ₂ * C₂ g) + μ f ≤ τ₁ * C₁ f) :
    lpRank (problemSlack τ₁ val₁ C₁ Sd₁) ≤ lpRank (problemSlack τ₂ val₂ C₂ Sd₂) ∧
      sdpRank (problemSlack τ₁ val₁ C₁ Sd₁) ≤ sdpRank (problemSlack τ₂ val₂ C₂ Sd₂) := by
  classical
  set A' : {f : Inst₁ // IsSoundInstance τ₁ val₁ Sd₁ f} →
      Finset {g : Inst₂ // IsSoundInstance τ₂ val₂ Sd₂ g} :=
    fun f => (A f.1).subtype (IsSoundInstance τ₂ val₂ Sd₂) with hA'
  set R : Matrix {f : Inst₁ // IsSoundInstance τ₁ val₁ Sd₁ f}
      {g : Inst₂ // IsSoundInstance τ₂ val₂ Sd₂ g} ℝ := fun f g => b f.1 g.1 with hR
  set Cm : Matrix Sol₂ Sol₁ ℝ := fun u s => a s u with hCm
  set t : {f : Inst₁ // IsSoundInstance τ₁ val₁ Sd₁ f} → ℝ :=
    fun f => τ₁ * C₁ f.1 - (∑ g ∈ A f.1, b f.1 g * (τ₂ * C₂ g) + μ f.1) with ht
  have hRnn : ∀ f, ∀ g ∈ A' f, 0 ≤ R f g := fun f g hg =>
    ((h f.1 f.2).1 g.1 (Finset.mem_subtype.mp hg)).2
  have hCnn : ∀ s, ∀ u ∈ B s, 0 ≤ Cm u s := fun s u hu => (ha s).1 u hu
  have hsum : ∀ s, ∑ u ∈ B s, Cm u s = 1 := fun s => (ha s).2
  have htnn : ∀ f, 0 ≤ t f := fun f => sub_nonneg.mpr (h f.1 f.2).2.2
  have key : ∀ f s, problemSlack τ₁ val₁ C₁ Sd₁ f s =
      ∑ g ∈ A' f, ∑ u ∈ B s, R f g * problemSlack τ₂ val₂ C₂ Sd₂ g u * Cm u s + t f := by
    intro f s
    have e1 : ∑ g ∈ A' f, ∑ u ∈ B s, R f g * problemSlack τ₂ val₂ C₂ Sd₂ g u * Cm u s =
        ∑ g ∈ A f.1, ∑ u ∈ B s, b f.1 g * (τ₂ * (C₂ g - val₂ g u)) * a s u :=
      Finset.sum_subtype_of_mem
        (fun g => ∑ u ∈ B s, b f.1 g * (τ₂ * (C₂ g - val₂ g u)) * a s u)
        (fun g hg => ((h f.1 f.2).1 g hg).1)
    have e2 : ∀ g ∈ A f.1, ∑ u ∈ B s, b f.1 g * (τ₂ * (C₂ g - val₂ g u)) * a s u =
        b f.1 g * (τ₂ * C₂ g) - ∑ u ∈ B s, b f.1 g * a s u * (τ₂ * val₂ g u) := by
      intro g _
      have e3 : ∀ u ∈ B s, b f.1 g * (τ₂ * (C₂ g - val₂ g u)) * a s u =
          b f.1 g * (τ₂ * C₂ g) * a s u - b f.1 g * a s u * (τ₂ * val₂ g u) :=
        fun u _ => by ring
      rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, ← Finset.mul_sum, (ha s).2, mul_one]
    rw [e1, Finset.sum_congr rfl e2, Finset.sum_sub_distrib]
    have e4 := (h f.1 f.2).2.1 s
    change τ₁ * (C₁ f.1 - val₁ f.1 s) = _
    simp only [ht]
    linarith
  exact ⟨lpRank_affine_combination _ _ A' B R Cm t hRnn hCnn hsum htnn key,
    sdpRank_affine_combination _ _ A' B R Cm t hRnn hCnn hsum htnn key⟩

/-- **Affine reductions.** For signs `τ₁, τ₂ ≠ 0`, an affine reduction from a first problem to a
second one bounds the LP and the SDP formulation complexity of the first by those of the
second. -/
theorem affine_reduction {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (val₁ : Inst₁ → Sol₁ → ℝ)
    (C₁ Sd₁ : Inst₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ)
    (A : Inst₁ → Finset Inst₂) (B : Sol₁ → Finset Sol₂) (b : Inst₁ → Inst₂ → ℝ)
    (a : Sol₁ → Sol₂ → ℝ) (μ : Inst₁ → ℝ)
    (ha : ∀ s, (∀ u ∈ B s, 0 ≤ a s u) ∧ ∑ u ∈ B s, a s u = 1)
    (h : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      (∀ g ∈ A f, IsSoundInstance τ₂ val₂ Sd₂ g ∧ 0 ≤ b f g) ∧
      (∀ s, τ₁ * val₁ f s =
        ∑ g ∈ A f, ∑ u ∈ B s, b f g * a s u * (τ₂ * val₂ g u) + μ f) ∧
      ∑ g ∈ A f, b f g * (τ₂ * C₂ g) + μ f ≤ τ₁ * C₁ f) :
    fcLP τ₁ val₁ C₁ Sd₁ ≤ fcLP τ₂ val₂ C₂ Sd₂ ∧
      fcSDP τ₁ val₁ C₁ Sd₁ ≤ fcSDP τ₂ val₂ C₂ Sd₂ := by
  rw [fcLP_eq hτ₁, fcLP_eq hτ₂, fcSDP_eq hτ₁, fcSDP_eq hτ₂]
  exact problemSlack_affine_reduction τ₁ τ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ A B b a μ ha h

/-- **Reductions by maps, for the ranks.** Let instances and solutions of a first problem be
mapped to those of a second one, so that instances satisfying the first soundness guarantee are
mapped to instances satisfying the second, and on these instances the slack of the first problem
is a nonnegative multiple `ρ f` of the slack of the second plus a nonnegative number `σ f`. Then
the LP rank and the SDP rank of the first slack matrix are at most those of the second. -/
theorem problemSlack_map_reduction (τ₁ τ₂ : ℝ) (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂)
    (ρ σ : Inst₁ → ℝ)
    (h : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧ 0 ≤ ρ f ∧ 0 ≤ σ f ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        ρ f * (τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s))) + σ f) :
    lpRank (problemSlack τ₁ val₁ C₁ Sd₁) ≤ lpRank (problemSlack τ₂ val₂ C₂ Sd₂) ∧
      sdpRank (problemSlack τ₁ val₁ C₁ Sd₁) ≤ sdpRank (problemSlack τ₂ val₂ C₂ Sd₂) := by
  set M₂ := problemSlack τ₂ val₂ C₂ Sd₂ with hM₂
  set P : Matrix {f : Inst₁ // IsSoundInstance τ₁ val₁ Sd₁ f} Sol₁ ℝ :=
    M₂.submatrix (fun f => ⟨inst f.1, (h f.1 f.2).1⟩) sol with hP
  set Q : Matrix {f : Inst₁ // IsSoundInstance τ₁ val₁ Sd₁ f} Sol₁ ℝ :=
    fun f s => ρ f.1 * P f s with hQ
  have e : problemSlack τ₁ val₁ C₁ Sd₁ = fun f s => Q f s + σ f.1 := by
    ext f s
    exact (h f.1 f.2).2.2.2 s
  rw [e]
  constructor
  · exact (lpRank_shift_le Q (fun f => σ f.1) (fun f => (h f.1 f.2).2.2.1)).trans
      ((lpRank_scaleRows_le P (fun f => ρ f.1) (fun f => (h f.1 f.2).2.1)).trans
        (lpRank_submatrix_le M₂ _ _))
  · exact (sdpRank_shift_le Q (fun f => σ f.1) (fun f => (h f.1 f.2).2.2.1)).trans
      ((sdpRank_scaleRows_le P (fun f => ρ f.1) (fun f => (h f.1 f.2).2.1)).trans
        (sdpRank_submatrix_le M₂ _ _))

/-- **Reductions by maps.** For signs `τ₁, τ₂ ≠ 0`, a reduction by maps of instances and
solutions that scales and shifts the slack bounds the LP and the SDP formulation complexity of
the first problem by those of the second. -/
theorem map_reduction {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (val₁ : Inst₁ → Sol₁ → ℝ)
    (C₁ Sd₁ : Inst₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (ρ σ : Inst₁ → ℝ)
    (h : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧ 0 ≤ ρ f ∧ 0 ≤ σ f ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        ρ f * (τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s))) + σ f) :
    fcLP τ₁ val₁ C₁ Sd₁ ≤ fcLP τ₂ val₂ C₂ Sd₂ ∧
      fcSDP τ₁ val₁ C₁ Sd₁ ≤ fcSDP τ₂ val₂ C₂ Sd₂ := by
  rw [fcLP_eq hτ₁, fcLP_eq hτ₂, fcSDP_eq hτ₁, fcSDP_eq hτ₂]
  exact problemSlack_map_reduction τ₁ τ₂ val₁ C₁ Sd₁ val₂ C₂ Sd₂ inst sol ρ σ h

/-- **Monotonicity in the guarantees.** For a sign `τ ≠ 0`, the formulation complexities do not
increase when `τ * C` is increased and `τ * Sd` is decreased. -/
theorem fc_mono (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (C₁ Sd₁ C₂ Sd₂ : Inst → ℝ)
    (hC : ∀ f, τ * C₂ f ≤ τ * C₁ f) (hS : ∀ f, τ * Sd₁ f ≤ τ * Sd₂ f) :
    fcLP τ val C₁ Sd₁ ≤ fcLP τ val C₂ Sd₂ ∧ fcSDP τ val C₁ Sd₁ ≤ fcSDP τ val C₂ Sd₂ :=
  map_reduction hτ hτ val C₁ Sd₁ val C₂ Sd₂ id id (fun _ => 1) (fun f => τ * C₁ f - τ * C₂ f)
    fun f hf => ⟨fun s => (hf s).trans (hS f), zero_le_one, sub_nonneg.mpr (hC f),
      fun s => by simp only [id]; ring⟩

/-- **Reduction to a minimization problem.** Let the value of a maximization problem be
`μ - ζ f * cost`, where the cost is that of a minimization problem at the image of the instance
and of the solution, and let the reduction be exact: instances with values at most `s` are
mapped to instances with `ζ f * opt₂ ≥ μ - s`. Then a formulation of the minimization problem
with approximation factor `(μ - s) / (μ - c)` gives one of the same size for the maximization
problem with completeness `c` and soundness `s`. -/
theorem reduction_to_min (val₁ : Inst₁ → Sol₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (opt₂ : Inst₂ → ℝ)
    (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂) (μ : ℝ) (ζ : Inst₁ → ℝ) {c s : ℝ} (hc : c < μ)
    (hs : s < μ) (hζ : ∀ f, 0 ≤ ζ f) (hopt : ∀ g u, opt₂ g ≤ val₂ g u)
    (hval : ∀ f t, val₁ f t = μ - ζ f * val₂ (inst f) (sol t))
    (hexact : ∀ f, (∀ t, val₁ f t ≤ s) → μ - s ≤ ζ f * opt₂ (inst f)) :
    fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
        fcLP (-1) val₂ (fun g => opt₂ g / ((μ - s) / (μ - c))) opt₂ ∧
      fcSDP 1 val₁ (fun _ => c) (fun _ => s) ≤
        fcSDP (-1) val₂ (fun g => opt₂ g / ((μ - s) / (μ - c))) opt₂ := by
  have hρ : 0 < (μ - s) / (μ - c) := div_pos (by linarith) (by linarith)
  refine map_reduction (τ₁ := 1) (τ₂ := -1) one_ne_zero (by norm_num) val₁ _ _ val₂ _ _ inst sol ζ
    (fun f => c - μ + ζ f * opt₂ (inst f) / ((μ - s) / (μ - c))) ?_
  intro f hf
  have hf' : ∀ t, val₁ f t ≤ s := fun t => by simpa using hf t
  refine ⟨fun u => by simpa using hopt (inst f) u, hζ f, ?_, fun t => ?_⟩
  · have h1 := hexact f hf'
    have h2 : (μ - s) / ((μ - s) / (μ - c)) = μ - c := by
      have : μ - s ≠ 0 := by linarith
      have : μ - c ≠ 0 := by linarith
      field_simp
    have h3 := div_le_div_of_nonneg_right h1 hρ.le
    rw [h2] at h3
    linarith
  · rw [hval]
    ring

/-- **Reduction to a maximization problem.** Let the value of a maximization problem be
`ζ f * value - μ`, where the value is that of a second maximization problem at the image of the
instance and of the solution, and let the reduction be exact: instances with values at most `s`
are mapped to instances with `ζ f * opt₂ ≤ μ + s`. Then a formulation of the second problem with
approximation factor `(μ + c) / (μ + s)` gives one of the same size for the first problem with
completeness `c` and soundness `s`. -/
theorem reduction_to_max (val₁ : Inst₁ → Sol₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (opt₂ : Inst₂ → ℝ)
    (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂) (μ : ℝ) (ζ : Inst₁ → ℝ) {c s : ℝ}
    (hc : 0 ≤ μ + c) (hs : 0 < μ + s) (hζ : ∀ f, 0 ≤ ζ f) (hopt : ∀ g u, val₂ g u ≤ opt₂ g)
    (hval : ∀ f t, val₁ f t = ζ f * val₂ (inst f) (sol t) - μ)
    (hexact : ∀ f, (∀ t, val₁ f t ≤ s) → ζ f * opt₂ (inst f) ≤ μ + s) :
    fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
        fcLP 1 val₂ (fun g => (μ + c) / (μ + s) * opt₂ g) opt₂ ∧
      fcSDP 1 val₁ (fun _ => c) (fun _ => s) ≤
        fcSDP 1 val₂ (fun g => (μ + c) / (μ + s) * opt₂ g) opt₂ := by
  have hρ : 0 ≤ (μ + c) / (μ + s) := div_nonneg hc hs.le
  refine map_reduction (τ₁ := 1) (τ₂ := 1) one_ne_zero one_ne_zero val₁ _ _ val₂ _ _ inst sol ζ
    (fun f => c + μ - ζ f * ((μ + c) / (μ + s) * opt₂ (inst f))) ?_
  intro f hf
  have hf' : ∀ t, val₁ f t ≤ s := fun t => by simpa using hf t
  refine ⟨fun u => by simpa using hopt (inst f) u, hζ f, ?_, fun t => ?_⟩
  · have h1 := hexact f hf'
    have h2 : (μ + c) / (μ + s) * (μ + s) = μ + c := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hρ
    rw [h2] at h3
    have e : ζ f * ((μ + c) / (μ + s) * opt₂ (inst f)) =
        (μ + c) / (μ + s) * (ζ f * opt₂ (inst f)) := by ring
    rw [e]
    linarith
  · rw [hval]
    ring

end Proof

end Lemmata.ExtendedFormulations

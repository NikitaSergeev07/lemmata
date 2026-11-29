module

public import Lemmata.FWStrongConvexLB.Lower

@[expose] public section

/-!
# Ellipsoids (Corollary 17)

A continuous linear equivalence `Φ` maps Frank–Wolfe runs with exact line search for `g ∘ Φ` over
`Φ⁻¹(C)` to runs for `g` over `C`: gradients transform by the chain rule, the linear minimization
oracle by the change of variables `z = Φ⁻¹ y`, and the line search is unchanged. The lower bound on
the unit ball therefore transfers to every ellipsoid.
-/

namespace Lemmata.FWStrongConvexLB

open scoped InnerProductSpace
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Runs with exact line search commute with continuous linear equivalences. -/
theorem linear_run (Φ : E ≃L[ℝ] F) {C : Set F} {g : F → ℝ}
    (hg : ∀ y, DifferentiableAt ℝ g y) {x v : ℕ → E} {γ : ℕ → ℝ}
    (hrun : IsELSRun (Φ ⁻¹' C) (fun y => g (Φ y)) x v γ) :
    IsELSRun C g (fun t => Φ (x t)) (fun t => Φ (v t)) γ := by
  have hchain : ∀ y w : E, fderiv ℝ (fun y => g (Φ y)) y w = fderiv ℝ g (Φ y) (Φ w) := by
    intro y w
    have h := (hg (Φ y)).hasFDerivAt.comp y Φ.hasFDerivAt
    rw [show (fun y => g (Φ y)) = g ∘ Φ from rfl, h.fderiv]
    rfl
  have hline : ∀ (y z : E) (a : ℝ), Φ y + a • (Φ z - Φ y) = Φ (y + a • (z - y)) := by
    intro y z a
    rw [map_add, map_smul, map_sub]
  obtain ⟨⟨hx0, hstep⟩, hls⟩ := hrun
  refine ⟨⟨hx0, fun t => ?_⟩, fun t s hs => ?_⟩
  · obtain ⟨hv, hmin, hγ, hx⟩ := hstep t
    refine ⟨hv, fun y hy => ?_, hγ, ?_⟩
    · have hz : Φ.symm y ∈ Φ ⁻¹' C := by
        show Φ (Φ.symm y) ∈ C
        rw [ContinuousLinearEquiv.apply_symm_apply]; exact hy
      have h1 := hmin _ hz
      rw [hchain, hchain, ContinuousLinearEquiv.apply_symm_apply] at h1
      exact h1
    · simp only
      rw [hx, hline]
  · simp only
    rw [hline, hline]
    exact hls t s hs

end Transfer

theorem differentiableAt_ballObj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p y : F) : DifferentiableAt ℝ (ballObj p) y :=
  ((hasFDerivAt_id y).sub_const p).norm_sq.differentiableAt

namespace Proof

theorem ellipsoid_lower_bound : EllipsoidLowerBound := by
  intro E F _ _ _ _ Φ p q hp hq hpq T
  obtain ⟨u0, hu0, -, hu⟩ := lower_bound p q hp hq hpq T
  refine ⟨Φ.symm u0, ?_, fun x v γ hrun h0 t ht => ?_⟩
  · show Φ (Φ.symm u0) ∈ Metric.closedBall (0 : F) 1
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact hu0
  have hrun' := linear_run Φ (g := ballObj p) (differentiableAt_ballObj p) hrun
  have h0' : (fun t => Φ (x t)) 0 = u0 := by
    simp only [h0, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨-, hgap⟩ := hu _ _ _ hrun' h0' t ht
  unfold ballObj at hgap
  rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at hgap
  exact hgap

end Proof

end Lemmata.FWStrongConvexLB

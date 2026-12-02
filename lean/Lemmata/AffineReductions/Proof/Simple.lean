module

public import Lemmata.AffineReductions.Defs

@[expose] public section

/-!
# Simple reductions

A reduction that maps instances to instances and solutions to solutions, with the value of the
image an affine function of the value, transfers formulations. The guarantees of the second
problem are those of the first, transformed by the same affine function and divided by the factor
by which the reduction changes the size of an instance.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

namespace Proof

variable {Inst₁ Sol₁ Inst₂ Sol₂ : Type*}

/-- **Simple reductions.** Let `β` map the instances and `γ` the solutions of a problem with
sign `τ₁` to those of a problem with sign `τ₂`, with
`val₂ (β f) (γ s) = α · val₁ f s + μ · |f|` and `|β f| = ν · |f|`, where `τ₁ τ₂ α > 0`, and let
`β` map the instances that satisfy the first soundness guarantee to instances that satisfy the
second. Then the formulation complexity of the first problem with completeness guarantee
`c₁ |f|` is at most that of the second with completeness guarantee `(α c₁ + μ) / ν · |g|`. -/
theorem simple_reduction (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (val₁ : Inst₁ → Sol₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (size₁ : Inst₁ → ℝ) (size₂ : Inst₂ → ℝ) (β : Inst₁ → Inst₂)
    (γ : Sol₁ → Sol₂) (α μ ν c₁ : ℝ) (Sd₁ : Inst₁ → ℝ) (Sd₂ : Inst₂ → ℝ)
    (hα : 0 < τ₁ * τ₂ * α) (hν : ν ≠ 0)
    (hval : ∀ f s, val₂ (β f) (γ s) = α * val₁ f s + μ * size₁ f)
    (hsize : ∀ f, size₂ (β f) = ν * size₁ f)
    (hsound : ∀ f, IsSoundInstance τ₁ val₁ Sd₁ f → IsSoundInstance τ₂ val₂ Sd₂ (β f)) :
    fcLP τ₁ val₁ (fun f => c₁ * size₁ f) Sd₁ ≤
        fcLP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g) Sd₂ ∧
      fcSDP τ₁ val₁ (fun f => c₁ * size₁ f) Sd₁ ≤
        fcSDP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g) Sd₂ := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hα
  have hρ : 0 ≤ τ₁ / (τ₂ * α) := by
    have e : τ₁ / (τ₂ * α) = τ₁ * τ₂ * α / (τ₂ * α) ^ 2 := by
      field_simp
    rw [e]
    exact div_nonneg hα.le (sq_nonneg _)
  refine map_reduction τ₁ τ₂ hτ₁ hτ₂ val₁ _ Sd₁ val₂ _ Sd₂ β γ (fun _ => τ₁ / (τ₂ * α))
    (fun _ => 0) fun f hf => ⟨hsound f hf, hρ, le_rfl, fun s => ?_⟩
  rw [hval, hsize]
  field_simp
  ring

/-- **Exact simple reductions.** In the situation of `simple_reduction`, let the first soundness
guarantee be `σ₁ |f|`, and let every solution of the second problem be dominated, on the
instances `β f`, by the image of a solution of the first. Then the second soundness guarantee
can be taken as `(α σ₁ + μ) / ν · |g|`. -/
theorem simple_reduction_exact (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    (val₁ : Inst₁ → Sol₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ) (size₁ : Inst₁ → ℝ)
    (size₂ : Inst₂ → ℝ) (β : Inst₁ → Inst₂) (γ : Sol₁ → Sol₂) (α μ ν c₁ σ₁ : ℝ)
    (hα : 0 < τ₁ * τ₂ * α) (hν : ν ≠ 0)
    (hval : ∀ f s, val₂ (β f) (γ s) = α * val₁ f s + μ * size₁ f)
    (hsize : ∀ f, size₂ (β f) = ν * size₁ f)
    (hexact : ∀ f u, ∃ s, τ₂ * val₂ (β f) u ≤ τ₂ * val₂ (β f) (γ s)) :
    fcLP τ₁ val₁ (fun f => c₁ * size₁ f) (fun f => σ₁ * size₁ f) ≤
        fcLP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g)
          (fun g => (α * σ₁ + μ) / ν * size₂ g) ∧
      fcSDP τ₁ val₁ (fun f => c₁ * size₁ f) (fun f => σ₁ * size₁ f) ≤
        fcSDP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g)
          (fun g => (α * σ₁ + μ) / ν * size₂ g) := by
  refine simple_reduction τ₁ τ₂ hτ₁ hτ₂ val₁ val₂ size₁ size₂ β γ α μ ν c₁ _ _ hα hν hval hsize
    fun f hf u => ?_
  obtain ⟨s, hs⟩ := hexact f u
  have h1 := hf s
  have hpos : 0 ≤ τ₂ * α / τ₁ := by
    have e : τ₂ * α / τ₁ = τ₁ * τ₂ * α / τ₁ ^ 2 := by
      field_simp
    rw [e]
    exact div_nonneg hα.le (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 hpos
  have e1 : τ₂ * α / τ₁ * (τ₁ * val₁ f s) = τ₂ * (α * val₁ f s) := by
    field_simp
  have e2 : τ₂ * α / τ₁ * (τ₁ * (σ₁ * size₁ f)) = τ₂ * (α * (σ₁ * size₁ f)) := by
    field_simp
  rw [e1, e2] at h2
  have e3 : τ₂ * ((α * σ₁ + μ) / ν * size₂ (β f)) =
      τ₂ * (α * (σ₁ * size₁ f)) + τ₂ * (μ * size₁ f) := by
    rw [hsize]
    field_simp
  rw [e3]
  rw [hval] at hs
  linarith

end Proof

end Lemmata.AffineReductions

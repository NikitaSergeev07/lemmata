module

public import Lemmata.VertexCoverLP.Defs

@[expose] public section

/-!
# Reductions between optimization problems

The two forms of the reduction theorem of the paper, from a maximization problem with
completeness `c` and soundness `s` to a minimization problem and to a maximization problem with
an approximation factor. Both are cases of the reduction with a rescaled and shifted slack of the
core.
-/

namespace Lemmata.VertexCoverLP

open Lemmata.ExtendedFormulations

variable {Inst₁ Sol₁ Inst₂ Sol₂ : Type*}

/-- **Reduction to a minimization problem.** Let the value of a maximization problem be
`μ - ζ f * cost`, where the cost is that of a minimization problem at the image of the instance
and of the solution, and let the reduction be exact: instances with optimum at most `s` are
mapped to instances with optimum at least `(μ - s) / ζ f`. Then a linear program for the
minimization problem with approximation factor `(μ - s) / (μ - c)` gives one of the same size for
the maximization problem with completeness `c` and soundness `s`. -/
theorem fc_reduction_max_min (val₁ : Inst₁ → Sol₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ)
    (opt₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂) (μ : ℝ) (ζ : Inst₁ → ℝ)
    {c s : ℝ} (hc : c < μ) (hs : s < μ) (hζ : ∀ f, 0 ≤ ζ f)
    (hopt : ∀ g u, opt₂ g ≤ val₂ g u)
    (hval : ∀ f t, val₁ f t = μ - ζ f * val₂ (inst f) (sol t))
    (hexact : ∀ f, (∀ t, val₁ f t ≤ s) → μ - s ≤ ζ f * opt₂ (inst f)) :
    fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
      fcLP (-1) val₂ (fun g => opt₂ g / ((μ - s) / (μ - c))) opt₂ := by
  have hρ : 0 < (μ - s) / (μ - c) := div_pos (by linarith) (by linarith)
  refine (map_reduction (1 : ℝ) (-1) one_ne_zero (by norm_num) val₁ _ _ val₂ _ _ inst sol ζ
    (fun f => c - μ + ζ f * opt₂ (inst f) / ((μ - s) / (μ - c))) ?_).1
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
instance and of the solution, and let the reduction be exact: instances with optimum at most `s`
are mapped to instances with optimum at most `(μ + s) / ζ f`. Then a linear program for the
second problem with approximation factor `(μ + c) / (μ + s)` gives one of the same size for the
first problem with completeness `c` and soundness `s`. -/
theorem fc_reduction_max_max (val₁ : Inst₁ → Sol₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ)
    (opt₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂) (μ : ℝ) (ζ : Inst₁ → ℝ)
    {c s : ℝ} (hc : 0 ≤ μ + c) (hs : 0 < μ + s) (hζ : ∀ f, 0 ≤ ζ f)
    (hopt : ∀ g u, val₂ g u ≤ opt₂ g)
    (hval : ∀ f t, val₁ f t = ζ f * val₂ (inst f) (sol t) - μ)
    (hexact : ∀ f, (∀ t, val₁ f t ≤ s) → ζ f * opt₂ (inst f) ≤ μ + s) :
    fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
      fcLP 1 val₂ (fun g => (μ + c) / (μ + s) * opt₂ g) opt₂ := by
  have hρ : 0 ≤ (μ + c) / (μ + s) := div_nonneg hc hs.le
  refine (map_reduction (1 : ℝ) 1 one_ne_zero one_ne_zero val₁ _ _ val₂ _ _ inst sol ζ
    (fun f => c + μ - ζ f * ((μ + c) / (μ + s) * opt₂ (inst f))) ?_).1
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

end Lemmata.VertexCoverLP

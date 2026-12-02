module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Bounded multipliers

A finite family of vectors in a real vector space of dimension `D` contains at most `D` vectors
such that every vector of the family is a combination of them with coefficients in `[-1, 1]`.
Take a basis of the span among the vectors of the family, and among all subfamilies of this size
one whose determinant with respect to the basis has the largest absolute value. By Cramer's
rule the coefficient of a vector `w` at the `c`-th vector of the subfamily is the quotient of the
determinant with `w` in the `c`-th place by the largest determinant.
-/

namespace Lemmata.ZeroOnePSD

open Module Submodule

/-- **Bounded multipliers.** A finite family of vectors in a space of dimension `D` has a
subfamily of at most `D` vectors such that every vector of the family is a linear combination of
the subfamily with coefficients of absolute value at most `1`. -/
theorem exists_bounded_multipliers {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (w : ι → V) :
    ∃ (k : ℕ) (f : Fin k → ι), k ≤ finrank ℝ V ∧
      ∀ i, ∃ ν : Fin k → ℝ, (∀ c, |ν c| ≤ 1) ∧ w i = ∑ c, ν c • w (f c) := by
  classical
  obtain ⟨k, f₀, hk, hf₀, hspan, hli⟩ : ∃ (k : ℕ) (f₀ : Fin k → V), k ≤ finrank ℝ V ∧
      (∀ c, f₀ c ∈ Set.range w) ∧ span ℝ (Set.range f₀) = span ℝ (Set.range w) ∧
      LinearIndependent ℝ f₀ := by
    obtain ⟨f₀, h1, h2, h3⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range w)
    exact ⟨_, f₀, Submodule.finrank_le _, h1, h2, h3⟩
  -- the span, with the basis `f₀`
  let e : Basis (Fin k) ℝ (span ℝ (Set.range f₀)) := Basis.span hli
  have he : ∀ c, (e c : V) = f₀ c := fun c => congrArg Subtype.val (Basis.span_apply hli c)
  have hmem : ∀ i, w i ∈ span ℝ (Set.range f₀) := fun i => by
    rw [hspan]
    exact subset_span ⟨i, rfl⟩
  let w' : ι → span ℝ (Set.range f₀) := fun i => ⟨w i, hmem i⟩
  choose g hg using hf₀
  have hwg : w' ∘ g = e := by
    funext c
    exact Subtype.ext ((hg c).trans (he c).symm)
  -- a family of maximal determinant
  have : Nonempty (Fin k → ι) := ⟨g⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : Fin k → ι => |e.det (w' ∘ f)|
  have hpos : 0 < |e.det (w' ∘ f)| := by
    have h1 := hf g
    rw [hwg, e.det_self, abs_one] at h1
    linarith
  have hd : e.det (w' ∘ f) ≠ 0 := abs_pos.mp hpos
  obtain ⟨hli', hsp'⟩ := (e.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hd)
  let b : Basis (Fin k) ℝ (span ℝ (Set.range f₀)) := Basis.mk hli' hsp'.ge
  refine ⟨k, f, hk, fun i => ⟨fun c => b.coord c (w' i), fun c => ?_, ?_⟩⟩
  · have h1 := congrArg (fun φ : span ℝ (Set.range f₀) →ₗ[ℝ] ℝ => φ (w' i))
      (e.det_smul_mk_coord_eq_det_update hli' hsp'.ge c)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply] at h1
    have h2 : Function.update (w' ∘ f) c (w' i) = w' ∘ Function.update f c i :=
      (Function.comp_update w' f c i).symm
    have h3 := hf (Function.update f c i)
    change e.det (w' ∘ f) * b.coord c (w' i) = _ at h1
    rw [h2] at h1
    have h4 : |e.det (w' ∘ f)| * |b.coord c (w' i)| ≤ |e.det (w' ∘ f)| := by
      rw [← abs_mul, h1]
      exact h3
    by_contra hcon
    push Not at hcon
    nlinarith
  · have h1 := b.sum_repr (w' i)
    have h2 := congrArg (Subtype.val : span ℝ (Set.range f₀) → V) h1
    change ((w' i : span ℝ (Set.range f₀)) : V) = _
    rw [← h2]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Basis.coord_apply, Basis.coe_mk]
    rfl

end Lemmata.ZeroOnePSD

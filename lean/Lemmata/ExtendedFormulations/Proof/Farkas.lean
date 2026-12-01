module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Farkas' lemma

Farkas' lemma for finitely many linear functionals on a vector space over an ordered field, by the
algebraic induction of Bartl: no topology and no dimension enter. The affine form and the
certificate of infeasibility follow by homogenization.
-/

namespace Lemmata.ExtendedFormulations.Proof

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- Farkas' lemma for functionals indexed by `Fin n`, by induction on `n`: either the last
functional is not needed, or a point `z` with `a 0 z = 1` exists, and projecting along `z` onto
the kernel of `a 0` removes that functional. -/
theorem farkas_fin (n : ℕ) : ∀ (a : Fin n → E →ₗ[𝕜] 𝕜) (c : E →ₗ[𝕜] 𝕜),
    (∀ x, (∀ i, a i x ≤ 0) → c x ≤ 0) →
      ∃ t : Fin n → 𝕜, (∀ i, 0 ≤ t i) ∧ c = ∑ i, t i • a i := by
  induction n with
  | zero =>
    intro a c h
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext x
    have h1 := h x (fun i => i.elim0)
    have h2 := h (-x) (fun i => i.elim0)
    rw [map_neg, neg_nonpos] at h2
    simp [le_antisymm h1 h2]
  | succ n ih =>
    intro a c h
    by_cases hc : ∀ x, (∀ i : Fin n, a i.succ x ≤ 0) → c x ≤ 0
    · obtain ⟨t, ht, hct⟩ := ih (fun i => a i.succ) c hc
      refine ⟨Fin.cons 0 t, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using ht j
      · rw [Fin.sum_univ_succ]
        simp [hct]
    · simp only [not_forall, not_le, exists_prop] at hc
      obtain ⟨y, hy, hcy⟩ := hc
      have hα : 0 < a 0 y := by
        by_contra hneg
        exact absurd (h y (fun i => Fin.cases (not_lt.mp hneg) hy i)) (not_le.mpr hcy)
      set z := (a 0 y)⁻¹ • y with hz
      have hz0 : a 0 z = 1 := by simp [hz, inv_mul_cancel₀ hα.ne']
      have hzi : ∀ i : Fin n, a i.succ z ≤ 0 := fun i => by
        simp only [hz, map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα.le) (hy i)
      have hcz : 0 < c z := by
        simp only [hz, map_smul, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hα) hcy
      have hred : ∀ x, (∀ i : Fin n, (a i.succ - a i.succ z • a 0) x ≤ 0) →
          (c - c z • a 0) x ≤ 0 := by
        intro x hx
        have hx' : ∀ i, a i (x - a 0 x • z) ≤ 0 := fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [hz0]
          · have := hx j
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
            simp only [map_sub, map_smul, smul_eq_mul]
            linarith [mul_comm (a 0 x) (a j.succ z)]
        have := h _ hx'
        simp only [map_sub, map_smul, smul_eq_mul] at this
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith [mul_comm (a 0 x) (c z)]
      obtain ⟨t, ht, hct⟩ := ih (fun i => a i.succ - a i.succ z • a 0) (c - c z • a 0) hred
      have hsum : ∑ i, t i * a i.succ z ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i) (hzi i)
      refine ⟨Fin.cons (c z - ∑ i, t i * a i.succ z) t, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          linarith
        · simpa using ht j
      · ext x
        have hx := congrArg (fun f : E →ₗ[𝕜] 𝕜 => f x) hct
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply,
          mul_sub, Finset.sum_sub_distrib] at hx
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, sub_mul, Finset.sum_mul]
        have hre : ∑ i, t i * (a i.succ z * a 0 x) = ∑ i, t i * a i.succ z * a 0 x :=
          Finset.sum_congr rfl fun i _ => by ring
        linarith

/-- **Farkas' lemma.** If the linear functional `c` is nonpositive wherever the finitely many
functionals `a i` are, then `c` is a nonnegative combination of them. -/
theorem farkas {ι : Type*} [Fintype ι] (a : ι → E →ₗ[𝕜] 𝕜) (c : E →ₗ[𝕜] 𝕜)
    (h : ∀ x, (∀ i, a i x ≤ 0) → c x ≤ 0) :
    ∃ t : ι → 𝕜, (∀ i, 0 ≤ t i) ∧ c = ∑ i, t i • a i := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨t, ht, hct⟩ := farkas_fin (Fintype.card ι) (fun k => a (e.symm k)) c
    (fun x hx => h x fun i => by simpa using hx (e i))
  refine ⟨fun i => t (e i), fun i => ht _, ?_⟩
  rw [hct]
  exact (Fintype.sum_equiv e (fun i => t (e i) • a i) (fun k => t k • a (e.symm k))
    (fun i => by simp)).symm

/-- The converse of Farkas' lemma. -/
theorem farkas_converse {ι : Type*} [Fintype ι] (a : ι → E →ₗ[𝕜] 𝕜) (t : ι → 𝕜)
    (ht : ∀ i, 0 ≤ t i) (x : E) (hx : ∀ i, a i x ≤ 0) : (∑ i, t i • a i) x ≤ 0 := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i) (hx i)

/-! ### The affine form -/

/-- The homogenization of an affine function over the affine subspace through `x₀` with direction
`D`: the linear functional `(y, r) ↦ s.linear y + r * s x₀` on `D × 𝕜`, which equals
`r * s (x₀ + y / r)` for `r ≠ 0`. -/
def homog (D : Submodule 𝕜 E) (x₀ : E) (s : E →ᵃ[𝕜] 𝕜) : (D × 𝕜) →ₗ[𝕜] 𝕜 :=
  (s.linear.comp D.subtype).coprod (LinearMap.toSpanSingleton 𝕜 𝕜 (s x₀))

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem homog_apply (D : Submodule 𝕜 E) (x₀ : E) (s : E →ᵃ[𝕜] 𝕜) (y : D) (r : 𝕜) :
    homog D x₀ s (y, r) = s.linear y + r * s x₀ := by
  simp [homog, LinearMap.toSpanSingleton_apply]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- An affine function at `x₀ + c • y`. -/
theorem affine_apply_smul_vadd (s : E →ᵃ[𝕜] 𝕜) (c : 𝕜) (y x₀ : E) :
    s (c • y +ᵥ x₀) = c * s.linear y + s x₀ := by
  rw [AffineMap.map_vadd, map_smul, smul_eq_mul, vadd_eq_add]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- An affine function through its linear part and a base point. -/
theorem affine_linear_vsub (s : E →ᵃ[𝕜] 𝕜) (x x₀ : E) : s.linear (x -ᵥ x₀) + s x₀ = s x := by
  have h := s.map_vadd x₀ (x -ᵥ x₀)
  rw [vsub_vadd, vadd_eq_add] at h
  exact h.symm

/-- The homogenized system: over the cone `{(y, r) | r ≥ 0, homog (s i) (y, r) ≥ 0}`, a point with
`r > 0` is `r` times a point of the polyhedron. -/
theorem homog_nonneg_of_pos {ι : Type*} (L : AffineSubspace 𝕜 E) (s : ι → E →ᵃ[𝕜] 𝕜)
    {x₀ : E} (hx₀ : x₀ ∈ L) (y : L.direction) {r : 𝕜} (hr : 0 < r)
    (hs : ∀ i, 0 ≤ homog L.direction x₀ (s i) (y, r)) :
    r⁻¹ • (y : E) +ᵥ x₀ ∈ L ∧ ∀ i, 0 ≤ s i (r⁻¹ • (y : E) +ᵥ x₀) := by
  refine ⟨AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem _ y.2) hx₀, fun i => ?_⟩
  have h := hs i
  rw [homog_apply] at h
  rw [affine_apply_smul_vadd]
  have he : r⁻¹ * (s i).linear y + s i x₀ = r⁻¹ * ((s i).linear y + r * s i x₀) := by
    field_simp
  rw [he]
  exact mul_nonneg (inv_nonneg.mpr hr.le) h

/-- **Farkas' lemma, affine form.** If the affine function `w` is nonnegative on the nonempty
polyhedron cut out of the affine subspace `L` by the inequalities `0 ≤ s i`, then on `L` it is a
nonnegative combination of the `s i` plus a nonnegative constant. -/
theorem affine_farkas_on {ι : Type*} [Fintype ι] (L : AffineSubspace 𝕜 E) (s : ι → E →ᵃ[𝕜] 𝕜)
    (w : E →ᵃ[𝕜] 𝕜) (hne : ∃ x ∈ L, ∀ i, 0 ≤ s i x)
    (hw : ∀ x ∈ L, (∀ i, 0 ≤ s i x) → 0 ≤ w x) :
    ∃ (t : ι → 𝕜) (t₀ : 𝕜), (∀ i, 0 ≤ t i) ∧ 0 ≤ t₀ ∧
      ∀ x ∈ L, w x = ∑ i, t i * s i x + t₀ := by
  classical
  obtain ⟨x₀, hx₀, hs₀⟩ := hne
  let a : Option ι → (L.direction × 𝕜) →ₗ[𝕜] 𝕜 := fun o =>
    o.elim (-(LinearMap.snd 𝕜 L.direction 𝕜)) (fun i => -homog L.direction x₀ (s i))
  have key : ∀ p : L.direction × 𝕜, (∀ o, a o p ≤ 0) → (-homog L.direction x₀ w) p ≤ 0 := by
    rintro ⟨y, r⟩ hp
    have hr : 0 ≤ r := by simpa [a] using hp none
    have hsi : ∀ i, 0 ≤ homog L.direction x₀ (s i) (y, r) := fun i => by
      simpa [a] using hp (some i)
    rw [LinearMap.neg_apply, neg_nonpos]
    rcases hr.eq_or_lt with rfl | hr
    · -- a direction of the recession cone: `w` cannot decrease along it
      simp only [homog_apply, zero_mul, add_zero] at hsi ⊢
      by_contra hneg
      rw [not_le] at hneg
      have hw0 : 0 ≤ w x₀ := hw x₀ hx₀ hs₀
      set m := (w x₀ + 1) / (-(w.linear y)) with hm
      have hm0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
      have hmem : m • (y : E) +ᵥ x₀ ∈ L :=
        AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem m y.2) hx₀
      have h1 := hw _ hmem (fun i => by
        rw [affine_apply_smul_vadd]
        have := mul_nonneg hm0 (hsi i)
        linarith [hs₀ i])
      rw [affine_apply_smul_vadd] at h1
      have h2 : m * w.linear y = -(w x₀ + 1) := by
        rw [hm, div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hneg.ne)]
        ring
      linarith
    · -- a point of the polyhedron, scaled by `r`
      obtain ⟨hmem, hfeas⟩ := homog_nonneg_of_pos L s hx₀ y hr hsi
      have h1 := hw _ hmem hfeas
      rw [affine_apply_smul_vadd] at h1
      rw [homog_apply]
      have he : w.linear y + r * w x₀ = r * (r⁻¹ * w.linear y + w x₀) := by
        field_simp
      rw [he]
      exact mul_nonneg hr.le h1
  obtain ⟨t, ht, hct⟩ := farkas a (-homog L.direction x₀ w) key
  refine ⟨fun i => t (some i), t none, fun i => ht _, ht _, fun x hx => ?_⟩
  have hy : x -ᵥ x₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hx hx₀
  have hval := congrArg (fun f : (L.direction × 𝕜) →ₗ[𝕜] 𝕜 => f (⟨x -ᵥ x₀, hy⟩, 1)) hct
  simp only [Fintype.sum_option, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, a, Option.elim, homog_apply, LinearMap.snd_apply,
    one_mul, affine_linear_vsub] at hval
  have hsum : ∑ i, t (some i) * -(s i x) = -∑ i, t (some i) * s i x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at hval
  linarith

/-- **Farkas' lemma, affine form.** An affine function that is nonnegative on a nonempty
polyhedron `{x | ∀ i, 0 ≤ s i x}` is a nonnegative combination of the `s i` plus a nonnegative
constant. -/
theorem affine_farkas {ι : Type*} [Fintype ι] (s : ι → E →ᵃ[𝕜] 𝕜) (w : E →ᵃ[𝕜] 𝕜)
    (hne : ∃ x, ∀ i, 0 ≤ s i x) (hw : ∀ x, (∀ i, 0 ≤ s i x) → 0 ≤ w x) :
    ∃ (t : ι → 𝕜) (t₀ : 𝕜), (∀ i, 0 ≤ t i) ∧ 0 ≤ t₀ ∧ ∀ x, w x = ∑ i, t i * s i x + t₀ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, t₀, ht, ht₀, h⟩ := affine_farkas_on ⊤ s w ⟨x, AffineSubspace.mem_top 𝕜 E x, hx⟩
    (fun x _ => hw x)
  exact ⟨t, t₀, ht, ht₀, fun x => h x (AffineSubspace.mem_top 𝕜 E x)⟩

/-! ### Infeasible systems -/

/-- A certificate of infeasibility over a nonempty affine subspace: if no point of `L` satisfies
all inequalities `0 ≤ s i`, a nonnegative combination of the `s i` is the constant `-1` on `L`. -/
theorem farkas_infeasible_on {ι : Type*} [Fintype ι] (L : AffineSubspace 𝕜 E)
    (s : ι → E →ᵃ[𝕜] 𝕜) {x₀ : E} (hx₀ : x₀ ∈ L) (h : ¬∃ x ∈ L, ∀ i, 0 ≤ s i x) :
    ∃ t : ι → 𝕜, (∀ i, 0 ≤ t i) ∧ ∀ x ∈ L, ∑ i, t i * s i x = -1 := by
  have key : ∀ p : L.direction × 𝕜, (∀ i, (-homog L.direction x₀ (s i)) p ≤ 0) →
      LinearMap.snd 𝕜 L.direction 𝕜 p ≤ 0 := by
    rintro ⟨y, r⟩ hp
    rw [LinearMap.snd_apply]
    by_contra hr
    rw [not_le] at hr
    obtain ⟨hmem, hfeas⟩ := homog_nonneg_of_pos L s hx₀ y hr
      (fun i => by simpa using hp i)
    exact h ⟨_, hmem, hfeas⟩
  obtain ⟨t, ht, hct⟩ := farkas (fun i => -homog L.direction x₀ (s i)) _ key
  refine ⟨t, ht, fun x hx => ?_⟩
  have hy : x -ᵥ x₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hx hx₀
  have hval := congrArg (fun f : (L.direction × 𝕜) →ₗ[𝕜] 𝕜 => f (⟨x -ᵥ x₀, hy⟩, 1)) hct
  simp only [LinearMap.snd_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.neg_apply, homog_apply, one_mul, affine_linear_vsub] at hval
  have hsum : ∑ i, t i * -(s i x) = -∑ i, t i * s i x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at hval
  linarith

/-- **Infeasible systems.** A finite system of affine inequalities `0 ≤ s i x` has no solution if
and only if a nonnegative combination of the `s i` is the constant `-1`. -/
theorem farkas_infeasible {ι : Type*} [Fintype ι] (s : ι → E →ᵃ[𝕜] 𝕜) :
    (¬∃ x, ∀ i, 0 ≤ s i x) ↔ ∃ t : ι → 𝕜, (∀ i, 0 ≤ t i) ∧ ∀ x, ∑ i, t i * s i x = -1 := by
  constructor
  · intro h
    obtain ⟨t, ht, ht'⟩ := farkas_infeasible_on ⊤ s (AffineSubspace.mem_top 𝕜 E 0)
      (fun ⟨x, _, hx⟩ => h ⟨x, hx⟩)
    exact ⟨t, ht, fun x => ht' x (AffineSubspace.mem_top 𝕜 E x)⟩
  · rintro ⟨t, ht, h⟩ ⟨x, hx⟩
    have h0 : 0 ≤ ∑ i, t i * s i x := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (hx i)
    rw [h x] at h0
    linarith

end Lemmata.ExtendedFormulations.Proof

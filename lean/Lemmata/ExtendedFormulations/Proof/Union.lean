module

public import Lemmata.ExtendedFormulations.Proof.Calculus
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The convex hull of a union

Balas' extension of the convex hull of the union of two sets: each set is replaced by the cone
over it, with one more variable and one more inequality, and the two new variables sum to one.
The sets must not contain a half-line, so that the cone over a set adds nothing at the level
zero of the new variable.
-/

namespace Lemmata.ExtendedFormulations

variable {E F F₁ F₂ W κ κ₁ κ₂ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
  [Module ℝ F] [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] [AddCommGroup W]
  [Module ℝ W]

/-- The homogenization of an affine map `a`: the linear map `(y, c) ↦ a.linear y + c • a 0`. -/
def homogenize (a : F →ᵃ[ℝ] W) : (F × ℝ) →ᵃ[ℝ] W :=
  (a.linear.comp (LinearMap.fst ℝ F ℝ) + (LinearMap.snd ℝ F ℝ).smulRight (a 0)).toAffineMap

theorem homogenize_apply (a : F →ᵃ[ℝ] W) (y : F) (c : ℝ) :
    homogenize a (y, c) = a.linear y + c • a 0 := by
  simp [homogenize]

theorem affineMap_decomp (a : F →ᵃ[ℝ] W) (y : F) : a y = a.linear y + a 0 := by
  have h := congrFun (AffineMap.decomp a) y
  simpa using h

theorem homogenize_smul (a : F →ᵃ[ℝ] W) (y : F) (c : ℝ) :
    homogenize a (c • y, c) = c • a y := by
  rw [homogenize_apply, map_smul, ← smul_add, ← affineMap_decomp]

/-- The cone over the affine subspace `L` with base point `y₀`: the pairs `(y, c)` with
`y - c • y₀` in the direction of `L`. -/
def coneSubspace (L : AffineSubspace ℝ F) (y₀ : F) : AffineSubspace ℝ (F × ℝ) :=
  (L.direction.toAffineSubspace).comap
    (LinearMap.fst ℝ F ℝ - (LinearMap.snd ℝ F ℝ).smulRight y₀).toAffineMap

theorem mem_coneSubspace {L : AffineSubspace ℝ F} {y₀ y : F} {c : ℝ} :
    (y, c) ∈ coneSubspace L y₀ ↔ y - c • y₀ ∈ L.direction := by
  simp [coneSubspace]

/-- A point of the polyhedron, scaled by `c`, lies in the cone at level `c`. -/
theorem smul_mem_coneSubspace {L : AffineSubspace ℝ F} {y₀ z : F} (hy₀ : y₀ ∈ L) (hz : z ∈ L)
    (c : ℝ) : (c • z, c) ∈ coneSubspace L y₀ := by
  rw [mem_coneSubspace, ← smul_sub]
  exact L.direction.smul_mem c (AffineSubspace.vsub_mem_direction hz hy₀)

/-- **Points of the cone.** Let `P` have an extension and contain no half-line. A point of the
homogenized system at level `c ≥ 0` projects to `c` times a point of `P`. -/
theorem exists_point_of_cone {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) {y₀ : F} (hy₀ : y₀ ∈ polyhedron L s)
    (hray : ∀ x ∈ P, ∀ d : E, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P) → d = 0) {y : F} {c : ℝ}
    (hc : 0 ≤ c) (hy : (y, c) ∈ coneSubspace L y₀)
    (hs : ∀ k, 0 ≤ homogenize (s k) (y, c)) : ∃ x ∈ P, homogenize π (y, c) = c • x := by
  have hP : ∀ z ∈ polyhedron L s, π z ∈ P := fun z hz => h ▸ Set.mem_image_of_mem π hz
  rcases hc.eq_or_lt with rfl | hc
  · refine ⟨π y₀, hP y₀ hy₀, ?_⟩
    rw [mem_coneSubspace, zero_smul, sub_zero] at hy
    rw [zero_smul, homogenize_apply, zero_smul, add_zero]
    refine hray (π y₀) (hP y₀ hy₀) (π.linear y) fun t ht => ?_
    have hmem : t • y + y₀ ∈ polyhedron L s := by
      refine ⟨(AffineSubspace.vadd_mem_iff_mem_direction (t • y) hy₀.1).mpr
        (L.direction.smul_mem t hy), fun k => ?_⟩
      have h0 := hs k
      rw [homogenize_apply, zero_smul, add_zero] at h0
      have e : s k (t • y + y₀) = t * (s k).linear y + s k y₀ := by
        rw [affineMap_decomp (s k) (t • y + y₀), affineMap_decomp (s k) y₀, map_add, map_smul,
          smul_eq_mul]
        ring
      rw [e]
      exact add_nonneg (mul_nonneg ht h0) (hy₀.2 k)
    have e : π (t • y + y₀) = π y₀ + t • π.linear y := by
      rw [affineMap_decomp π (t • y + y₀), affineMap_decomp π y₀, map_add, map_smul]
      abel
    rw [← e]
    exact hP _ hmem
  · have hz : c⁻¹ • y ∈ L := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hy₀.1]
      have e : c⁻¹ • y -ᵥ y₀ = c⁻¹ • (y - c • y₀) := by
        rw [vsub_eq_sub, smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rw [e]
      exact L.direction.smul_mem _ (mem_coneSubspace.mp hy)
    have hyc : y = c • c⁻¹ • y := by
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    refine ⟨π (c⁻¹ • y), hP _ ⟨hz, fun k => ?_⟩, ?_⟩
    · have h0 := hs k
      rw [hyc, homogenize_smul, smul_eq_mul] at h0
      exact nonneg_of_mul_nonneg_right h0 hc
    · conv_lhs => rw [hyc]
      exact homogenize_smul π _ c

/-- **Balas' extension.** Let `P₁` and `P₂` have extensions and contain no half-line, and let
`y₁` and `y₂` be points of the two polyhedra. Then the convex join of `P₁` and `P₂` has an
extension with one inequality more than each of the two extensions. -/
theorem IsExtension.convexJoin {P₁ P₂ : Set E} {L₁ : AffineSubspace ℝ F₁}
    {s₁ : κ₁ → F₁ →ᵃ[ℝ] ℝ} {π₁ : F₁ →ᵃ[ℝ] E} (h₁ : IsExtension P₁ L₁ s₁ π₁)
    {L₂ : AffineSubspace ℝ F₂} {s₂ : κ₂ → F₂ →ᵃ[ℝ] ℝ} {π₂ : F₂ →ᵃ[ℝ] E}
    (h₂ : IsExtension P₂ L₂ s₂ π₂) {y₁ : F₁} (hy₁ : y₁ ∈ polyhedron L₁ s₁) {y₂ : F₂}
    (hy₂ : y₂ ∈ polyhedron L₂ s₂)
    (hray₁ : ∀ x ∈ P₁, ∀ d : E, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P₁) → d = 0)
    (hray₂ : ∀ x ∈ P₂, ∀ d : E, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P₂) → d = 0) :
    IsExtension (κ := (κ₁ ⊕ Unit) ⊕ (κ₂ ⊕ Unit)) (convexJoin ℝ P₁ P₂)
      (((coneSubspace L₁ y₁).prod (coneSubspace L₂ y₂)) ⊓
        zeroLocus (fun _ : Unit =>
          ((AffineMap.snd : (F₁ × ℝ) →ᵃ[ℝ] ℝ).comp
              (AffineMap.fst : ((F₁ × ℝ) × (F₂ × ℝ)) →ᵃ[ℝ] (F₁ × ℝ)) +
            (AffineMap.snd : (F₂ × ℝ) →ᵃ[ℝ] ℝ).comp
              (AffineMap.snd : ((F₁ × ℝ) × (F₂ × ℝ)) →ᵃ[ℝ] (F₂ × ℝ))) -
            AffineMap.const ℝ _ 1))
      (Sum.elim
        (Sum.elim (fun k => (homogenize (s₁ k)).comp AffineMap.fst)
          (fun _ => (AffineMap.snd : (F₁ × ℝ) →ᵃ[ℝ] ℝ).comp AffineMap.fst))
        (Sum.elim (fun k => (homogenize (s₂ k)).comp AffineMap.snd)
          (fun _ => (AffineMap.snd : (F₂ × ℝ) →ᵃ[ℝ] ℝ).comp AffineMap.snd)))
      ((homogenize π₁).comp AffineMap.fst + (homogenize π₂).comp AffineMap.snd) := by
  have hP₁ : ∀ z ∈ polyhedron L₁ s₁, π₁ z ∈ P₁ := fun z hz => h₁ ▸ Set.mem_image_of_mem π₁ hz
  have hP₂ : ∀ z ∈ polyhedron L₂ s₂, π₂ z ∈ P₂ := fun z hz => h₂ ▸ Set.mem_image_of_mem π₂ hz
  ext x
  simp only [Set.mem_image, mem_polyhedron, AffineSubspace.mem_inf_iff, AffineSubspace.mem_prod,
    mem_zeroLocus, Sum.forall, Sum.elim_inl, Sum.elim_inr, AffineMap.coe_comp,
    Function.comp_apply, AffineMap.coe_fst, AffineMap.coe_snd, AffineMap.coe_add,
    AffineMap.coe_sub, Pi.add_apply, Pi.sub_apply, AffineMap.const_apply, forall_const,
    Prod.exists, mem_convexJoin, sub_eq_zero]
  constructor
  · rintro ⟨a, c₁, b, c₂, ⟨⟨⟨ha, hb⟩, hsum⟩, ⟨hsa, hc₁⟩, hsb, hc₂⟩, rfl⟩
    obtain ⟨x₁, hx₁, e₁⟩ := exists_point_of_cone h₁ hy₁ hray₁ hc₁ ha hsa
    obtain ⟨x₂, hx₂, e₂⟩ := exists_point_of_cone h₂ hy₂ hray₂ hc₂ hb hsb
    exact ⟨x₁, hx₁, x₂, hx₂, c₁, c₂, hc₁, hc₂, hsum, by rw [e₁, e₂]⟩
  · rintro ⟨x₁, hx₁, x₂, hx₂, c₁, c₂, hc₁, hc₂, hsum, rfl⟩
    rw [← h₁] at hx₁
    rw [← h₂] at hx₂
    obtain ⟨z₁, hz₁, rfl⟩ := hx₁
    obtain ⟨z₂, hz₂, rfl⟩ := hx₂
    refine ⟨c₁ • z₁, c₁, c₂ • z₂, c₂, ⟨⟨⟨smul_mem_coneSubspace hy₁.1 hz₁.1 c₁,
      smul_mem_coneSubspace hy₂.1 hz₂.1 c₂⟩, hsum⟩, ⟨fun k => ?_, hc₁⟩, fun k => ?_, hc₂⟩, ?_⟩
    · rw [homogenize_smul]
      exact mul_nonneg hc₁ (hz₁.2 k)
    · rw [homogenize_smul]
      exact mul_nonneg hc₂ (hz₂.2 k)
    · rw [homogenize_smul, homogenize_smul]

namespace Proof

/-- **The convex hull of a union.** For two sets that contain no half-line, the extension
complexity of the convex hull of their union is at most the sum of their extension complexities
plus two. -/
theorem xc_convexHull_union_le (P₁ P₂ : Set E)
    (hray₁ : ∀ x ∈ P₁, ∀ d : E, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P₁) → d = 0)
    (hray₂ : ∀ x ∈ P₂, ∀ d : E, (∀ t : ℝ, 0 ≤ t → x + t • d ∈ P₂) → d = 0) :
    xc (convexHull ℝ (P₁ ∪ P₂)) ≤ xc P₁ + xc P₂ + 2 := by
  induction hx₁ : xc P₁ using ENat.recTopCoe with
  | top => simp
  | coe r₁ =>
    induction hx₂ : xc P₂ using ENat.recTopCoe with
    | top => simp
    | coe r₂ =>
      obtain ⟨d₁, L₁, s₁, π₁, hs₁⟩ := xc_le_iff.mp hx₁.le
      obtain ⟨d₂, L₂, s₂, π₂, hs₂⟩ := xc_le_iff.mp hx₂.le
      rcases P₁.eq_empty_or_nonempty with he₁ | hne₁
      · rw [he₁, Set.empty_union, hs₂.convex.convexHull_eq, hx₂]
        exact le_add_self.trans le_self_add
      rcases P₂.eq_empty_or_nonempty with he₂ | hne₂
      · rw [he₂, Set.union_empty, hs₁.convex.convexHull_eq, hx₁]
        exact le_self_add.trans le_self_add
      obtain ⟨x₁, hx₁'⟩ := hne₁
      obtain ⟨x₂, hx₂'⟩ := hne₂
      rw [← hs₁] at hx₁'
      rw [← hs₂] at hx₂'
      obtain ⟨y₁, hy₁, -⟩ := hx₁'
      obtain ⟨y₂, hy₂, -⟩ := hx₂'
      have hne₁ : P₁.Nonempty := ⟨π₁ y₁, hs₁ ▸ Set.mem_image_of_mem π₁ hy₁⟩
      have hne₂ : P₂.Nonempty := ⟨π₂ y₂, hs₂ ▸ Set.mem_image_of_mem π₂ hy₂⟩
      rw [convexHull_union hne₁ hne₂, hs₁.convex.convexHull_eq, hs₂.convex.convexHull_eq]
      have h := (hs₁.convexJoin hs₂ hy₁ hy₂ hray₁ hray₂).xc_le
      simpa [add_assoc, add_comm, add_left_comm] using h

/-- **Polytopes contain no half-line.** If `x + t • d` lies in the convex hull of finitely many
points for all `t ≥ 0`, then `d = 0`. -/
theorem convexHull_no_halfLine {J : Type*} [Fintype J] (v : J → E) (x d : E)
    (h : ∀ t : ℝ, 0 ≤ t → x + t • d ∈ convexHull ℝ (Set.range v)) : d = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ d]
  intro φ
  by_contra hφ
  have hJ : (Finset.univ : Finset J).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    have h0 := h 0 le_rfl
    rw [Set.range_eq_empty v, convexHull_empty] at h0
    exact h0
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => |φ (v j)|) hJ
  have hbound : convexHull ℝ (Set.range v) ⊆ {y | |φ y| ≤ |φ (v j₀)|} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact hj₀ j (Finset.mem_univ j)
    · have e : {y : E | |φ y| ≤ |φ (v j₀)|} = φ ⁻¹' Set.Icc (-|φ (v j₀)|) |φ (v j₀)| := by
        ext y
        simp [abs_le]
      rw [e]
      exact (convex_Icc _ _).linear_preimage φ
  have hd : 0 < |φ d| := abs_pos.mpr hφ
  have h1 := hbound (h ((2 * |φ (v j₀)| + 1) / |φ d|) (by positivity))
  have h0 := hbound (h 0 le_rfl)
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul, zero_mul, add_zero] at h1 h0
  have h2 : (2 * |φ (v j₀)| + 1) / |φ d| * |φ d| = 2 * |φ (v j₀)| + 1 :=
    div_mul_cancel₀ _ hd.ne'
  have h3 : |(2 * |φ (v j₀)| + 1) / |φ d| * φ d| = 2 * |φ (v j₀)| + 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity), h2]
  have h4 := abs_sub (φ x + (2 * |φ (v j₀)| + 1) / |φ d| * φ d) (φ x)
  rw [add_sub_cancel_left, h3] at h4
  linarith

end Proof

end Lemmata.ExtendedFormulations

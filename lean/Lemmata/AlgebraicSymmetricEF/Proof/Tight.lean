module

public import Lemmata.AlgebraicSymmetricEF.Proof.Average

@[expose] public section

/-!
# The inequalities that cut off a point outside a face

Let `B` be a convex extreme subset of `P` that is invariant under a subgroup `H`, and let `w` be
a point of a symmetric extension over a point `v` of `B` such that `ζ v` is not in `B`. The
points `(1 + ε) v[H] - ε (ζ v)[H]`, with the averages over `H`, lie outside `P`, so the points
`(1 + ε) w[H] - ε (ζ w)[H]` violate an inequality of the extension. For small `ε` such an
inequality is tight at all `h w` with `h ∈ H`, and not tight at some `h ζ w`.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations

variable {G E F κ : Type*} [Group G] [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
  [Module ℝ F] [MulAction G κ] {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
  {π : F →ᵃ[ℝ] E} {ρ : G →* (F ≃ᵃ[ℝ] F)} {η : G →* (E ≃ᵃ[ℝ] E)}

/-- The value of an inequality at a moved point is the value of the moved inequality. -/
theorem slack_smul (hsym : IsSymmetricExtension G P L s π ρ η) (g : G) (k : κ) {x : F}
    (hx : x ∈ polyhedron L s) : s k (ρ g x) = s (g⁻¹ • k) x := by
  have e := hsym.2.2.1 g (g⁻¹ • k) x hx
  rwa [smul_inv_smul] at e

/-- Let `B` be a convex extreme subset of `P`, invariant under the subgroup `H`, and let `w` be
a point of a symmetric extension with `π w ∈ B` and `ζ (π w) ∉ B`. Then some inequality `T` of
the extension is tight at `w` together with all `h • T`, `h ∈ H`, while some `ζ⁻¹ • h • T` is
not tight at `w`. -/
theorem exists_tight_row [Fintype κ] (hsym : IsSymmetricExtension G P L s π ρ η)
    (H : Subgroup G) [Fintype H] (ζ : G) {B : Set E} (hBconv : Convex ℝ B)
    (hBext : IsExtreme ℝ P B) (hBinv : ∀ h ∈ H, ∀ x ∈ B, η h x ∈ B) {w : F}
    (hw : w ∈ polyhedron L s) (hv : π w ∈ B) (hζ : η ζ (π w) ∉ B) :
    ∃ T : κ, (∀ h ∈ H, s (h • T) w = 0) ∧ ∃ h ∈ H, s (ζ⁻¹ • h • T) w ≠ 0 := by
  classical
  have hQconv := convex_polyhedron L s
  have hPconv : Convex ℝ P := IsExtension.convex hsym.1
  have hstable := hsym.polyhedron_stable
  have hπ : ∀ g, ∀ x ∈ polyhedron L s, π (ρ g x) = η g (π x) := hsym.2.2.2
  have hPimg : ∀ x ∈ polyhedron L s, π x ∈ P := fun x hx => by
    rw [← hsym.1]
    exact ⟨x, hx, rfl⟩
  have hζw : ρ ζ w ∈ polyhedron L s := hstable ζ w hw
  set a : F := avg fun h : H => ρ (h : G) w with ha
  set b : F := avg fun h : H => ρ (h : G) (ρ ζ w) with hb
  have haQ : a ∈ polyhedron L s := avg_mem hQconv fun h => hstable h w hw
  have hbQ : b ∈ polyhedron L s := avg_mem hQconv fun h => hstable h _ hζw
  have hπa : π a ∈ B := by
    rw [ha, map_avg]
    exact avg_mem hBconv fun h => by
      rw [hπ _ w hw]
      exact hBinv h h.2 _ hv
  have hπbP : π b ∈ P := hPimg b hbQ
  have hπb : π b ∉ B := by
    intro hcon
    rw [hb, map_avg] at hcon
    have h1 := mem_of_avg_mem_extreme hPconv hBext
      (x := fun h : H => π (ρ (h : G) (ρ ζ w))) (fun h => hPimg _ (hstable h _ hζw)) hcon 1
    have h2 : ρ ((1 : H) : G) (ρ ζ w) = ρ ζ w := by simp
    rw [h2, hπ ζ w hw] at h1
    exact hζ h1
  have hsa : ∀ T, 0 ≤ s T a := haQ.2
  have hsb : ∀ T, 0 ≤ s T b := hbQ.2
  -- a small parameter
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ T, 0 < s T a → ε * s T b < s T a := by
    by_cases hne : (Finset.univ.filter fun T => 0 < s T a).Nonempty
    · obtain ⟨T₀, hT₀, hmin⟩ :=
        Finset.exists_min_image _ (fun T => s T a / (s T b + 1)) hne
      have hT₀pos : 0 < s T₀ a := (Finset.mem_filter.mp hT₀).2
      have hT₀b : 0 < s T₀ b + 1 := by
        have := hsb T₀
        linarith
      refine ⟨s T₀ a / (s T₀ b + 1), div_pos hT₀pos hT₀b, fun T hT => ?_⟩
      have h1 := hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
      have h2 : 0 < s T b + 1 := by
        have := hsb T
        linarith
      calc s T₀ a / (s T₀ b + 1) * s T b ≤ s T a / (s T b + 1) * s T b :=
            mul_le_mul_of_nonneg_right h1 (hsb T)
        _ < s T a := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ h2]
            nlinarith [hsb T]
    · exact ⟨1, one_pos, fun T hT =>
        absurd ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩ hne⟩
  -- the point beyond `a` on the line from `b`
  set c : F := AffineMap.lineMap a b (-ε) with hc
  have hcL : c ∈ L := AffineMap.lineMap_mem (-ε) haQ.1 hbQ.1
  have hcP : π c ∉ P := by
    intro hcon
    have h1 : π c = (1 + ε) • π a + (-ε) • π b := by
      rw [hc, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      congr 2
      ring
    have hseg : π a ∈ openSegment ℝ (π c) (π b) := by
      have h1ε : (1 + ε) ≠ 0 := by positivity
      refine ⟨(1 + ε)⁻¹, ε / (1 + ε), by positivity, by positivity, by field_simp, ?_⟩
      rw [h1, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      have e1 : (1 + ε)⁻¹ * (1 + ε) = 1 := inv_mul_cancel₀ h1ε
      have e2 : (1 + ε)⁻¹ * -ε + ε / (1 + ε) = 0 := by
        field_simp
        ring
      rw [e1, e2, one_smul, zero_smul, add_zero]
    exact hπb (hBext.right_mem_of_mem_openSegment hcon hπbP hπa hseg)
  have hcQ : c ∉ polyhedron L s := fun hcon => hcP (hPimg c hcon)
  obtain ⟨T, hT⟩ : ∃ T, s T c < 0 := by
    by_contra hcon
    push Not at hcon
    exact hcQ ⟨hcL, hcon⟩
  have hsc : s T c = (1 + ε) * s T a - ε * s T b := by
    rw [hc, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    ring
  have hTa : s T a = 0 := by
    by_contra hne
    have hpos : 0 < s T a := lt_of_le_of_ne (hsa T) (Ne.symm hne)
    have h1 := hεT T hpos
    rw [hsc] at hT
    nlinarith
  have hTb : 0 < s T b := by
    rw [hsc, hTa] at hT
    nlinarith
  have hcardpos : (0 : ℝ) < (Fintype.card H : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨T, fun h hh => ?_, ?_⟩
  · have hsum : ∑ h' : H, s T (ρ (h' : G) w) = 0 := by
      rw [ha, map_avg, avg_real] at hTa
      rcases mul_eq_zero.mp hTa with h0 | h0
      · exact absurd h0 hcardpos.ne'
      · exact h0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (h' : H) _ => (hstable (h' : G) w hw).2 T)).mp hsum ⟨h⁻¹, H.inv_mem hh⟩
      (Finset.mem_univ _)
    rw [slack_smul hsym _ T hw] at hterm
    simpa using hterm
  · have hsum : ∑ _h' : H, (0 : ℝ) < ∑ h' : H, s T (ρ (h' : G) (ρ ζ w)) := by
      rw [hb, map_avg, avg_real] at hTb
      rw [Finset.sum_const_zero]
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonneg_of_nonpos hcardpos.le hcon
      linarith
    obtain ⟨h', -, hh'⟩ := Finset.exists_lt_of_sum_lt hsum
    refine ⟨(h' : G)⁻¹, H.inv_mem h'.2, ?_⟩
    have e : s T (ρ (h' : G) (ρ ζ w)) = s (ζ⁻¹ • (h' : G)⁻¹ • T) w := by
      rw [slack_smul hsym _ T hζw, slack_smul hsym _ _ hw]
    rw [e] at hh'
    exact hh'.ne'

end Lemmata.AlgebraicSymmetricEF.Proof

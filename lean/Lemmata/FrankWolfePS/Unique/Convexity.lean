module

public import Lemmata.FrankWolfePS.Unique.Prescribed
public import Lemmata.FrankWolfePS.Lower.Family

@[expose] public section

/-!
# Strong convexity of the jittered family

The bodies `Body v s I` of the jittered family are strongly convex, but only barely.

* `body_uniformlyConvex`: for `0 ≤ s ≤ 1/4` the body is `(α, 2)`-uniformly convex whenever
  `0 ≤ α ≤ 1/5` and `4 α ∑ ‖v i‖² ≤ s`. The proof refines `core_convex`: for two points in the
  balls with weights `u` and `w`, the ball with the mixed weights has room
  `s θ (1 - θ) ‖u - w‖²` from the bulge, and the convex combination of the two displacements is
  shorter than the mixed radius by a multiple of the squared distance of the displacements.
* `modulus_le`: if the vertices are within `η` of the base vertices `(A e_j, 1)`, then
  `α ‖v i - v j‖² ≤ 4 (2 η + s)` for every modulus `α`: the points below two vertices have height
  at most `η`, every point of the body has height at least `-(η + s)`, and uniform convexity
  pushes the midpoint down by `α ‖v i - v j‖² / 4`.
* `scaled_instance_convexity`: each rescaled instance of the lower bound is `(α, 2)`-uniformly
  convex for some `α > 0`, and for no `α` larger than `β / (10⁸ (T + 1))`.
-/

namespace Lemmata.FrankWolfePS.Unique
open Finset
open scoped BigOperators RealInnerProductSpace Pointwise

section General
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
/-- The squared norm of a convex combination. -/
theorem norm_sq_combo (p q : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  have h1 : ‖a • p + b • q‖ ^ 2 =
      a ^ 2 * ‖p‖ ^ 2 + 2 * (a * (b * ⟪p, q⟫)) + b ^ 2 * ‖q‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  rw [h1, norm_sub_sq_real]
  have hb : b = 1 - a := by linarith
  subst hb; ring

omit [DecidableEq ι] in
/-- A point within `1 + radius s u` of the centre with weights `u` lies in the body. -/
theorem mem_body_of_near {v : ι → E} {s : ℝ} (hs : 0 ≤ s) {I : Finset ι} {u : ι → ℝ}
    (hu : Base I u) {x : E} (hx : ‖x - center v u‖ ≤ 1 + radius s u) : x ∈ Body v s I := by
  have hρ := radius_nonneg hu hs
  have h1 : (0 : ℝ) < 1 + radius s u := by linarith
  have hfrac : 0 ≤ radius s u / (1 + radius s u) := div_nonneg hρ h1.le
  refine ⟨center v u + (radius s u / (1 + radius s u)) • (x - center v u), ⟨u, hu, ?_⟩, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hfrac]
    calc radius s u / (1 + radius s u) * ‖x - center v u‖
        ≤ radius s u / (1 + radius s u) * (1 + radius s u) :=
          mul_le_mul_of_nonneg_left hx hfrac
      _ = radius s u := by field_simp
  · have e : x - (center v u + (radius s u / (1 + radius s u)) • (x - center v u)) =
        (1 / (1 + radius s u)) • (x - center v u) := by
      have : (1 : ℝ) / (1 + radius s u) = 1 - radius s u / (1 + radius s u) := by field_simp; ring
      rw [this, sub_smul, one_smul]; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc 1 / (1 + radius s u) * ‖x - center v u‖
        ≤ 1 / (1 + radius s u) * (1 + radius s u) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := by field_simp

omit [DecidableEq ι] in
/-- Every point of the body is within `1 + radius s u` of the centre of some weights `u`. -/
theorem near_of_mem_body {v : ι → E} {s : ℝ} {I : Finset ι} {x : E} (hx : x ∈ Body v s I) :
    ∃ u, Base I u ∧ ‖x - center v u‖ ≤ 1 + radius s u := by
  obtain ⟨y, ⟨u, hu, hy⟩, hxy⟩ := hx
  refine ⟨u, hu, ?_⟩
  calc ‖x - center v u‖ = ‖(x - y) + (y - center v u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - y‖ + ‖y - center v u‖ := norm_add_le _ _
    _ ≤ 1 + radius s u := add_le_add hxy hy

omit [DecidableEq ι] in
/-- The squared norms of two weight vectors differ by at most twice their distance. -/
theorem sq_sub_sq_le {I : Finset ι} {u w : ι → ℝ} (hu : Base I u) (hw : Base I w) :
    (sq u - sq w) ^ 2 ≤ 4 * sq (fun i => u i - w i) := by
  have e : sq u - sq w = ∑ i, (u i - w i) * (u i + w i) := by
    unfold sq; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => u i - w i) (fun i => u i + w i)
  have h2 : ∑ i, (u i + w i) ^ 2 ≤ 4 := by
    have h := sum_le_sum (s := univ) (f := fun i => (u i + w i) ^ 2)
      (g := fun i => 2 * u i ^ 2 + 2 * w i ^ 2)
      (fun i _ => by nlinarith [_root_.sq_nonneg (u i - w i)])
    have hu1 := sq_base_le_one hu
    have hw1 := sq_base_le_one hw
    unfold sq at hu1 hw1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
    linarith
  rw [e]
  calc (∑ i, (u i - w i) * (u i + w i)) ^ 2
      ≤ (∑ i, (u i - w i) ^ 2) * ∑ i, (u i + w i) ^ 2 := cs
    _ ≤ (∑ i, (u i - w i) ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left h2 (sum_nonneg fun i _ => _root_.sq_nonneg _)
    _ = 4 * sq (fun i => u i - w i) := by unfold sq; ring

omit [DecidableEq ι] in
/-- The centres are Lipschitz in the weights. -/
theorem center_sub_sq_le (v : ι → E) (u w : ι → ℝ) :
    ‖center v u - center v w‖ ^ 2 ≤ sq (fun i => u i - w i) * ∑ i, ‖v i‖ ^ 2 := by
  have e : center v u - center v w = ∑ i, (u i - w i) • v i := by
    simp [center, sub_smul, sum_sub_distrib]
  have h1 : ‖center v u - center v w‖ ≤ ∑ i, |u i - w i| * ‖v i‖ := by
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => |u i - w i|) (fun i => ‖v i‖)
  calc ‖center v u - center v w‖ ^ 2 ≤ (∑ i, |u i - w i| * ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, |u i - w i| ^ 2) * ∑ i, ‖v i‖ ^ 2 := cs
    _ = sq (fun i => u i - w i) * ∑ i, ‖v i‖ ^ 2 := by simp [sq, sq_abs]

/-- The arithmetic behind `body_uniformlyConvex`. Here `N` is the norm of the mixed displacement,
`E2` the squared distance of the two displacements, `δ` the squared distance of the two weight
vectors, `X2` the squared distance of the two points and `S` the sum of the squared norms of the
vertices. -/
theorem combo_bound {θ s α δ S N E2 X2 R₁ R₂ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hs : 0 ≤ s) (hs4 : s ≤ 1 / 4) (hα : 0 ≤ α) (hα5 : α ≤ 1 / 5) (hαs : 4 * α * S ≤ s)
    (hδ : 0 ≤ δ) (hE : 0 ≤ E2) (hN0 : 0 ≤ N)
    (hR₁ : 1 ≤ R₁) (hR₁' : R₁ ≤ 1 + s) (hR₂ : 1 ≤ R₂) (hR₂' : R₂ ≤ 1 + s)
    (hN : N ^ 2 ≤ θ * R₁ ^ 2 + (1 - θ) * R₂ ^ 2 - θ * (1 - θ) * E2)
    (hE' : E2 ≤ (R₁ + R₂) ^ 2)
    (hR : (R₁ - R₂) ^ 2 ≤ 4 * s ^ 2 * δ)
    (hX : X2 ≤ 2 * S * δ + 2 * E2) :
    N + θ * (1 - θ) * α * X2 ≤ θ * R₁ + (1 - θ) * R₂ + s * (θ * (1 - θ)) * δ := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = θ * (1 - θ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = θ * R₁ + (1 - θ) * R₂ := ⟨_, rfl⟩
  have h1' : 0 ≤ 1 - θ := by linarith
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact mul_nonneg h0 h1'
  have hτ4 : τ ≤ 1 / 4 := by rw [hτ]; nlinarith [_root_.sq_nonneg (θ - 1 / 2)]
  have hM1 : 1 ≤ M := by
    rw [hM]; linarith [mul_le_mul_of_nonneg_left hR₁ h0, mul_le_mul_of_nonneg_left hR₂ h1']
  have hM54 : M ≤ 5 / 4 := by
    rw [hM]; linarith [mul_le_mul_of_nonneg_left hR₁' h0, mul_le_mul_of_nonneg_left hR₂' h1']
  -- the mixed radii: `θ R₁² + (1 - θ) R₂² = M² + τ (R₁ - R₂)²`
  have hmix : θ * R₁ ^ 2 + (1 - θ) * R₂ ^ 2 = M ^ 2 + τ * (R₁ - R₂) ^ 2 := by
    rw [hM, hτ]; ring
  have hN' : N ^ 2 ≤ M ^ 2 + τ * (4 * s ^ 2 * δ) - τ * E2 := by
    have h := mul_le_mul_of_nonneg_left hR hτ0
    rw [← hτ] at hN
    linarith
  -- the bound `B = M + τ (s δ / 2 - 2 E2 / 5)` for `N`
  have hE25 : E2 ≤ 25 / 4 := by
    have h52 : R₁ + R₂ ≤ 5 / 2 := by linarith
    have h00 : 0 ≤ R₁ + R₂ := by linarith
    calc E2 ≤ (R₁ + R₂) ^ 2 := hE'
      _ ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ h00 h52 2
      _ = 25 / 4 := by norm_num
  have hτE : τ * E2 ≤ 25 / 16 := by
    calc τ * E2 ≤ 1 / 4 * (25 / 4) := mul_le_mul hτ4 hE25 hE (by norm_num)
      _ = 25 / 16 := by norm_num
  have hτδ : 0 ≤ τ * (s * δ) := mul_nonneg hτ0 (mul_nonneg hs hδ)
  have hB0 : 0 ≤ M + τ * (s * δ / 2 - 2 / 5 * E2) := by linarith
  have hNB : N ^ 2 ≤ (M + τ * (s * δ / 2 - 2 / 5 * E2)) ^ 2 := by
    have hA1 : 0 ≤ τ * δ * (M * s - 4 * s ^ 2) := by
      have : 0 ≤ M * s - 4 * s ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hM1 hs]
      exact mul_nonneg (mul_nonneg hτ0 hδ) this
    have hA2 : 0 ≤ τ * E2 * (1 - 4 / 5 * M) :=
      mul_nonneg (mul_nonneg hτ0 hE) (by linarith)
    have hsq := _root_.sq_nonneg (τ * (s * δ / 2 - 2 / 5 * E2))
    have hexp : (M + τ * (s * δ / 2 - 2 / 5 * E2)) ^ 2 =
        M ^ 2 + (τ * δ * (M * s) - 4 / 5 * (τ * E2 * M)) + (τ * (s * δ / 2 - 2 / 5 * E2)) ^ 2 := by
      ring
    have hA1' : τ * δ * (M * s - 4 * s ^ 2) = τ * δ * (M * s) - τ * (4 * s ^ 2 * δ) := by ring
    have hA2' : τ * E2 * (1 - 4 / 5 * M) = τ * E2 - 4 / 5 * (τ * E2 * M) := by ring
    rw [hexp]
    linarith
  have hNle : N ≤ M + τ * (s * δ / 2 - 2 / 5 * E2) := (sq_le_sq₀ hN0 hB0).mp hNB
  -- the part of the room that pays for the modulus
  have hpay : τ * α * X2 ≤ τ * (s * δ / 2 + 2 / 5 * E2) := by
    have hτα : 0 ≤ τ * α := mul_nonneg hτ0 hα
    have h1 : τ * α * X2 ≤ τ * α * (2 * S * δ + 2 * E2) := mul_le_mul_of_nonneg_left hX hτα
    have h2 : τ * (4 * α * S * δ) ≤ τ * (s * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαs hδ) hτ0
    have h3 : τ * (α * E2) ≤ τ * (1 / 5 * E2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα5 hE) hτ0
    have e1 : τ * α * (2 * S * δ + 2 * E2) = 1 / 2 * (τ * (4 * α * S * δ)) + 2 * (τ * (α * E2)) := by
      ring
    have e2 : τ * (s * δ / 2 + 2 / 5 * E2) = 1 / 2 * (τ * (s * δ)) + 2 * (τ * (1 / 5 * E2)) := by
      ring
    rw [e2]; rw [e1] at h1
    linarith
  rw [← hτ, ← hM]
  have e3 : τ * (s * δ / 2 - 2 / 5 * E2) + τ * (s * δ / 2 + 2 / 5 * E2) = s * τ * δ := by ring
  linarith

omit [DecidableEq ι] in
/-- **The bodies of the jittered family are strongly convex.** For `0 ≤ s ≤ 1/4` the body
`Body v s I` is `(α, 2)`-uniformly convex whenever `0 ≤ α ≤ 1/5` and `4 α ∑ ‖v i‖² ≤ s`. -/
theorem body_uniformlyConvex (v : ι → E) {s : ℝ} (hs : 0 ≤ s) (hs4 : s ≤ 1 / 4) (I : Finset ι)
    {α : ℝ} (hα : 0 ≤ α) (hα5 : α ≤ 1 / 5) (hαs : 4 * α * ∑ i, ‖v i‖ ^ 2 ≤ s) :
    Lemmata.FrankWolfe.IsUniformlyConvexSet (Body v s I) α 2 := by
  intro x hx y hy θ hθ z hz
  obtain ⟨u, hu, hxu⟩ := near_of_mem_body hx
  obtain ⟨w, hw, hyw⟩ := near_of_mem_body hy
  have h0 : 0 ≤ θ := hθ.1
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hab : θ + (1 - θ) = 1 := by ring
  refine mem_body_of_near hs (mix_base hu hw h0 h1 hab) ?_
  have hc0 : 0 ≤ θ * (1 - θ) * α * ‖x - y‖ ^ (2 : ℝ) := by positivity
  -- the displacement from the mixed centre
  have e : θ • x + (1 - θ) • y + (θ * (1 - θ) * α * ‖x - y‖ ^ (2 : ℝ)) • z -
      center v (mix θ (1 - θ) u w) =
      (θ • (x - center v u) + (1 - θ) • (y - center v w)) +
        (θ * (1 - θ) * α * ‖x - y‖ ^ (2 : ℝ)) • z := by
    rw [center_mix]; simp only [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_nonneg hc0, Real.rpow_two]
  -- the mixed radius
  have hrad : 1 + radius s (mix θ (1 - θ) u w) =
      θ * (1 + radius s u) + (1 - θ) * (1 + radius s w) +
        s * (θ * (1 - θ)) * sq (fun i => u i - w i) := by
    unfold radius; rw [sq_mix u w hab]; ring
  rw [hrad]
  -- the squared norm of the mixed displacement
  have hN : ‖θ • (x - center v u) + (1 - θ) • (y - center v w)‖ ^ 2 ≤
      θ * (1 + radius s u) ^ 2 + (1 - θ) * (1 + radius s w) ^ 2 -
        θ * (1 - θ) * ‖(x - center v u) - (y - center v w)‖ ^ 2 := by
    rw [norm_sq_combo _ _ hab]
    have hp := pow_le_pow_left₀ (norm_nonneg _) hxu 2
    have hq := pow_le_pow_left₀ (norm_nonneg _) hyw 2
    nlinarith [mul_le_mul_of_nonneg_left hp h0, mul_le_mul_of_nonneg_left hq h1]
  -- the two displacements are at most `R₁ + R₂` apart
  have hE' : ‖(x - center v u) - (y - center v w)‖ ^ 2 ≤
      ((1 + radius s u) + (1 + radius s w)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hxu hyw)) 2
  -- the radii differ by at most `2 s ‖u - w‖`
  have hR : ((1 + radius s u) - (1 + radius s w)) ^ 2 ≤
      4 * s ^ 2 * sq (fun i => u i - w i) := by
    have h := sq_sub_sq_le hu hw
    have e2 : (1 + radius s u) - (1 + radius s w) = -(s * (sq u - sq w)) := by
      unfold radius; ring
    rw [e2, neg_sq, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h (_root_.sq_nonneg s)]
  -- the distance of the two points
  have hX : ‖x - y‖ ^ 2 ≤ 2 * (∑ i, ‖v i‖ ^ 2) * sq (fun i => u i - w i) +
      2 * ‖(x - center v u) - (y - center v w)‖ ^ 2 := by
    have e3 : x - y = (center v u - center v w) + ((x - center v u) - (y - center v w)) := by
      abel
    have h2 := norm_add_le (center v u - center v w) ((x - center v u) - (y - center v w))
    rw [← e3] at h2
    have h3 := center_sub_sq_le v u w
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [_root_.sq_nonneg (‖center v u - center v w‖ -
      ‖(x - center v u) - (y - center v w)‖)]
  have hrs (t : ι → ℝ) (ht : Base I t) : 1 ≤ 1 + radius s t ∧ 1 + radius s t ≤ 1 + s := by
    refine ⟨by linarith [radius_nonneg ht hs], ?_⟩
    unfold radius; nlinarith [sq_nonneg t]
  exact combo_bound h0 hθ.2 hs hs4 hα hα5 hαs (sq_nonneg _) (by positivity) (norm_nonneg _)
    (hrs u hu).1 (hrs u hu).2 (hrs w hw).1 (hrs w hw).2 hN hE' hR hX

omit [Fintype ι] [DecidableEq ι] in
/-- Uniform convexity of order two under scaling: the modulus is divided by the factor. -/
theorem uniformlyConvex_smul {C : Set E} {α : ℝ}
    (h : Lemmata.FrankWolfe.IsUniformlyConvexSet C α 2) {c : ℝ} (hc : 0 < c) :
    Lemmata.FrankWolfe.IsUniformlyConvexSet (c • C) (α / c) 2 := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ θ hθ z hz
  have key := Set.smul_mem_smul_set (a := c) (h x hx y hy θ hθ z hz)
  have e : θ • c • x + (1 - θ) • c • y + (θ * (1 - θ) * (α / c) * ‖c • x - c • y‖ ^ (2 : ℝ)) • z =
      c • (θ • x + (1 - θ) • y + (θ * (1 - θ) * α * ‖x - y‖ ^ (2 : ℝ)) • z) := by
    have e1 : θ * (1 - θ) * (α / c) * ‖c • x - c • y‖ ^ (2 : ℝ) =
        c * (θ * (1 - θ) * α * ‖x - y‖ ^ (2 : ℝ)) := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.rpow_two, Real.rpow_two,
        mul_pow]
      field_simp
    rw [e1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm θ c, mul_comm (1 - θ) c]
  rw [e]; exact key

end General

section Heights
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The heights of the vertices: within `η` of one. -/
theorem vertex_height {A η : ℝ} {v : ι → Ambient ι} (near : ∀ j, ‖v j - baseV A j‖ ≤ η)
    (i : ι) : 1 - η ≤ ⟪vert, v i⟫ ∧ ⟪vert, v i⟫ ≤ 1 + η := by
  have hb : ⟪(vert : Ambient ι), baseV A i⟫ = 1 := by rw [inner_vert]; rfl
  have h := abs_real_inner_le_norm (vert : Ambient ι) (v i - baseV A i)
  rw [norm_vert, one_mul, inner_sub_right, hb] at h
  have := abs_le.mp (h.trans (near i))
  constructor <;> linarith [this.1, this.2]

/-- Every point of a body of the jittered family has height at least `-(η + s)`. -/
theorem body_height_ge {A η s : ℝ} (hs : 0 ≤ s) {I : Finset ι} {v : ι → Ambient ι}
    (near : ∀ j, ‖v j - baseV A j‖ ≤ η) {x : Ambient ι} (hx : x ∈ Body v s I) :
    -(η + s) ≤ ⟪vert, x⟫ := by
  obtain ⟨u, hu, hd⟩ := near_of_mem_body hx
  have hrad : radius s u ≤ s := by unfold radius; nlinarith [sq_nonneg u]
  have h1 := abs_real_inner_le_norm (vert : Ambient ι) (x - center v u)
  rw [norm_vert, one_mul, inner_sub_right] at h1
  have h2 := (abs_le.mp (h1.trans hd)).1
  have hc : 1 - η ≤ ⟪vert, center v u⟫ := by
    have e : ⟪(vert : Ambient ι), center v u⟫ = ∑ i, u i * ⟪vert, v i⟫ := by
      unfold center; rw [inner_sum]; exact sum_congr rfl fun i _ => real_inner_smul_right _ _ _
    rw [e]
    calc 1 - η = ∑ i, u i * (1 - η) := by rw [← sum_mul, base_total hu, one_mul]
      _ ≤ ∑ i, u i * ⟪vert, v i⟫ :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vertex_height near i).1 (hu.1 i)
  linarith

/-- **The modulus of strong convexity is small.** If the vertices are within `η` of the base
vertices `(A e_j, 1)` and the body is `(α, 2)`-uniformly convex, then
`α ‖v i - v j‖² ≤ 4 (2 η + s)` for all vertices `v i`, `v j` of the body. -/
theorem modulus_le {A η s : ℝ} (hs : 0 ≤ s) {I : Finset ι} {v : ι → Ambient ι}
    (near : ∀ j, ‖v j - baseV A j‖ ≤ η) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {α : ℝ}
    (h : Lemmata.FrankWolfe.IsUniformlyConvexSet (Body v s I) α 2) :
    α * ‖v i - v j‖ ^ 2 ≤ 4 * (2 * η + s) := by
  have hn : ‖-(vert : Ambient ι)‖ = 1 := by rw [norm_neg, norm_vert]
  have hx : v i + (1 : ℝ) • -(vert : Ambient ι) ∈ Body v s I :=
    ball_point (vertex_mem v hi hs) hn zero_le_one
  have hy : v j + (1 : ℝ) • -(vert : Ambient ι) ∈ Body v s I :=
    ball_point (vertex_mem v hj hs) hn zero_le_one
  have hP := h _ hx _ hy (1 / 2) ⟨by norm_num, by norm_num⟩ _ hn
  have e : v i + (1 : ℝ) • -(vert : Ambient ι) - (v j + (1 : ℝ) • -(vert : Ambient ι)) =
      v i - v j := by abel
  rw [e, Real.rpow_two] at hP
  have hlow := body_height_ge hs near hP
  have hvv : ⟪(vert : Ambient ι), vert⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_vert]; norm_num
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right, hvv] at hlow
  have hi' := (vertex_height near i).2
  have hj' := (vertex_height near j).2
  linarith

/-- Two different vertices are at least `A - 2 η` apart. -/
theorem vertex_dist_ge {A η : ℝ} (hA : 0 ≤ A) {v : ι → Ambient ι}
    (near : ∀ j, ‖v j - baseV A j‖ ≤ η) {i j : ι} (hij : i ≠ j) : A - 2 * η ≤ ‖v i - v j‖ := by
  have h := PiLp.norm_apply_le (baseV A i - baseV A j) (some i)
  have e : (baseV A i - baseV A j) (some i) = A := by
    simp [baseV, embed, atom, hij]
  rw [e, Real.norm_eq_abs, abs_of_nonneg hA] at h
  have t : baseV A i - baseV A j = -(v i - baseV A i) + (v i - v j) + (v j - baseV A j) := by
    abel
  have h3 := norm_add₃_le (a := -(v i - baseV A i)) (b := v i - v j) (c := v j - baseV A j)
  rw [← t, norm_neg] at h3
  linarith [near i, near j]

end Heights

/-- The arithmetic behind the bound on the modulus: `X` is the distance of two vertices, `η` the
jitter, `s` the bulge and `k = T + 1`. -/
theorem modulus_bound {A η s β α k X : ℝ} (hA : 0 < A) (hβ : 0 < β) (hk : 1 ≤ k)
    (hηs : η + s ≤ 2 * η) (hηA : 2 * (2 * η) ≤ A / 1000)
    (hηP : η * (1000000 * k * (A + 36) ^ 2) = A ^ 2)
    (m : α / β * X ^ 2 ≤ 4 * (2 * η + s)) (d : A - 2 * η ≤ X) :
    α ≤ β / (100000000 * k) := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt α 0 with hα0 | hα0
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) hβ.le, mul_nonneg (neg_nonneg.mpr hα0)
      (by linarith : (0 : ℝ) ≤ k)]
  · -- the two vertices are far apart
    have hk0 : 0 < k := by linarith
    have hX : 1999 / 2000 * A ≤ X := by linarith
    have hX2 : (1999 / 2000 * A) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
    have hαβ : 0 < α / β := div_pos hα0 hβ
    have h1 : α / β * (1999 / 2000 * A) ^ 2 ≤ 12 * η := by
      have := mul_le_mul_of_nonneg_left hX2 hαβ.le
      linarith
    have h2 : α * (1999 / 2000 * A) ^ 2 ≤ 12 * η * β := by
      have h := mul_le_mul_of_nonneg_right h1 hβ.le
      have e : α / β * (1999 / 2000 * A) ^ 2 * β = α * (1999 / 2000 * A) ^ 2 := by field_simp
      linarith
    have h3 : A ^ 2 * (α * (1999 / 2000) ^ 2 * (1000000 * k * (A + 36) ^ 2)) ≤
        A ^ 2 * (12 * β) := by
      have h := mul_le_mul_of_nonneg_right h2
        (by positivity : (0 : ℝ) ≤ 1000000 * k * (A + 36) ^ 2)
      have e : 12 * η * β * (1000000 * k * (A + 36) ^ 2) = A ^ 2 * (12 * β) := by
        rw [← hηP]; ring
      have e' : α * (1999 / 2000 * A) ^ 2 * (1000000 * k * (A + 36) ^ 2) =
          A ^ 2 * (α * (1999 / 2000) ^ 2 * (1000000 * k * (A + 36) ^ 2)) := by ring
      linarith
    have h4 : α * (1999 / 2000) ^ 2 * (1000000 * k * (A + 36) ^ 2) ≤ 12 * β :=
      le_of_mul_le_mul_left h3 (by positivity)
    have hP : (1296 : ℝ) ≤ (A + 36) ^ 2 := by nlinarith
    have hαk : 0 ≤ α * k := by positivity
    have h5 : α * k * ((1999 / 2000) ^ 2 * 1000000 * 1296) ≤
        α * (1999 / 2000) ^ 2 * (1000000 * k * (A + 36) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hP
        (by positivity : (0 : ℝ) ≤ α * k * ((1999 / 2000) ^ 2 * 1000000))
      linarith
    have h6 : α * k * (12 * 100000000) ≤ α * k * ((1999 / 2000) ^ 2 * 1000000 * 1296) :=
      mul_le_mul_of_nonneg_left (by norm_num) hαk
    linarith

section Instances
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Strong convexity of the rescaled instances, with a small modulus.** Each body `(1/β) C` of
the normalized jittered family is `(α, 2)`-uniformly convex for some `α > 0`, and it is not
`(α, 2)`-uniformly convex for any `α > β / (10⁸ (T + 1))`. -/
theorem scaled_instance_convexity {β D : ℝ} (hβ : 0 < β) (hD : 2 < β * D) (T : ℕ) (a : ι)
    (Dt : Draw ι T) {J : Finset ι} (hJ : J ∈ instanceSets T a) :
    let C := instanceBody (unitScale β D) a T Dt (insert a J)
    (∃ α > 0, Lemmata.FrankWolfe.IsUniformlyConvexSet ((1 / β) • C) α 2) ∧
      ∀ α, Lemmata.FrankWolfe.IsUniformlyConvexSet ((1 / β) • C) α 2 →
        α ≤ β / (100000000 * ((T + 1 : ℕ) : ℝ)) := by
  intro C
  have hA : 0 < unitScale β D := unitScale_pos hD
  obtain ⟨hη, hb, hs0, hsb, hηs, hη1, -, hηA, hnbQ⟩ := settings hA ι T
  -- the bulge is at most `1/8`
  have hn : (1 : ℝ) ≤ (dim ι : ℝ) := by
    unfold dim; exact_mod_cast Fintype.card_pos (α := Option ι)
  have hQ : (1 : ℝ) ≤ (alphabet ι T : ℝ) := by
    unfold alphabet; exact_mod_cast (by omega : 1 ≤ 1 + 100 * nodes ι T * tests ι)
  have hbη : step (unitScale β D) ι T ≤ jitter (unitScale β D) T := by
    rw [← hnbQ]; nlinarith [mul_le_mul hn hQ zero_le_one (by linarith : (0 : ℝ) ≤ (dim ι : ℝ))]
  have hs4 : smooth (unitScale β D) ι T ≤ 1 / 4 := by nlinarith
  have hc : (0 : ℝ) < 1 / β := by positivity
  constructor
  · -- a positive modulus
    obtain ⟨Sv, hSv⟩ : ∃ Sv, Sv = ∑ i, ‖vtx (unitScale β D) a T Dt i‖ ^ 2 := ⟨_, rfl⟩
    have hSv0 : 0 ≤ Sv := by rw [hSv]; positivity
    have hpos : 0 < smooth (unitScale β D) ι T / (4 * (Sv + 1)) := by positivity
    have hα0 : 0 < min (1 / 5) (smooth (unitScale β D) ι T / (4 * (Sv + 1))) :=
      lt_min (by norm_num) hpos
    refine ⟨min (1 / 5) (smooth (unitScale β D) ι T / (4 * (Sv + 1))) / (1 / β),
      div_pos hα0 hc, uniformlyConvex_smul
        (body_uniformlyConvex _ hs0.le hs4 _ hα0.le (min_le_left _ _) ?_) hc⟩
    have h2 := min_le_right (1 / 5 : ℝ) (smooth (unitScale β D) ι T / (4 * (Sv + 1)))
    rw [le_div_iff₀ (by positivity)] at h2
    rw [← hSv]
    nlinarith
  · -- every modulus is small
    intro α hα
    have hC : Lemmata.FrankWolfe.IsUniformlyConvexSet C (α / β) 2 := by
      have h := uniformlyConvex_smul hα hβ
      rwa [smul_smul, mul_one_div_cancel hβ.ne', one_smul] at h
    obtain ⟨-, hcard⟩ := shell_info hJ
    have size : 1 < (insert a J).card := by rw [hcard]; omega
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp size
    have near := vtx_near hA a T Dt
    have m := modulus_le hs0.le near hi hj hC
    have d := vertex_dist_ge hA.le near hij
    have hk : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hηP : jitter (unitScale β D) T *
        (1000000 * ((T + 1 : ℕ) : ℝ) * (unitScale β D + 36) ^ 2) = unitScale β D ^ 2 := by
      unfold jitter; field_simp
    exact modulus_bound hA hβ hk hηs hηA hηP m d

end Instances

end Lemmata.FrankWolfePS.Unique

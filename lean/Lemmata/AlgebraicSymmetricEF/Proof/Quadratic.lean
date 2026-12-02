module

public import Lemmata.AlgebraicSymmetricEF.Proof.Tight
public import Lemmata.AlgebraicSymmetricEF.Proof.Count

@[expose] public section

/-!
# The quadratic lower bound for symmetric extensions

Theorem 6.2 of the paper: a symmetric extension, for the alternating group of degree `n ≥ 10`,
of a set with `k` suitable faces has at least `n k / 2` inequalities.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations MulAction

variable {n : ℕ} {E F κ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [Fintype κ] [MulAction (alternatingGroup (Fin n)) κ] {P : Set E} {L : AffineSubspace ℝ F}
  {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E} {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)}
  {η : alternatingGroup (Fin n) →* (E ≃ᵃ[ℝ] E)}

omit [Fintype κ] in
/-- The set of a symmetric extension is mapped into itself by the group. -/
theorem smul_mem_of_symmetric {G : Type*} [Group G] [MulAction G κ] {ρ : G →* (F ≃ᵃ[ℝ] F)}
    {η : G →* (E ≃ᵃ[ℝ] E)} (hsym : IsSymmetricExtension G P L s π ρ η) (g : G) {y : E}
    (hy : y ∈ P) : η g y ∈ P := by
  rw [← hsym.1] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨ρ g x, hsym.polyhedron_stable g x hx, hsym.2.2.2 g x hx⟩

/-- **The quadratic lower bound**, for faces given as convex extreme subsets. -/
theorem quadratic_lower_bound (hn : 10 ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) P L s π ρ η) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n) (H : ℕ → Subgroup (alternatingGroup (Fin n)))
    (ζ : ℕ → alternatingGroup (Fin n)) (B : ℕ → Set E) (v : ℕ → E)
    (hH : ∀ j ∈ J, HasSegmentOrbits (H j) j) (hζ : ∀ j ∈ J, IsExchange (ζ j) j)
    (hBconv : ∀ j ∈ J, Convex ℝ (B j)) (hBext : ∀ j ∈ J, IsExtreme ℝ P (B j))
    (hBinv : ∀ j ∈ J, ∀ h ∈ H j, ∀ x ∈ B j, η h x ∈ B j)
    (hv : ∀ j ∈ J, ∀ i ∈ J, v j ∈ B i) (hvζ : ∀ j ∈ J, η (ζ j) (v j) ∉ B j) :
    n * J.card ≤ 2 * Fintype.card κ := by
  classical
  rcases J.eq_empty_or_nonempty with hJ0 | ⟨j₀, hj₀⟩
  · simp [hJ0]
  have hne : Nonempty {j // j ∈ J} := ⟨⟨j₀, hj₀⟩⟩
  have hPconv : Convex ℝ P := IsExtension.convex hsym.1
  -- a point of all the faces that every exchange moves out of its face
  set vbar : E := avg fun j : {j // j ∈ J} => v j with hvbar
  have hvbarB : ∀ i ∈ J, vbar ∈ B i := fun i hi =>
    avg_mem (hBconv i hi) fun j => hv j j.2 i hi
  have hvbarζ : ∀ j ∈ J, η (ζ j) vbar ∉ B j := by
    intro j hj hcon
    have h1 : η (ζ j) vbar = avg fun i : {j // j ∈ J} => η (ζ j) (v i) :=
      map_avg (η (ζ j)).toAffineMap _
    rw [h1] at hcon
    have h2 := mem_of_avg_mem_extreme hPconv (hBext j hj)
      (x := fun i : {j // j ∈ J} => η (ζ j) (v i))
      (fun i => smul_mem_of_symmetric hsym (ζ j) ((hBext i i.2).subset (hv i i.2 i i.2)))
      hcon ⟨j, hj⟩
    exact hvζ j hj h2
  have hvbarP : vbar ∈ P := (hBext j₀ hj₀).subset (hvbarB j₀ hj₀)
  rw [← hsym.1] at hvbarP
  obtain ⟨w, hw, hwv⟩ := hvbarP
  refine card_bound hn J hJ H ζ hH hζ {T | s T w = 0} fun j hj => ?_
  have : Fintype (H j) := Fintype.ofFinite _
  exact exists_tight_row hsym (H j) (ζ j) (hBconv j hj) (hBext j hj) (hBinv j hj) hw
    (by rw [hwv]; exact hvbarB j hj) (by rw [hwv]; exact hvbarζ j hj)

/-- The points of a convex set at which an affine function, nonnegative on the set, vanishes
form a convex extreme subset. -/
theorem isExtreme_zero_set (hP : Convex ℝ P) (f : E →ᵃ[ℝ] ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) :
    Convex ℝ {x | x ∈ P ∧ f x = 0} ∧ IsExtreme ℝ P {x | x ∈ P ∧ f x = 0} := by
  constructor
  · intro x hx y hy a b ha hb hab
    refine ⟨hP hx.1 hy.1 ha hb hab, ?_⟩
    have h1 : f (a • x + b • y) = a * f x + b * f y := by
      have h2 := Convex.combo_affine_apply (f := f) (x := x) (y := y) hab
      simpa using h2
    rw [h1, hx.2, hy.2]
    ring
  · refine ⟨fun x hx => hx.1, ?_⟩
    rintro x hx y hy z ⟨hzP, hz⟩ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hx, ?_⟩
    have h1 : f (a • x + b • y) = a * f x + b * f y := by
      have h2 := Convex.combo_affine_apply (f := f) (x := x) (y := y) hab
      simpa using h2
    rw [h1] at hz
    have hfx := hf x hx
    have hfy := hf y hy
    have h3 : a * f x = 0 := by nlinarith [mul_nonneg ha.le hfx, mul_nonneg hb.le hfy]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 ha.ne'
    · exact h4

/-- **The quadratic lower bound**, for faces given by inequalities: `f j` is an affine function
that is nonnegative on `P`, and the face is the set of the points of `P` at which it
vanishes. -/
theorem quadratic_lower_bound_faces (hn : 10 ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) P L s π ρ η) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n) (H : ℕ → Subgroup (alternatingGroup (Fin n)))
    (ζ : ℕ → alternatingGroup (Fin n)) (f : ℕ → E →ᵃ[ℝ] ℝ) (v : ℕ → E)
    (hH : ∀ j ∈ J, HasSegmentOrbits (H j) j) (hζ : ∀ j ∈ J, IsExchange (ζ j) j)
    (hf : ∀ j ∈ J, ∀ x ∈ P, 0 ≤ f j x)
    (hfinv : ∀ j ∈ J, ∀ h ∈ H j, ∀ x ∈ P, f j x = 0 → f j (η h x) = 0)
    (hvP : ∀ j ∈ J, v j ∈ P) (hv : ∀ j ∈ J, ∀ i ∈ J, f i (v j) = 0)
    (hvζ : ∀ j ∈ J, f j (η (ζ j) (v j)) ≠ 0) :
    n * J.card ≤ 2 * Fintype.card κ := by
  have hPconv : Convex ℝ P := IsExtension.convex hsym.1
  refine quadratic_lower_bound hn hsym J hJ H ζ (fun j => {x | x ∈ P ∧ f j x = 0}) v hH hζ
    (fun j hj => (isExtreme_zero_set hPconv (f j) (hf j hj)).1)
    (fun j hj => (isExtreme_zero_set hPconv (f j) (hf j hj)).2)
    (fun j hj h hh x hx => ⟨smul_mem_of_symmetric hsym h hx.1, hfinv j hj h hh x hx.1 hx.2⟩)
    (fun j hj i hi => ⟨hvP j hj, hv j hj i hi⟩) (fun j hj hcon => hvζ j hj hcon.2)

/-- **Orbit sizes.** If the alternating group of degree `n ≥ 10` acts on a set with fewer than
`n (n - 1) / 2` elements, every orbit has one element or `n` elements. -/
theorem ncard_orbit (hn : 10 ≤ n) (hκ : 2 * Fintype.card κ < n * (n - 1)) (k : κ) :
    (orbit (alternatingGroup (Fin n)) k).ncard = 1 ∨
      (orbit (alternatingGroup (Fin n)) k).ncard = n := by
  rcases stabilizer_eq_top_or_point hn hκ k with h | ⟨i, h⟩
  · left
    rw [← index_stabilizer, h, Subgroup.index_top]
  · right
    have : IsPretransitive (alternatingGroup (Fin n)) (Fin n) :=
      alternatingGroup.isPretransitive_of_three_le_card (Fin n)
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    rw [← index_stabilizer, h, index_stabilizer_of_transitive, Nat.card_eq_fintype_card,
      Fintype.card_fin]

end Lemmata.AlgebraicSymmetricEF.Proof

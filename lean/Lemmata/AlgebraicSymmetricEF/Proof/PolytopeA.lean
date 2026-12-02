module

public import Lemmata.AlgebraicSymmetricEF.Proof.LogBound

@[expose] public section

/-!
# The polytope of Section 4

The polytope `𝔸_n` consists of the points `x` of the unit cube with
`∑ |x i - 1/2| ≤ (n - 1) / 2`. Writing `x i - 1/2 = y i - z i` with `y i, z i ≥ 0`,
`y i + z i ≤ 1/2` and `∑ (y i + z i) = (n - 1) / 2` gives an extension with `3n` inequalities
that is symmetric for every group acting on the coordinates. The points with one coordinate
`1/2` and the other coordinates `0` or `1` lie in the polytope and have pairwise different sets
of tight box inequalities, so every extension has at least `log₂ (n 2^(n-1))` inequalities.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations

variable {n : ℕ}

/-! ### The lower bound -/

/-- The point with the coordinate `1/2` at `p.1` and the coordinates `0` or `1` given by `p.2`
elsewhere. -/
noncomputable def halfPoint (p : (i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool)) : Fin n → ℝ :=
  fun i => if h : i = p.1 then 1 / 2 else if p.2 ⟨i, h⟩ then 1 else 0

theorem halfPoint_self (p : (i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool)) :
    halfPoint p p.1 = 1 / 2 := by
  simp [halfPoint]

theorem halfPoint_of_ne (p : (i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool)) {i : Fin n}
    (h : i ≠ p.1) : halfPoint p i = if p.2 ⟨i, h⟩ then 1 else 0 := by
  simp [halfPoint, h]

theorem halfPoint_nonneg (p : (i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool)) (i : Fin n) :
    0 ≤ halfPoint p i := by
  by_cases h : i = p.1
  · rw [h, halfPoint_self]
    norm_num
  · rw [halfPoint_of_ne p h]
    split_ifs <;> norm_num

theorem halfPoint_le_one (p : (i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool)) (i : Fin n) :
    halfPoint p i ≤ 1 := by
  by_cases h : i = p.1
  · rw [h, halfPoint_self]
    norm_num
  · rw [halfPoint_of_ne p h]
    split_ifs <;> norm_num

theorem halfPoint_mem (p : (i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool)) :
    halfPoint p ∈ polytopeA n := by
  classical
  refine ⟨fun i => ⟨halfPoint_nonneg p i, halfPoint_le_one p i⟩, fun S => ?_⟩
  have h1 : 0 ≤ ∑ i ∈ S, halfPoint p i := Finset.sum_nonneg fun i _ => halfPoint_nonneg p i
  have h2 : 0 ≤ ∑ i ∈ Sᶜ, (1 - halfPoint p i) :=
    Finset.sum_nonneg fun i _ => by linarith [halfPoint_le_one p i]
  by_cases hS : p.1 ∈ S
  · have h3 := Finset.single_le_sum (f := fun i => halfPoint p i)
      (fun i _ => halfPoint_nonneg p i) hS
    simp only [halfPoint_self] at h3
    linarith
  · have h3 := Finset.single_le_sum (f := fun i => 1 - halfPoint p i)
      (fun i _ => by linarith [halfPoint_le_one p i]) (Finset.mem_compl.mpr hS)
    simp only [halfPoint_self] at h3
    linarith

/-- The box inequalities `x i ≥ 0` and `1 - x i ≥ 0`. -/
noncomputable def boxFn (n : ℕ) : Fin n ⊕ Fin n → (Fin n → ℝ) →ᵃ[ℝ] ℝ
  | Sum.inl i => (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  | Sum.inr i => AffineMap.const ℝ _ 1 - (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap

theorem boxFn_inl (i : Fin n) (x : Fin n → ℝ) : boxFn n (Sum.inl i) x = x i := rfl

theorem boxFn_inr (i : Fin n) (x : Fin n → ℝ) : boxFn n (Sum.inr i) x = 1 - x i := rfl

/-- Two of the points with the same tight box inequalities are equal. -/
theorem halfPoint_injective (p p' : (i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool))
    (h : ∀ k, boxFn n k (halfPoint p) = 0 ↔ boxFn n k (halfPoint p') = 0) : p = p' := by
  have h0 : ∀ i, halfPoint p i = 0 ↔ halfPoint p' i = 0 := fun i => h (Sum.inl i)
  have h1 : ∀ i, halfPoint p i = 1 ↔ halfPoint p' i = 1 := fun i => by
    have h2 := h (Sum.inr i)
    rw [boxFn_inr, boxFn_inr, sub_eq_zero, sub_eq_zero] at h2
    exact ⟨fun h3 => (h2.mp h3.symm).symm, fun h3 => (h2.mpr h3.symm).symm⟩
  obtain ⟨i₀, ε⟩ := p
  obtain ⟨i₀', ε'⟩ := p'
  have hi : i₀ = i₀' := by
    by_contra hne
    have h2 : halfPoint ⟨i₀', ε'⟩ i₀ = if ε' ⟨i₀, hne⟩ then 1 else 0 :=
      halfPoint_of_ne ⟨i₀', ε'⟩ hne
    have h3 : halfPoint ⟨i₀, ε⟩ i₀ = 1 / 2 := halfPoint_self ⟨i₀, ε⟩
    by_cases hε : ε' ⟨i₀, hne⟩
    · rw [ite_eq_left hε] at h2
      have := (h1 i₀).mpr h2
      rw [h3] at this
      norm_num at this
    · rw [ite_eq_right hε] at h2
      have := (h0 i₀).mpr h2
      rw [h3] at this
      norm_num at this
  subst hi
  congr 1
  funext ⟨i, hi⟩
  have h2 : halfPoint ⟨i₀, ε⟩ i = if ε ⟨i, hi⟩ then 1 else 0 := halfPoint_of_ne ⟨i₀, ε⟩ hi
  have h3 : halfPoint ⟨i₀, ε'⟩ i = if ε' ⟨i, hi⟩ then 1 else 0 := halfPoint_of_ne ⟨i₀, ε'⟩ hi
  have h4 := h1 i
  rw [h2, h3] at h4
  by_cases hε : ε ⟨i, hi⟩ <;> by_cases hε' : ε' ⟨i, hi⟩ <;> simp_all

/-- The number of the points. -/
theorem card_halfPoints :
    Fintype.card ((i₀ : Fin n) × ({i : Fin n // i ≠ i₀} → Bool)) = n * 2 ^ (n - 1) := by
  classical
  rw [Fintype.card_sigma]
  have h1 : ∀ i₀ : Fin n, Fintype.card ({i : Fin n // i ≠ i₀} → Bool) = 2 ^ (n - 1) := by
    intro i₀
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun i₀ _ => h1 i₀, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **The lower bound for the polytope.** An extension of `𝔸_n` with `r` inequalities has
`n 2^(n-1) ≤ 2^r`. -/
theorem polytopeA_lower (n r : ℕ) (hr : xc (polytopeA n) ≤ r) : n * 2 ^ (n - 1) ≤ 2 ^ r := by
  have h := card_le_two_pow_of_xc (polytopeA n) (boxFn n) (halfPoint (n := n)) Finset.univ r
    halfPoint_mem (fun k x hx => by
      rcases k with i | i
      · rw [boxFn_inl]
        exact (hx.1 i).1
      · rw [boxFn_inr]
        linarith [(hx.1 i).2])
    (fun p _ p' _ hpp' => halfPoint_injective p p' hpp') hr
  rwa [Finset.card_univ, card_halfPoints] at h

/-! ### The symmetric extension -/

/-- The affine function `(y, z) ↦ ∑ (y i + z i) - (n - 1) / 2`. -/
noncomputable def sumFn (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) →ᵃ[ℝ] ℝ :=
  ((∑ i, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) ∘ₗ LinearMap.fst ℝ _ _ +
      (∑ i, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) ∘ₗ LinearMap.snd ℝ _ _).toAffineMap -
    AffineMap.const ℝ _ (((n : ℝ) - 1) / 2)

theorem sumFn_apply (y z : Fin n → ℝ) :
    sumFn n (y, z) = ∑ i, y i + ∑ i, z i - ((n : ℝ) - 1) / 2 := by
  simp [sumFn]

/-- The `3n` inequalities `y i ≥ 0`, `z i ≥ 0` and `1/2 - y i - z i ≥ 0`. -/
noncomputable def ineqA (n : ℕ) :
    Fin n ⊕ Fin n ⊕ Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) →ᵃ[ℝ] ℝ
  | Sum.inl i =>
      ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ _ _).toAffineMap
  | Sum.inr (Sum.inl i) =>
      ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ _ _).toAffineMap
  | Sum.inr (Sum.inr i) =>
      AffineMap.const ℝ _ (1 / 2) -
        ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ _ _ +
          (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ _ _).toAffineMap

theorem ineqA_y (i : Fin n) (y z : Fin n → ℝ) : ineqA n (Sum.inl i) (y, z) = y i := rfl

theorem ineqA_z (i : Fin n) (y z : Fin n → ℝ) :
    ineqA n (Sum.inr (Sum.inl i)) (y, z) = z i := rfl

theorem ineqA_c (i : Fin n) (y z : Fin n → ℝ) :
    ineqA n (Sum.inr (Sum.inr i)) (y, z) = 1 / 2 - (y i + z i) := rfl

/-- The projection `(y, z) ↦ y - z + 1/2`. -/
noncomputable def projA (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) →ᵃ[ℝ] (Fin n → ℝ) :=
  (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ) - LinearMap.snd ℝ _ _).toAffineMap +
    AffineMap.const ℝ _ (fun _ => (1 / 2 : ℝ))

theorem projA_apply (y z : Fin n → ℝ) (i : Fin n) : projA n (y, z) i = y i - z i + 1 / 2 :=
  rfl

/-- The sum of the coordinates is invariant under permutations of the coordinates. -/
theorem sum_coordAction {G : Type*} [Group G] [MulAction G (Fin n)] (g : G) (y : Fin n → ℝ) :
    ∑ i, coordAction G (Fin n) g y i = ∑ i, y i := by
  simp only [coordAction_apply]
  exact Equiv.sum_comp (MulAction.toPerm g⁻¹) y

/-- The image of the polyhedron is the polytope. -/
theorem image_polyhedronA (n : ℕ) :
    projA n '' polyhedron (zeroLocus fun _ : Unit => sumFn n) (ineqA n) = polytopeA n := by
  classical
  ext x
  constructor
  · rintro ⟨⟨y, z⟩, ⟨hL, hs⟩, rfl⟩
    have hsum : ∑ i, y i + ∑ i, z i = ((n : ℝ) - 1) / 2 := by
      have h1 := hL ()
      rw [sumFn_apply] at h1
      linarith
    have hy : ∀ i, 0 ≤ y i := fun i => hs (Sum.inl i)
    have hz : ∀ i, 0 ≤ z i := fun i => hs (Sum.inr (Sum.inl i))
    have hc : ∀ i, y i + z i ≤ 1 / 2 := fun i => by
      have h1 := hs (Sum.inr (Sum.inr i))
      rw [ineqA_c] at h1
      linarith
    refine ⟨fun i => ⟨?_, ?_⟩, fun S => ?_⟩
    · rw [projA_apply]
      linarith [hy i, hz i, hc i]
    · rw [projA_apply]
      linarith [hy i, hz i, hc i]
    · have h1 : ∑ i ∈ S, (1 / 2 - (y i + z i)) ≤ ∑ i ∈ S, projA n (y, z) i :=
        Finset.sum_le_sum fun i _ => by
          rw [projA_apply]
          linarith [hy i]
      have h2 : ∑ i ∈ Sᶜ, (1 / 2 - (y i + z i)) ≤ ∑ i ∈ Sᶜ, (1 - projA n (y, z) i) :=
        Finset.sum_le_sum fun i _ => by
          rw [projA_apply]
          linarith [hz i]
      have h3 := Finset.sum_add_sum_compl S fun i => (1 / 2 - (y i + z i) : ℝ)
      have h4 : ∑ i, (1 / 2 - (y i + z i) : ℝ) = (n : ℝ) * (1 / 2) - (∑ i, y i + ∑ i, z i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      linarith
  · rintro ⟨hbox, hS⟩
    set a : Fin n → ℝ := fun i => |x i - 1 / 2| with ha
    have ha_le : ∀ i, a i ≤ 1 / 2 := fun i => by
      rw [ha]
      exact abs_le.mpr ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩
    have ha_nn : ∀ i, 0 ≤ a i := fun i => abs_nonneg _
    set A : ℝ := ∑ i, a i with hA
    -- the inequality for the set of the coordinates below `1/2`
    have hAle : A ≤ ((n : ℝ) - 1) / 2 := by
      have h1 := hS (Finset.univ.filter fun i => x i ≤ 1 / 2)
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => x i ≤ 1 / 2), x i =
          ∑ i ∈ Finset.univ.filter (fun i => x i ≤ 1 / 2), (1 / 2 - a i) :=
        Finset.sum_congr rfl fun i hi => by
          have h3 : x i ≤ 1 / 2 := (Finset.mem_filter.mp hi).2
          rw [ha]
          simp only
          rw [abs_of_nonpos (by linarith)]
          ring
      have h3 : ∑ i ∈ (Finset.univ.filter fun i => x i ≤ 1 / 2)ᶜ, (1 - x i) =
          ∑ i ∈ (Finset.univ.filter fun i => x i ≤ 1 / 2)ᶜ, (1 / 2 - a i) :=
        Finset.sum_congr rfl fun i hi => by
          have h4 : ¬ x i ≤ 1 / 2 := fun h => by
            rw [Finset.mem_compl] at hi
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [ha]
          simp only
          rw [abs_of_nonneg (by linarith)]
          ring
      have h4 := Finset.sum_add_sum_compl (Finset.univ.filter fun i => x i ≤ 1 / 2)
        fun i => (1 / 2 - a i : ℝ)
      have h5 : ∑ i, (1 / 2 - a i : ℝ) = (n : ℝ) * (1 / 2) - A := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [h2, h3, h4, h5] at h1
      linarith
    set D : ℝ := (n : ℝ) * (1 / 2) - A with hD
    have hDpos : 0 < D := by
      rw [hD]
      linarith
    set lam : ℝ := (((n : ℝ) - 1) / 2 - A) / D with hlam
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hDpos.le
    have hlam1 : lam ≤ 1 := by
      rw [hlam, div_le_one hDpos, hD]
      linarith
    have hlamD : lam * D = ((n : ℝ) - 1) / 2 - A := div_mul_cancel₀ _ hDpos.ne'
    set t : Fin n → ℝ := fun i => a i + lam * (1 / 2 - a i) with ht
    have ht_ge : ∀ i, a i ≤ t i := fun i => by
      rw [ht]
      simp only
      nlinarith [ha_le i]
    have ht_le : ∀ i, t i ≤ 1 / 2 := fun i => by
      rw [ht]
      simp only
      nlinarith [ha_le i]
    have ht_sum : ∑ i, t i = ((n : ℝ) - 1) / 2 := by
      have h1 : ∑ i, (1 / 2 - a i : ℝ) = D := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hlamD]
      ring
    refine ⟨(fun i => (t i + (x i - 1 / 2)) / 2, fun i => (t i - (x i - 1 / 2)) / 2),
      ⟨fun _ => ?_, fun k => ?_⟩, ?_⟩
    · rw [sumFn_apply, ← Finset.sum_add_distrib]
      have h1 : ∑ i, ((t i + (x i - 1 / 2)) / 2 + (t i - (x i - 1 / 2)) / 2) = ∑ i, t i :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, ht_sum]
      ring
    · rcases k with i | i | i
      · rw [ineqA_y]
        have h1 := neg_abs_le (x i - 1 / 2)
        have h2 := ht_ge i
        simp only [ha] at h2
        linarith
      · rw [ineqA_z]
        have h1 := le_abs_self (x i - 1 / 2)
        have h2 := ht_ge i
        simp only [ha] at h2
        linarith
      · rw [ineqA_c]
        have h1 := ht_le i
        linarith
    · funext i
      rw [projA_apply]
      ring

/-- **The symmetric extension of the polytope.** For every group acting on the coordinates,
`𝔸_n` has a symmetric extension with `3n` inequalities. -/
theorem polytopeA_symmetric (n : ℕ) (G : Type*) [Group G] [MulAction G (Fin n)] :
    IsSymmetricExtension G (polytopeA n) (zeroLocus fun _ : Unit => sumFn n) (ineqA n)
      (projA n) (prodAction (coordAction G (Fin n)) (coordAction G (Fin n)))
      (coordAction G (Fin n)) := by
  refine ⟨image_polyhedronA n, ?_, ?_, ?_⟩
  · rintro g ⟨y, z⟩ hx _
    have h1 := hx.1 ()
    rw [sumFn_apply] at h1
    change sumFn n (coordAction G (Fin n) g y, coordAction G (Fin n) g z) = 0
    rw [sumFn_apply, sum_coordAction, sum_coordAction]
    exact h1
  · rintro g k ⟨y, z⟩ _
    change ineqA n (g • k) (coordAction G (Fin n) g y, coordAction G (Fin n) g z) = _
    rcases k with i | i | i
    · rw [Sum.smul_inl, ineqA_y, ineqA_y, coordAction_apply, inv_smul_smul]
    · rw [Sum.smul_inr, Sum.smul_inl, ineqA_z, ineqA_z, coordAction_apply, inv_smul_smul]
    · rw [Sum.smul_inr, Sum.smul_inr, ineqA_c, ineqA_c, coordAction_apply, coordAction_apply,
        inv_smul_smul]
  · rintro g ⟨y, z⟩ _
    funext i
    change projA n (coordAction G (Fin n) g y, coordAction G (Fin n) g z) i = _
    rw [projA_apply, coordAction_apply, coordAction_apply, coordAction_apply, projA_apply]

/-- The extension complexity of `𝔸_n` is at most `3n`. -/
theorem xc_polytopeA_le (n : ℕ) : xc (polytopeA n) ≤ (3 * n : ℕ) := by
  have h : IsExtension (polytopeA n) (zeroLocus fun _ : Unit => sumFn n) (ineqA n)
      (projA n) := image_polyhedronA n
  have h1 := h.xc_le
  have h2 : Fintype.card (Fin n ⊕ Fin n ⊕ Fin n) = 3 * n := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    omega
  rwa [h2] at h1

end Lemmata.AlgebraicSymmetricEF.Proof

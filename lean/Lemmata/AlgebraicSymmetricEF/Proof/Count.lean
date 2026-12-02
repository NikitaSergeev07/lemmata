module

public import Lemmata.AlgebraicSymmetricEF.Proof.Orbits

@[expose] public section

/-!
# Counting the orbits that cut off the points

Let the alternating group act on a set `κ` with fewer than `n (n - 1) / 2` elements, and let `Z`
be a subset of `κ`. An orbit whose elements are not fixed is a copy of the `n` points. If for
every `j` in a set `J` some element `T` has `h • T ∈ Z` for all `h` in a subgroup with the
segment orbits for `j`, and `ζ⁻¹ • h • T ∉ Z` for some `h` and an exchange `ζ` for `j`, then
every such orbit serves at most two values of `j`, so `κ` has at least `n |J| / 2` elements.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Equiv Equiv.Perm MulAction

variable {n : ℕ} {κ : Type*}

/-- If `T` has the stabilizer of the point `i`, two group elements agree on `T` exactly if they
agree on `i`. -/
theorem smul_eq_smul_iff [MulAction (alternatingGroup (Fin n)) κ] {T : κ} {i : Fin n}
    (h : stabilizer (alternatingGroup (Fin n)) T = stabilizer (alternatingGroup (Fin n)) i)
    (g g' : alternatingGroup (Fin n)) : g • T = g' • T ↔ g • i = g' • i := by
  have h1 : g • T = g' • T ↔ g'⁻¹ * g ∈ stabilizer (alternatingGroup (Fin n)) T := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  have h2 : g • i = g' • i ↔ g'⁻¹ * g ∈ stabilizer (alternatingGroup (Fin n)) i := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  rw [h1, h2, h]

/-- If `T` has the stabilizer of the point `i`, then `g • T` has the stabilizer of `g • i`. -/
theorem stabilizer_smul_of_eq [MulAction (alternatingGroup (Fin n)) κ] {T : κ} {i : Fin n}
    (h : stabilizer (alternatingGroup (Fin n)) T = stabilizer (alternatingGroup (Fin n)) i)
    (g : alternatingGroup (Fin n)) :
    stabilizer (alternatingGroup (Fin n)) (g • T) =
      stabilizer (alternatingGroup (Fin n)) (g • i) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj, h]

/-- The pattern of a set `Zr` of points that contains the orbit of `ℓ` under a subgroup with
the segment orbits for `j` and misses a point `ζ⁻¹ • h • ℓ`, for an exchange `ζ`: it contains
the first `j` points and misses the point `j`, or it contains the points from `j` on and misses
the point `j - 1`. -/
theorem segment_pattern {H : Subgroup (alternatingGroup (Fin n))}
    {ζ : alternatingGroup (Fin n)} {j : ℕ} (hH : HasSegmentOrbits H j) (hζ : IsExchange ζ j)
    (Zr : Fin n → Prop) (ℓ : Fin n) (hA : ∀ h ∈ H, Zr (h • ℓ))
    (hB : ∃ h ∈ H, ¬ Zr (ζ⁻¹ • h • ℓ)) :
    ((ℓ : ℕ) < j → (∀ i : Fin n, (i : ℕ) < j → Zr i) ∧ ∃ i : Fin n, (i : ℕ) = j ∧ ¬ Zr i) ∧
      (¬ (ℓ : ℕ) < j →
        (∀ i : Fin n, j ≤ (i : ℕ) → Zr i) ∧ ∃ i : Fin n, (i : ℕ) + 1 = j ∧ ¬ Zr i) := by
  obtain ⟨h, hh, hnot⟩ := hB
  set i₁ : Fin n := h • ℓ with hi₁
  set i₂ : Fin n := ζ⁻¹ • i₁ with hi₂
  have hζi₂ : (ζ : Perm (Fin n)) i₂ = i₁ := by
    change ζ • i₂ = i₁
    rw [hi₂, smul_inv_smul]
  have hex := hζ i₂
  rw [hζi₂] at hex
  have hpres : (i₁ : ℕ) < j ↔ (ℓ : ℕ) < j := hH.1 h hh ℓ
  constructor
  · intro hℓ
    have hfirst : ∀ i : Fin n, (i : ℕ) < j → Zr i := fun i hi => by
      obtain ⟨h', hh', hh'i⟩ := hH.2.1 ℓ i hℓ hi
      have := hA h' hh'
      rwa [smul_point, hh'i] at this
    refine ⟨hfirst, i₂, ?_, hnot⟩
    rcases hex.mp (hpres.mpr hℓ) with h1 | h1
    · exact absurd (hfirst i₂ (by omega)) hnot
    · exact h1
  · intro hℓ
    have hlast : ∀ i : Fin n, j ≤ (i : ℕ) → Zr i := fun i hi => by
      obtain ⟨h', hh', hh'i⟩ := hH.2.2 ℓ i (by omega) hi
      have := hA h' hh'
      rwa [smul_point, hh'i] at this
    refine ⟨hlast, i₂, ?_, hnot⟩
    have h1 : ¬ ((i₂ : ℕ) + 1 < j ∨ (i₂ : ℕ) = j) := fun hcon => hℓ (hpres.mp (hex.mpr hcon))
    by_contra h2
    exact hnot (hlast i₂ (by omega))

/-- **The count.** Let the alternating group of degree `n ≥ 10` act on a finite set `κ`, and
let `Z` be a subset of `κ`. For every `j` in a set `J` of numbers between `1` and `n - 1`, let
`H j` have the segment orbits for `j`, let `ζ j` be an exchange for `j`, and let some `T` have
`h • T ∈ Z` for all `h ∈ H j` and `(ζ j)⁻¹ • h • T ∉ Z` for some `h ∈ H j`. Then
`n |J| ≤ 2 |κ|`. -/
theorem card_bound [Fintype κ] [MulAction (alternatingGroup (Fin n)) κ] (hn : 10 ≤ n)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < n)
    (H : ℕ → Subgroup (alternatingGroup (Fin n))) (ζ : ℕ → alternatingGroup (Fin n))
    (hH : ∀ j ∈ J, HasSegmentOrbits (H j) j) (hζ : ∀ j ∈ J, IsExchange (ζ j) j) (Z : Set κ)
    (hT : ∀ j ∈ J, ∃ T : κ, (∀ h ∈ H j, h • T ∈ Z) ∧ ∃ h ∈ H j, (ζ j)⁻¹ • h • T ∉ Z) :
    n * J.card ≤ 2 * Fintype.card κ := by
  classical
  rcases J.eq_empty_or_nonempty with hJ0 | hJne
  · simp [hJ0]
  have hJcard : J.card ≤ n - 1 := by
    have h1 : J ⊆ Finset.Ico 1 n := fun j hj => Finset.mem_Ico.mpr (hJ j hj)
    simpa using Finset.card_le_card h1
  by_cases hbig : n * (n - 1) ≤ 2 * Fintype.card κ
  · exact (Nat.mul_le_mul_left n hJcard).trans hbig
  push Not at hbig
  have hstab := fun k : κ => stabilizer_eq_top_or_point hn hbig k
  obtain ⟨j₀, hj₀⟩ := hJne
  obtain ⟨T₀, -⟩ := hT j₀ hj₀
  have hκ : Nonempty κ := ⟨T₀⟩
  have hFin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  choose! T hTa hTb using hT
  -- every `T j` has the stabilizer of a point
  have hlab : ∀ j ∈ J, ∃ i : Fin n, stabilizer (alternatingGroup (Fin n)) (T j) =
      stabilizer (alternatingGroup (Fin n)) i := by
    intro j hj
    rcases hstab (T j) with htop | hpt
    · exfalso
      obtain ⟨h, hh, hnot⟩ := hTb j hj
      have h1 : ∀ g : alternatingGroup (Fin n), g • T j = T j := fun g => by
        have h2 : g ∈ stabilizer (alternatingGroup (Fin n)) (T j) := by
          rw [htop]
          exact Subgroup.mem_top g
        exact h2
      apply hnot
      rw [h1 h, h1 (ζ j)⁻¹]
      have h3 := hTa j hj 1 (H j).one_mem
      rwa [one_smul] at h3
    · exact hpt
  choose! lab hlabeq using hlab
  let i₀ : Fin n := ⟨0, by omega⟩
  have htrans : ∀ i : Fin n, ∃ g : alternatingGroup (Fin n), g • i₀ = i := by
    have : IsPretransitive (alternatingGroup (Fin n)) (Fin n) :=
      alternatingGroup.isPretransitive_of_three_le_card (Fin n)
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    exact fun i => exists_smul_eq (alternatingGroup (Fin n)) i₀ i
  choose γ hγ using htrans
  -- the element with the label `i₀` in the orbit of `T j`
  obtain ⟨r, hrdef⟩ : ∃ r : ℕ → κ, ∀ j, r j = (γ (lab j))⁻¹ • T j := ⟨_, fun _ => rfl⟩
  have hr : ∀ j ∈ J, stabilizer (alternatingGroup (Fin n)) (r j) =
      stabilizer (alternatingGroup (Fin n)) i₀ := by
    intro j hj
    rw [hrdef, stabilizer_smul_of_eq (hlabeq j hj) (γ (lab j))⁻¹]
    congr 1
    rw [inv_smul_eq_iff, hγ]
  have hTr : ∀ j, T j = γ (lab j) • r j := fun j => by rw [hrdef, smul_inv_smul]
  have hZ1 : ∀ j ∈ J, ∀ g : alternatingGroup (Fin n), g • T j = γ (g • lab j) • r j := by
    intro j hj g
    rw [hTr j, ← mul_smul, smul_eq_smul_iff (hr j hj), mul_smul, hγ, hγ]
  let R : Finset κ := J.image r
  -- every representative accounts for `n` elements
  have hRκ : R.card * n ≤ Fintype.card κ := by
    have hinj : Set.InjOn (fun p : κ × Fin n => γ p.2 • p.1)
        ((R ×ˢ Finset.univ : Finset (κ × Fin n)) : Set (κ × Fin n)) := by
      rintro ⟨x, i⟩ hx ⟨x', i'⟩ hx' hxx'
      rw [Finset.mem_coe, Finset.mem_product] at hx hx'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx.1
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hx'.1
      change γ i • r j = γ i' • r j' at hxx'
      have hs := hr j hj
      have hs' := hr j' hj'
      have h1 : r j' = ((γ i')⁻¹ * γ i) • r j := by
        rw [mul_smul, hxx', inv_smul_smul]
      have h2 : stabilizer (alternatingGroup (Fin n)) (r j') =
          stabilizer (alternatingGroup (Fin n)) (((γ i')⁻¹ * γ i) • i₀) := by
        rw [h1]
        exact stabilizer_smul_of_eq hs _
      rw [hs'] at h2
      have h3 : ((γ i')⁻¹ * γ i) • i₀ = i₀ := (point_eq_of_stabilizer_eq (by omega) h2).symm
      have h4 : ((γ i')⁻¹ * γ i) • r j = r j := by
        have h5 : (γ i')⁻¹ * γ i ∈ stabilizer (alternatingGroup (Fin n)) (r j) := by
          rw [hs]
          exact h3
        exact h5
      have h6 : i = i' := by
        rw [mul_smul, inv_smul_eq_iff, hγ, hγ] at h3
        exact h3
      rw [h1, h4, h6]
    have h7 := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset κ)) _
      (fun p _ => Finset.mem_univ _) hinj
    rwa [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h7
  -- every representative serves at most two values of `j`
  have hJR : J.card ≤ R.card * 2 := by
    have hinj : Set.InjOn (fun j : ℕ => (r j, decide ((lab j : ℕ) < j))) (J : Set ℕ) := by
      intro j hj j' hj' hjj'
      rw [Finset.mem_coe] at hj hj'
      simp only [Prod.mk.injEq, decide_eq_decide] at hjj'
      obtain ⟨hrr, hside⟩ := hjj'
      let Zr : Fin n → Prop := fun i => γ i • r j ∈ Z
      have hA : ∀ h ∈ H j, Zr (h • lab j) := fun h hh => by
        change γ (h • lab j) • r j ∈ Z
        rw [← hZ1 j hj h]
        exact hTa j hj h hh
      have hB : ∃ h ∈ H j, ¬ Zr ((ζ j)⁻¹ • h • lab j) := by
        obtain ⟨h, hh, hnot⟩ := hTb j hj
        refine ⟨h, hh, fun hcon => hnot ?_⟩
        change γ ((ζ j)⁻¹ • h • lab j) • r j ∈ Z at hcon
        rwa [← mul_smul, ← hZ1 j hj, mul_smul] at hcon
      have hA' : ∀ h ∈ H j', Zr (h • lab j') := fun h hh => by
        change γ (h • lab j') • r j ∈ Z
        rw [hrr, ← hZ1 j' hj' h]
        exact hTa j' hj' h hh
      have hB' : ∃ h ∈ H j', ¬ Zr ((ζ j')⁻¹ • h • lab j') := by
        obtain ⟨h, hh, hnot⟩ := hTb j' hj'
        refine ⟨h, hh, fun hcon => hnot ?_⟩
        change γ ((ζ j')⁻¹ • h • lab j') • r j ∈ Z at hcon
        rwa [hrr, ← mul_smul, ← hZ1 j' hj', mul_smul] at hcon
      have hp := segment_pattern (hH j hj) (hζ j hj) Zr (lab j) hA hB
      have hp' := segment_pattern (hH j' hj') (hζ j' hj') Zr (lab j') hA' hB'
      by_cases hs : (lab j : ℕ) < j
      · obtain ⟨hall, i, hi, hnot⟩ := hp.1 hs
        obtain ⟨hall', i', hi', hnot'⟩ := hp'.1 (hside.mp hs)
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hnot (hall' i (by omega))
        · exact hnot' (hall i' (by omega))
      · obtain ⟨hall, i, hi, hnot⟩ := hp.2 hs
        obtain ⟨hall', i', hi', hnot'⟩ := hp'.2 (fun hcon => hs (hside.mpr hcon))
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hnot' (hall i' (by omega))
        · exact hnot (hall' i (by omega))
    have h7 := Finset.card_le_card_of_injOn (t := R ×ˢ (Finset.univ : Finset Bool)) _
      (fun j hj => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hj, Finset.mem_univ _⟩)
      hinj
    rwa [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h7
  calc n * J.card ≤ n * (R.card * 2) := Nat.mul_le_mul_left _ hJR
    _ = 2 * (R.card * n) := by ring
    _ ≤ 2 * Fintype.card κ := Nat.mul_le_mul_left _ hRκ

end Lemmata.AlgebraicSymmetricEF.Proof

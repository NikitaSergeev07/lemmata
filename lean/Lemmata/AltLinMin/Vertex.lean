module

public import Lemmata.AltLinMin.ALM

@[expose] public section

/-!
# Polytopes: exact recovery (Observation 4.6 and Remark 4.7)

Disjoint compact sets have positive distance. A polytope has finitely many sets of vertices, so
the minimum of these distances over all disjoint pairs of hulls of vertex sets is a positive
`ε_{PQ}`. With `γ₀ = 1`, the iterates of ALM are convex combinations of the answers of the oracles
from `t = 1` on, so once `‖x_t - y_t‖ < ε_{PQ}` the hulls of the answers intersect.
-/

namespace Lemmata.AltLinMin

open scoped InnerProductSpace

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Disjoint compact sets have positive distance. -/
theorem exists_sep_of_disjoint {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (h : K ∩ L = ∅) : ∃ δ > 0, ∀ p ∈ K, ∀ q ∈ L, δ ≤ ‖p - q‖ := by
  rcases (K ×ˢ L).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun p hp q hq => ?_⟩
    have : (p, q) ∈ K ×ˢ L := ⟨hp, hq⟩
    rw [he] at this
    exact absurd this (Set.notMem_empty _)
  · obtain ⟨⟨p₀, q₀⟩, hm, hmin⟩ := (hK.prod hL).exists_isMinOn hne
      ((continuous_fst.sub continuous_snd).norm.continuousOn)
    have hne' : p₀ ≠ q₀ := by
      intro heq
      have : p₀ ∈ K ∩ L := ⟨hm.1, heq ▸ hm.2⟩
      rw [h] at this
      exact this
    exact ⟨‖p₀ - q₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne'),
      fun p hp q hq => hmin (Set.mk_mem_prod hp hq)⟩

/-- Observation 4.6. -/
theorem vertex_separation_aux (A B : Finset E) : ∃ ε > 0, ∀ U ⊆ A, ∀ V ⊆ B,
    ∀ p ∈ convexHull ℝ (U : Set E), ∀ q ∈ convexHull ℝ (V : Set E), ‖p - q‖ < ε →
      (convexHull ℝ (U : Set E) ∩ convexHull ℝ (V : Set E)).Nonempty := by
  have hδ : ∀ UV : Finset E × Finset E, ∃ δ > 0,
      convexHull ℝ (UV.1 : Set E) ∩ convexHull ℝ (UV.2 : Set E) = ∅ →
        ∀ p ∈ convexHull ℝ (UV.1 : Set E), ∀ q ∈ convexHull ℝ (UV.2 : Set E), δ ≤ ‖p - q‖ := by
    intro UV
    by_cases h : convexHull ℝ (UV.1 : Set E) ∩ convexHull ℝ (UV.2 : Set E) = ∅
    · obtain ⟨δ, hδ, hsep⟩ := exists_sep_of_disjoint
        (UV.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
        (UV.2.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) h
      exact ⟨δ, hδ, fun _ => hsep⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose δ hδpos hδsep using hδ
  set W := A.powerset ×ˢ B.powerset with hW
  have hWne : W.Nonempty := ⟨(∅, ∅), Finset.mem_product.mpr
    ⟨Finset.empty_mem_powerset _, Finset.empty_mem_powerset _⟩⟩
  refine ⟨W.inf' hWne δ, ?_, fun U hU V hV p hp q hq hpq => ?_⟩
  · show 0 < W.inf' hWne δ
    rw [Finset.lt_inf'_iff]
    exact fun UV _ => hδpos UV
  · by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have hmem : (U, V) ∈ W :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hU, Finset.mem_powerset.mpr hV⟩
    have h1 := Finset.inf'_le δ hmem
    have h2 := hδsep (U, V) hc p hp q hq
    linarith

/-- With `γ₀ = 1`, the iterates are convex combinations of the answers of the oracles. -/
theorem alm_hull {P Q : Set E} {x y u v : ℕ → E} (hrun : IsALMRun P Q agnostic x y u v) :
    ∀ t, 1 ≤ t → x t ∈ convexHull ℝ (u '' Set.Iio t) ∧ y t ∈ convexHull ℝ (v '' Set.Iio t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨-, hx, -, hy⟩ := hrun.2.2 0
    rw [hx, hy, agnostic_zero, one_smul, one_smul, add_sub_cancel, add_sub_cancel]
    exact ⟨subset_convexHull ℝ _ ⟨0, by simp, rfl⟩, subset_convexHull ℝ _ ⟨0, by simp, rfl⟩⟩
  | succ t ht ih =>
    obtain ⟨-, hx, -, hy⟩ := hrun.2.2 t
    rw [hx, hy]
    have hsub : ∀ w : ℕ → E,
        convexHull ℝ (w '' Set.Iio t) ⊆ convexHull ℝ (w '' Set.Iio (t + 1)) :=
      fun w => convexHull_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ t)))
    exact ⟨(convex_convexHull ℝ _).add_smul_sub_mem (hsub u ih.1)
        (subset_convexHull ℝ _ ⟨t, by simp, rfl⟩) (agnostic_mem t),
      (convex_convexHull ℝ _).add_smul_sub_mem (hsub v ih.2)
        (subset_convexHull ℝ _ ⟨t, by simp, rfl⟩) (agnostic_mem t)⟩

/-- Remark 4.7. -/
theorem exact_recovery_aux (A B : Finset E) : ∃ ε > 0, ∀ x y u v : ℕ → E,
    IsALMRun (convexHull ℝ (A : Set E)) (convexHull ℝ (B : Set E)) agnostic x y u v →
    (∀ t, u t ∈ A) → (∀ t, v t ∈ B) → ∀ t : ℕ, 1 ≤ t → ‖x t - y t‖ < ε →
      (convexHull ℝ (u '' Set.Iio t) ∩ convexHull ℝ (v '' Set.Iio t)).Nonempty := by
  classical
  obtain ⟨ε, hε, hsep⟩ := vertex_separation_aux A B
  refine ⟨ε, hε, fun x y u v hrun huA hvB t ht hlt => ?_⟩
  obtain ⟨hx, hy⟩ := alm_hull hrun t ht
  have eU : (((Finset.range t).image u : Finset E) : Set E) = u '' Set.Iio t := by
    rw [Finset.coe_image, Finset.coe_range]
  have eV : (((Finset.range t).image v : Finset E) : Set E) = v '' Set.Iio t := by
    rw [Finset.coe_image, Finset.coe_range]
  have hU : (Finset.range t).image u ⊆ A := by
    intro w hw
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
    exact huA s
  have hV : (Finset.range t).image v ⊆ B := by
    intro w hw
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
    exact hvB s
  have := hsep _ hU _ hV (x t) (by rw [eU]; exact hx) (y t) (by rw [eV]; exact hy) hlt
  rwa [eU, eV] at this

namespace Proof

theorem projection_inequality : ProjectionInequality.{u} := by
  intro E _ _ P hP x y p q hp hq
  exact proj_ineq hP hp hq

theorem distance_vector : DistanceVector.{u} := by
  intro E _ _ P Q hP hQ z₁ z₂ hz
  exact ⟨distance_vector_aux hP hQ hz, fun w₁ w₂ hw => min_pair_unique hP hQ hz hw⟩

theorem pocs_rate : POCSRate.{u} := by
  intro E _ _ P Q hP hQ x y hrun z₁ z₂ hz T
  exact pocs_rate_aux hP hQ hrun hz T

theorem pocs_convergence : POCSConvergence.{u} := by
  intro E _ _ P Q hPc hQc hP hQ x y hrun
  exact pocs_convergence_aux hPc hQc hP hQ hrun

theorem pocs_intersect : POCSIntersect.{u} := by
  intro E _ _ P Q hP hQ x y hrun z hz T hT
  exact pocs_intersect_aux hP hQ hrun hz.1 hz.2 T hT

theorem one_round : OneRound.{u} := by
  intro E _ _ P Q hP hQ hPb hQb γ x y u v hrun hγ t p hp q hq
  exact one_round_aux hP hQ hrun hγ hPb hQb t hp hq

theorem alm_rate : ALMRate.{u} := by
  intro E _ _ P Q hP hQ hPb hQb x y u v hrun t ht
  exact ⟨fun p hp q hq => alm_rate_aux hP hQ hrun hPb hQb t ht hp hq,
    alm_midpoint hP hQ hrun t⟩

theorem alm_gap_rate : ALMGapRate.{u} := by
  intro E _ _ P Q hP hQ hPb hQb x y u v hrun T hT
  exact alm_gap hP hQ hrun hPb hQb T hT

theorem certify_disjoint : CertifyDisjoint.{u} := by
  intro E _ _ P Q hP hQ hPb hQb x y u v hrun
  exact certify_disjoint_aux hP hQ hrun hPb hQb

theorem certify_separation : CertifySeparation.{u} := by
  intro E _ _ P Q hP hQ hPb hQb x y u v hrun
  exact certify_separation_aux hP hQ hrun hPb hQb

theorem vertex_separation : VertexSeparation.{u} := by
  intro E _ _ A B
  exact vertex_separation_aux A B

theorem exact_recovery : ExactRecovery.{u} := by
  intro E _ _ A B
  exact exact_recovery_aux A B

end Proof

end Lemmata.AltLinMin

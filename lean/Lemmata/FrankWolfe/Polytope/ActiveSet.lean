module

public import Lemmata.FrankWolfe.Polytope.Faces
public import Lemmata.FrankWolfe.Proof.Run

@[expose] public section

/-!
# Weighted active sets

Frank–Wolfe algorithms over a polytope `conv V` that keep an active set maintain a state
`(x, S, λ)`: the iterate `x` as a convex combination of the vertices of `S ⊆ V` with weights `λ`
(`IsWeightedState`). This file has the facts about such states that the analyses share: the
iterate lies in the hull of its active set, linear functionals at the iterate lie between their
values at a Frank–Wolfe vertex and at an away vertex, and the three updates of the weights (the
Frank–Wolfe step, the away step and the step that moves weight between two active vertices) give a
state again.
-/

namespace Lemmata.FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Basic

variable {V : Finset E} {x : E} {S : Finset E} {lam : E → ℝ}

theorem IsWeightedState.sub (h : IsWeightedState V x S lam) : S ⊆ V := h.1

theorem IsWeightedState.nonneg (h : IsWeightedState V x S lam) (w : E) : 0 ≤ lam w := h.2.1 w

theorem IsWeightedState.supp (h : IsWeightedState V x S lam) (w : E) (hw : w ∉ S) : lam w = 0 :=
  h.2.2.1 w hw

theorem IsWeightedState.sum (h : IsWeightedState V x S lam) : ∑ w ∈ S, lam w = 1 := h.2.2.2.1

theorem IsWeightedState.rep (h : IsWeightedState V x S lam) : x = ∑ w ∈ S, lam w • w :=
  h.2.2.2.2

/-- The iterate lies in the convex hull of its active set. -/
theorem IsWeightedState.mem_convexHull (h : IsWeightedState V x S lam) :
    x ∈ convexHull ℝ (↑S : Set E) := by
  rw [h.rep]
  exact (convex_convexHull ℝ _).sum_mem (fun w _ => h.nonneg w) h.sum
    (fun w hw => subset_convexHull ℝ _ hw)

/-- The iterate lies in `conv V`. -/
theorem IsWeightedState.mem_hull (h : IsWeightedState V x S lam) :
    x ∈ convexHull ℝ (↑V : Set E) :=
  convexHull_mono (by exact_mod_cast h.sub) h.mem_convexHull

/-- The active set is not empty. -/
theorem IsWeightedState.nonempty (h : IsWeightedState V x S lam) : S.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [h.sum]; norm_num)

theorem IsWeightedState.card_pos (h : IsWeightedState V x S lam) : 0 < S.card :=
  Finset.card_pos.mpr h.nonempty

/-- A functional at the iterate is at most its value at an away vertex. -/
theorem IsWeightedState.apply_le (h : IsWeightedState V x S lam) (g : StrongDual ℝ E) {a : E}
    (ha : ∀ w ∈ S, g w ≤ g a) : g x ≤ g a :=
  apply_le_of_mem_convexHull g ha h.mem_convexHull

/-- A functional at the iterate is at least its value at a Frank–Wolfe vertex. -/
theorem IsWeightedState.le_apply (h : IsWeightedState V x S lam) (g : StrongDual ℝ E) {v : E}
    (hv : ∀ w ∈ V, g v ≤ g w) : g v ≤ g x :=
  le_apply_of_mem_convexHull g hv h.mem_hull

/-- Every weight is at most `1`. -/
theorem IsWeightedState.lam_le_one (h : IsWeightedState V x S lam) {a : E} (ha : a ∈ S) :
    lam a ≤ 1 := by
  rw [← h.sum]
  exact Finset.single_le_sum (fun w _ => h.nonneg w) ha

/-- A vertex of weight `1` is the iterate. -/
theorem IsWeightedState.eq_of_lam_eq_one (h : IsWeightedState V x S lam) {a : E} (ha : a ∈ S)
    (h1 : lam a = 1) : x = a := by
  classical
  have hzero : ∀ w ∈ S, w ≠ a → lam w = 0 := by
    intro w hw hwa
    have := Finset.sum_erase_add S lam ha
    rw [h.sum, h1] at this
    have hs : ∑ w ∈ S.erase a, lam w = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => h.nonneg w)).mp hs w
      (Finset.mem_erase.mpr ⟨hwa, hw⟩)
  rw [h.rep, ← Finset.sum_erase_add S _ ha, h1, one_smul]
  rw [Finset.sum_eq_zero (fun w hw => by
    rw [hzero w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw), zero_smul]), zero_add]

/-- The weight of an away vertex is below `1` when the away gap exceeds the Frank–Wolfe gap. -/
theorem IsWeightedState.lam_lt_one (h : IsWeightedState V x S lam) (g : StrongDual ℝ E)
    {v a : E} (hv : ∀ w ∈ V, g v ≤ g w) (ha : a ∈ S) (hnot : ¬ g (a - x) ≤ g (x - v)) :
    lam a < 1 := by
  rcases lt_or_eq_of_le (h.lam_le_one ha) with hlt | heq
  · exact hlt
  · exfalso
    apply hnot
    rw [h.eq_of_lam_eq_one ha heq, sub_self, map_zero, map_sub]
    linarith [hv a (h.sub ha)]

/-- The strong Wolfe gap `g(a - v)` of a Frank–Wolfe vertex `v` and an away vertex `a` is
nonnegative. -/
theorem IsWeightedState.gap_nonneg (h : IsWeightedState V x S lam) {g : StrongDual ℝ E} {v a : E}
    (hv : ∀ w ∈ V, g v ≤ g w) (haS : ∀ w ∈ S, g w ≤ g a) : 0 ≤ g (a - v) := by
  have h1 := h.le_apply g hv
  have h2 := h.apply_le g haS
  rw [map_sub]
  linarith

/-- The strong Wolfe gap bounds the primal gap to every point of `conv V`. -/
theorem IsWeightedState.primal_le_gap (h : IsWeightedState V x S lam) {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f) {v a : E}
    (hv : ∀ w ∈ V, fderiv ℝ f x v ≤ fderiv ℝ f x w)
    (haS : ∀ w ∈ S, fderiv ℝ f x w ≤ fderiv ℝ f x a) {y : E}
    (hy : y ∈ convexHull ℝ (↑V : Set E)) : f x - f y ≤ fderiv ℝ f x (a - v) := by
  have hc := convexOn_add_fderiv_le hconv (Set.mem_univ x) (hdiff x) (Set.mem_univ y)
  have h1 := le_apply_of_mem_convexHull (fderiv ℝ f x) hv hy
  have h2 := h.apply_le (fderiv ℝ f x) haS
  rw [map_sub] at hc ⊢
  linarith

end Basic

/-- The strong Wolfe gap does not depend on the choice of the vertices. -/
theorem strongWolfeGap_eq {g : StrongDual ℝ E} {V S : Finset E} {v v' a a' : E} (hv : v ∈ V)
    (hv' : v' ∈ V) (hvV : ∀ y ∈ V, g v ≤ g y) (hv'V : ∀ y ∈ V, g v' ≤ g y) (ha : a ∈ S)
    (ha' : a' ∈ S) (haS : ∀ y ∈ S, g y ≤ g a) (ha'S : ∀ y ∈ S, g y ≤ g a') :
    g (a - v) = g (a' - v') := by
  have := hvV v' hv'
  have := hv'V v hv
  have := haS a' ha'
  have := ha'S a ha
  rw [map_sub, map_sub]
  linarith

section Steps

variable {V : Finset E} {x : E} {S : Finset E} {lam : E → ℝ}

open Classical in
/-- A vertex with weight `1` is a weighted active set of itself: the initial state. -/
theorem isWeightedState_singleton {V : Finset E} {x : E} (hx : x ∈ V) :
    IsWeightedState V x {x} (fun w => if w = x then 1 else 0) := by
  refine ⟨by simpa using hx, fun w => ?_, fun w hw => ?_, by simp, by simp⟩
  · dsimp only; split_ifs <;> norm_num
  · rw [Finset.mem_singleton] at hw; simp [hw]

open Classical in
/-- **The Frank–Wolfe step.** Moving from `x` toward a vertex `w ∈ V` with step size
`γ ∈ [0, 1]` scales the weights by `1 - γ` and adds `γ` to the weight of `w`. For `γ = 1` the
active set becomes `{w}`. -/
theorem IsWeightedState.fw_step (h : IsWeightedState V x S lam) {w : E} (hw : w ∈ V) {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    IsWeightedState V (x - γ • (x - w)) (if γ = 1 then {w} else insert w S)
      (fun u => (1 - γ) * lam u + (if u = w then γ else 0)) := by
  set lam' : E → ℝ := fun u => (1 - γ) * lam u + (if u = w then γ else 0) with hlam'
  have hnn : ∀ u, 0 ≤ lam' u := fun u => by
    simp only [hlam']
    have := h.nonneg u
    have : 0 ≤ (if u = w then γ else 0) := by split_ifs <;> linarith [hγ.1]
    nlinarith [hγ.2]
  by_cases h1 : γ = 1
  · rw [ite_eq_left h1]
    have hlw : lam' w = 1 := by simp [hlam', h1]
    have hlo : ∀ u, u ≠ w → lam' u = 0 := fun u hu => by simp [hlam', h1, hu]
    refine ⟨Finset.singleton_subset_iff.mpr hw, hnn, fun u hu => hlo u
      (by simpa using hu), by simp [hlw], ?_⟩
    simp [hlw, h1]
  · rw [ite_eq_right h1]
    have hsumI : ∑ u ∈ insert w S, lam u = 1 := by
      rw [← h.sum]; symm
      exact Finset.sum_subset (Finset.subset_insert w S) (fun u _ hu => h.supp u hu)
    have hrepI : ∑ u ∈ insert w S, lam u • u = x := by
      rw [h.rep]; symm
      exact Finset.sum_subset (Finset.subset_insert w S)
        (fun u _ hu => by rw [h.supp u hu, zero_smul])
    have hwI : w ∈ insert w S := Finset.mem_insert_self w S
    refine ⟨Finset.insert_subset hw h.sub, hnn, fun u hu => ?_, ?_, ?_⟩
    · rw [Finset.mem_insert, not_or] at hu
      simp [hlam', hu.1, h.supp u hu.2]
    · simp only [hlam', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', hwI,
        ite_true, hsumI]
      ring
    · simp only [hlam', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
        zero_smul, Finset.sum_ite_eq', hwI, ite_true, hrepI]
      rw [smul_sub, sub_smul, one_smul]
      abel

open Classical in
/-- **The away step.** Moving from `x` away from an active vertex `a` of weight `lam a < 1` with
step size `γ ∈ [0, lam a / (1 - lam a)]` scales the weights by `1 + γ` and removes `γ` from the
weight of `a`. At the maximal step size `a` leaves the active set (a drop step). -/
theorem IsWeightedState.away_step (h : IsWeightedState V x S lam) {a : E} (ha : a ∈ S)
    (hlt : lam a < 1) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) (lam a / (1 - lam a))) :
    IsWeightedState V (x - γ • (a - x)) (if γ = lam a / (1 - lam a) then S.erase a else S)
      (fun u => (1 + γ) * lam u - if u = a then γ else 0) := by
  obtain ⟨hγ0, hγ⟩ := hγ
  set lam' : E → ℝ := fun u => (1 + γ) * lam u - if u = a then γ else 0 with hlam'
  have h1a : 0 < 1 - lam a := by linarith
  have hγa : γ * (1 - lam a) ≤ lam a := by rwa [le_div_iff₀ h1a] at hγ
  have hnn : ∀ u, 0 ≤ lam' u := fun u => by
    simp only [hlam']
    have := h.nonneg u
    split_ifs with hua
    · rw [hua]; nlinarith
    · nlinarith
  have hsupp : ∀ u ∉ S, lam' u = 0 := fun u hu => by
    have hua : u ≠ a := fun e => hu (e ▸ ha)
    simp [hlam', hua, h.supp u hu]
  have hsum : ∑ u ∈ S, lam' u = 1 := by
    simp only [hlam', Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ha, ite_true,
      h.sum]
    ring
  have hrep : ∑ u ∈ S, lam' u • u = x - γ • (a - x) := by
    simp only [hlam', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul,
      zero_smul, Finset.sum_ite_eq', ha, ite_true, ← h.rep]
    module
  by_cases hdrop : γ = lam a / (1 - lam a)
  · rw [ite_eq_left hdrop]
    have hza : lam' a = 0 := by
      simp only [hlam', ite_true]
      rw [hdrop]; field_simp; ring
    refine ⟨(Finset.erase_subset a S).trans h.sub, hnn, fun u hu => ?_, ?_, ?_⟩
    · by_cases hua : u = a
      · rw [hua]; exact hza
      · exact hsupp u (fun huS => hu (Finset.mem_erase.mpr ⟨hua, huS⟩))
    · rw [Finset.sum_erase _ hza]; exact hsum
    · rw [Finset.sum_erase _ (by rw [hza, zero_smul])]; exact hrep.symm
  · rw [ite_eq_right hdrop]
    exact ⟨h.sub, hnn, hsupp, hsum, hrep.symm⟩

open Classical in
/-- **The step between active vertices.** Moving the weight `γ ∈ [0, lam a]` from an active vertex
`a` to an active vertex `s` moves the iterate by `-γ (a - s)`. When the whole weight of `a ≠ s`
moves, `a` leaves the active set (a drop step). -/
theorem IsWeightedState.local_step (h : IsWeightedState V x S lam) {a s : E} (ha : a ∈ S)
    (hs : s ∈ S) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) (lam a)) :
    IsWeightedState V (x - γ • (a - s)) (if γ = lam a ∧ a ≠ s then S.erase a else S)
      (fun u => lam u - (if u = a then γ else 0) + (if u = s then γ else 0)) := by
  set lam' : E → ℝ := fun u => lam u - (if u = a then γ else 0) + (if u = s then γ else 0)
    with hlam'
  have hnn : ∀ u, 0 ≤ lam' u := fun u => by
    simp only [hlam']
    have h1 : 0 ≤ (if u = s then γ else 0) := by split_ifs <;> linarith [hγ.1]
    have h2 : 0 ≤ lam u - (if u = a then γ else 0) := by
      split_ifs with hua
      · rw [hua]; linarith [hγ.2]
      · simpa using h.nonneg u
    linarith
  have hsupp : ∀ u ∉ S, lam' u = 0 := fun u hu => by
    have hua : u ≠ a := fun e => hu (e ▸ ha)
    have hus : u ≠ s := fun e => hu (e ▸ hs)
    simp [hlam', hua, hus, h.supp u hu]
  have hsum : ∑ u ∈ S, lam' u = 1 := by
    simp only [hlam', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', ha, hs,
      ite_true, h.sum]
    ring
  have hrep : ∑ u ∈ S, lam' u • u = x - γ • (a - s) := by
    simp only [hlam', add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_smul, zero_smul, Finset.sum_ite_eq', ha, hs, ite_true, ← h.rep]
    rw [smul_sub]
    abel
  by_cases hdrop : γ = lam a ∧ a ≠ s
  · rw [ite_eq_left hdrop]
    have hza : lam' a = 0 := by simp [hlam', hdrop.2, hdrop.1]
    refine ⟨(Finset.erase_subset a S).trans h.sub, hnn, fun u hu => ?_, ?_, ?_⟩
    · by_cases hua : u = a
      · rw [hua]; exact hza
      · exact hsupp u (fun huS => hu (Finset.mem_erase.mpr ⟨hua, huS⟩))
    · rw [Finset.sum_erase _ hza]; exact hsum
    · rw [Finset.sum_erase _ (by rw [hza, zero_smul])]; exact hrep.symm
  · rw [ite_eq_right hdrop]
    exact ⟨h.sub, hnn, hsupp, hsum, hrep.symm⟩

open Classical in
/-- Enlarging the active set by a vertex of `V`, which then has weight zero. -/
theorem IsWeightedState.insert (h : IsWeightedState V x S lam) {w : E} (hw : w ∈ V) :
    IsWeightedState V x (insert w S) lam := by
  refine ⟨Finset.insert_subset hw h.sub, h.nonneg, fun u hu => ?_, ?_, ?_⟩
  · rw [Finset.mem_insert, not_or] at hu; exact h.supp u hu.2
  · rw [← h.sum]; symm
    exact Finset.sum_subset (Finset.subset_insert w S) (fun u _ hu => h.supp u hu)
  · rw [h.rep]
    exact Finset.sum_subset (Finset.subset_insert w S)
      (fun u _ hu => by rw [h.supp u hu, zero_smul])

open Classical in
/-- Removing a vertex of weight zero from the active set. -/
theorem IsWeightedState.erase (h : IsWeightedState V x S lam) {a : E} (ha : lam a = 0) :
    IsWeightedState V x (S.erase a) lam := by
  refine ⟨(Finset.erase_subset a S).trans h.sub, h.nonneg, fun u hu => ?_, ?_, ?_⟩
  · by_cases hua : u = a
    · rw [hua]; exact ha
    · exact h.supp u (fun huS => hu (Finset.mem_erase.mpr ⟨hua, huS⟩))
  · rw [Finset.sum_erase _ ha]; exact h.sum
  · rw [Finset.sum_erase _ (by rw [ha, zero_smul])]; exact h.rep

end Steps

end Lemmata.FrankWolfe

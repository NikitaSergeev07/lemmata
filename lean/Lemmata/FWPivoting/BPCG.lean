module

public import Lemmata.FWPivoting.Identification
public import Lemmata.BPCG.Proof
public import Lemmata.FrankWolfe.Proof.Run

@[expose] public section

/-!
# Blended pairwise conditional gradients over the simplex

Over the probability simplex with the unit vectors as vertices, a weighted active set with positive
weights is the support of the iterate, with the coordinates as weights. A step of BPCG then selects
its vertices and its branch exactly as the blended pairwise step of Appendix C, and exact line
search satisfies Assumption 1: if the line-search step `γ` stays below the weight of the away
vertex, the derivative along the segment is nonnegative at the new point, while the `ℓ¹` Lipschitz
condition moves it by at most `2Lγ` from its value `g_s - g_a` at `x`. Along a run of BPCG the
weights stay positive, since a Frank–Wolfe step has positive gap and hence positive step size, so
Theorem 9.3 applies to every iterate.
-/

namespace Lemmata.FWPivoting

open Lemmata.FrankWolfe

variable {n : ℕ}

theorem mem_simplexVertices {u : Fin n → ℝ} :
    u ∈ simplexVertices n ↔ ∃ i, Pi.single i (1 : ℝ) = u := by
  classical
  simp [simplexVertices]

theorem single_mem_simplexVertices (i : Fin n) : Pi.single i (1 : ℝ) ∈ simplexVertices n :=
  mem_simplexVertices.2 ⟨i, rfl⟩

/-- The derivative in direction `y` is the gradient vector paired with `y`. -/
theorem fderiv_apply_eq_sum (f : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    fderiv ℝ f x y = ∑ i, gradVec f x i * y i := by
  classical
  have hy : y = ∑ i, y i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Over the simplex vertices, the weight of `e_i` is the `i`-th coordinate. -/
theorem weighted_coord {x : Fin n → ℝ} {S : Finset (Fin n → ℝ)} {lam : (Fin n → ℝ) → ℝ}
    (h : IsWeightedState (simplexVertices n) x S lam) (i : Fin n) :
    x i = lam (Pi.single i 1) := by
  classical
  rw [h.rep, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hi : Pi.single i (1 : ℝ) ∈ S
  · rw [Finset.sum_eq_single_of_mem _ hi]
    · simp
    · intro u hu hne
      obtain ⟨j, rfl⟩ := mem_simplexVertices.1 (h.sub hu)
      have hji : j ≠ i := fun e => hne (by rw [e])
      simp [hji.symm]
  · rw [h.supp _ hi]
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨j, rfl⟩ := mem_simplexVertices.1 (h.sub hu)
    have hji : j ≠ i := fun e => hi (by rw [← e]; exact hu)
    simp [hji.symm]

/-- A weighted active set over the simplex vertices is a point of the simplex. -/
theorem weighted_simplexPt {x : Fin n → ℝ} {S : Finset (Fin n → ℝ)} {lam : (Fin n → ℝ) → ℝ}
    (h : IsWeightedState (simplexVertices n) x S lam) : IsSimplexPt x := by
  classical
  refine ⟨fun i => by rw [weighted_coord h i]; exact h.nonneg _, ?_⟩
  have hu : ∀ u ∈ S, ∑ i, u i = 1 := fun u hu => by
    obtain ⟨j, rfl⟩ := mem_simplexVertices.1 (h.sub hu)
    simp [Pi.single_apply]
  rw [h.rep]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [← h.sum]
  exact Finset.sum_congr rfl fun u huS => by rw [hu u huS, mul_one]

/-- With positive weights, the active set is the support. -/
theorem weighted_mem_iff {x : Fin n → ℝ} {S : Finset (Fin n → ℝ)} {lam : (Fin n → ℝ) → ℝ}
    (h : IsWeightedState (simplexVertices n) x S lam) (hpos : ∀ u ∈ S, 0 < lam u) (i : Fin n) :
    Pi.single i 1 ∈ S ↔ 0 < x i := by
  rw [weighted_coord h i]
  refine ⟨hpos _, fun hp => ?_⟩
  by_contra hn
  rw [h.supp _ hn] at hp
  exact lt_irrefl 0 hp

/-- At a minimum of `f` along a segment from `y` in direction `D`, the derivative in direction `D`
is nonnegative. -/
theorem fderiv_nonneg_of_le {f : (Fin n → ℝ) → ℝ} {y D : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f y) (h : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, f y ≤ f (y + τ • D)) :
    0 ≤ fderiv ℝ f y D := by
  have hs := fderiv_le_of_slope_le (f := fun z => -f z) (x := y) (d := D) hf.neg (A := 0) (B := 0)
    fun τ hτ => by
      have h1 := h τ hτ
      have h2 : (-f (y + τ • D) - -f y) / τ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1.le
      simpa using h2
  rw [fderiv_fun_neg] at hs
  simp only [neg_apply, sub_self] at hs
  linarith

/-- The segment `x - σ (e_i - e_j)`, `σ ∈ [0, x_i]`, stays in the simplex. -/
theorem segment_simplexPt {x : Fin n → ℝ} (hx : IsSimplexPt x) (i j : Fin n) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (x i)) : IsSimplexPt (x - σ • (Pi.single i 1 - Pi.single j 1)) := by
  classical
  refine ⟨fun k => ?_, ?_⟩
  · have hk := hx.1 k
    have hσ1 := hσ.1
    have hσ2 := hσ.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h1 h2 h2
    · linarith
    · rw [h1] at hk ⊢; linarith
    · linarith
    · linarith
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hx.2]
    simp

/-- **Exact line search satisfies Assumption 1.** If `γ ∈ [0, x_i]` minimizes `f` along the
segment `x - σ (e_i - e_j)`, `σ ∈ [0, x_i]`, then `γ ≥ min(x_i, (g_i - g_j)/(2L))`. -/
theorem line_search_lower_bound {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hdiff : ∀ y, IsSimplexPt y → DifferentiableAt ℝ f y) (hlip : IsL1Lipschitz f L)
    {x : Fin n → ℝ} (hx : IsSimplexPt x) {i j : Fin n} {γ : ℝ} (hγ : γ ∈ Set.Icc 0 (x i))
    (hmin : ∀ σ ∈ Set.Icc 0 (x i), f (x - γ • (Pi.single i 1 - Pi.single j 1)) ≤
      f (x - σ • (Pi.single i 1 - Pi.single j 1))) :
    min (x i) ((gradVec f x i - gradVec f x j) / (2 * L)) ≤ γ := by
  classical
  rcases eq_or_lt_of_le hγ.2 with hγe | hγlt
  · rw [hγe]; exact min_le_left _ _
  by_cases hij : i = j
  · subst hij
    rw [sub_self, zero_div]
    exact (min_le_right _ _).trans hγ.1
  refine (min_le_right _ _).trans ?_
  set d : Fin n → ℝ := Pi.single i 1 - Pi.single j 1 with hd
  set y := x - γ • d with hy
  have hyS : IsSimplexPt y := segment_simplexPt hx i j hγ
  -- the derivative of `f` at `y` towards `-d` is nonnegative
  have hder : 0 ≤ fderiv ℝ f y ((x i - γ) • -d) := by
    refine fderiv_nonneg_of_le (hdiff y hyS) fun τ hτ => ?_
    have hmem : γ + τ * (x i - γ) ∈ Set.Icc 0 (x i) := by
      constructor <;> nlinarith [hτ.1, hτ.2, hγ.1]
    have := hmin _ hmem
    convert this using 2
    rw [hy]
    module
  rw [map_smul, smul_eq_mul] at hder
  have hdy : 0 ≤ fderiv ℝ f y (-d) := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg (sub_pos.2 hγlt) hneg
    linarith
  -- in coordinates
  have hyg : fderiv ℝ f y (-d) = gradVec f y j - gradVec f y i := by
    rw [hd, neg_sub, map_sub]
    rfl
  rw [hyg] at hdy
  have hxy : ∑ k, |y k - x k| = 2 * γ := by
    have hk : ∀ k, |y k - x k| =
        γ * ((if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
      intro k
      rw [hy, hd]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hki : k = i
      · simp [hki, hij, abs_of_nonneg hγ.1]
      · by_cases hkj : k = j
        · simp [hkj, Ne.symm hij, abs_of_nonneg hγ.1]
        · simp [hki, hkj]
    simp only [hk, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hlip' := hlip y x hyS hx
  rw [hxy] at hlip'
  have hpair : |gradVec f y i - gradVec f x i| + |gradVec f y j - gradVec f x j| ≤
      ∑ k, |gradVec f y k - gradVec f x k| := by
    rw [← Finset.sum_pair (f := fun k => |gradVec f y k - gradVec f x k|) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => abs_nonneg _
  have h1 := le_abs_self (gradVec f y j - gradVec f x j)
  have h2 := neg_abs_le (gradVec f y i - gradVec f x i)
  rw [div_le_iff₀ (by positivity)]
  linarith

namespace Proof

theorem bpcg_step_is_bpfw_step : BPCGStepIsBPFWStep := by
  classical
  intro n f L x S lam a s w x' S' lam' hL hdiff hlip hst hpos ha haS hs hsS hw hwV hstep
  have hx : IsSimplexPt x := weighted_simplexPt hst
  obtain ⟨ia, rfl⟩ := mem_simplexVertices.1 (hst.sub ha)
  obtain ⟨is, rfl⟩ := mem_simplexVertices.1 (hst.sub hs)
  obtain ⟨iw, rfl⟩ := mem_simplexVertices.1 hw
  have hsupp := weighted_mem_iff hst hpos
  have hgi : ∀ i, fderiv ℝ f x (Pi.single i 1) = gradVec f x i := fun i => rfl
  have hxx : fderiv ℝ f x x = ∑ j, gradVec f x j * x j := fderiv_apply_eq_sum f x x
  have hlamA : lam (Pi.single ia 1) = x ia := (weighted_coord hst ia).symm
  refine ⟨ia, is, iw, (hsupp ia).1 ha, (hsupp is).1 hs, fun i hi => ?_, fun i hi => ?_,
    fun i => ?_, ?_⟩
  · simpa only [hgi] using haS _ ((hsupp i).2 hi)
  · simpa only [hgi] using hsS _ ((hsupp i).2 hi)
  · simpa only [hgi] using hwV _ (single_mem_simplexVertices i)
  unfold BPCG.IsBPCGStep at hstep
  split_ifs at hstep with hsel
  · obtain ⟨γ, hγ, hls, rfl, -, -⟩ := hstep
    rw [hlamA] at hγ hls
    rw [map_sub, map_sub, hxx, hgi, hgi, hgi] at hsel
    left
    refine ⟨by linarith, γ, hγ.1, hγ.2, line_search_lower_bound hL hdiff hlip hx hγ hls, ?_⟩
    module
  · obtain ⟨γ, hγ, -, rfl, -, -⟩ := hstep
    rw [map_sub, map_sub, hxx, hgi, hgi, hgi] at hsel
    right
    refine ⟨by linarith, γ, hγ.1, hγ.2, ?_⟩
    module

/-- Along a run of BPCG over the simplex, the weights are positive on the active set. -/
theorem bpcg_run_pos {f : (Fin n → ℝ) → ℝ} (hdiff : ∀ y, IsSimplexPt y → DifferentiableAt ℝ f y)
    {x : ℕ → Fin n → ℝ} {S : ℕ → Finset (Fin n → ℝ)} {lam : ℕ → (Fin n → ℝ) → ℝ}
    (hrun : BPCG.IsBPCGRun (simplexVertices n) f x S lam) : ∀ t, ∀ u ∈ S t, 0 < lam t u := by
  -- the instance of the statements of the BPCG entry (`open Classical`)
  let _ : DecidableEq (Fin n → ℝ) := fun a b => Classical.propDecidable (a = b)
  have hinv := BPCG.Proof.bpcg_run_inv hrun
  obtain ⟨-, hS0, hlam0, hsteps⟩ := hrun
  intro t
  induction t with
  | zero =>
    intro u hu
    rw [hS0, Finset.mem_singleton] at hu
    rw [hlam0, hu]
    simp
  | succ t ih =>
    obtain ⟨a, ha, haS, s, hs, hsS, w, hw, hwV, hstep⟩ := hsteps t
    unfold BPCG.IsBPCGStep at hstep
    split_ifs at hstep with hsel
    · obtain ⟨γ, hγ, -, -, hlam', hS'⟩ := hstep
      intro u hu
      simp only [hlam']
      rw [hS'] at hu
      split_ifs at hu with hdrop
      · rw [Finset.mem_erase] at hu
        have h1 := ih u hu.2
        have hγ0 := hγ.1
        split_ifs with h2 h3
        · exact absurd h2 hu.1
        · exact absurd h2 hu.1
        · linarith
        · linarith
      · have h1 := ih u hu
        have hγ0 := hγ.1
        split_ifs with h2 h3
        · linarith
        · have hlt : γ < lam t u := by
            rw [h2]
            exact lt_of_le_of_ne hγ.2 fun e => hdrop ⟨e, fun e' => h3 (h2.trans e')⟩
          linarith
        · linarith
        · linarith
    · obtain ⟨γ, hγ, hls, hx', hlam', hS'⟩ := hstep
      have hxS : IsSimplexPt (x t) := weighted_simplexPt (hinv t)
      -- a Frank–Wolfe step has a positive step size
      have hγpos : 0 < γ := by
        rcases eq_or_lt_of_le hγ.1 with h0 | h0
        · exfalso
          have hder : 0 ≤ fderiv ℝ f (x t) (w - x t) := by
            refine fderiv_nonneg_of_le (hdiff _ hxS) fun τ hτ => ?_
            have := hls τ ⟨hτ.1.le, hτ.2.le⟩
            rw [← h0, zero_smul, sub_zero] at this
            convert this using 2
            module
          have has := haS s hs
          simp only [map_sub] at hsel hder
          linarith
        · exact h0
      intro u hu
      simp only [hlam']
      rw [hS'] at hu
      split_ifs at hu with h1
      · rw [Finset.mem_singleton] at hu
        subst hu
        simp [h1]
      · rw [Finset.mem_insert] at hu
        have hγ1 : γ < 1 := lt_of_le_of_ne hγ.2 h1
        have hnn := (hinv t).nonneg u
        split_ifs with h2
        · nlinarith
        · rcases hu with hu | hu
          · exact absurd hu h2
          · have := ih u hu
            nlinarith

theorem bpcg_identification : BPCGIdentification := by
  classical
  intro n f L δ dmin x S lam xs hL hd hdiff hlip hrun hxs hstat hdmin t hδ hclose
  have hinv := BPCG.Proof.bpcg_run_inv hrun
  have hpos := bpcg_run_pos hdiff hrun
  obtain ⟨-, -, -, hsteps⟩ := hrun
  obtain ⟨a, ha, haS, s, hs, hsS, w, hw, hwV, hstep⟩ := hsteps t
  have hxt : IsSimplexPt (x t) := weighted_simplexPt (hinv t)
  have hbp := bpcg_step_is_bpfw_step n f L (x t) (S t) (lam t) a s w (x (t + 1)) (S (t + 1))
    (lam (t + 1)) hL hdiff hlip (hinv t) (hpos t) ha haS hs hsS hw hwV hstep
  exact bpfw_identification n L δ dmin (gradVec f) (x t) (x (t + 1)) xs hL hd hxt hxs hstat
    (hlip _ _ hxt hxs) hdmin hδ hclose hbp

end Proof

end Lemmata.FWPivoting

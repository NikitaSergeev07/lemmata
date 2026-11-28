module

public import Lemmata.BlockFW.Examples

@[expose] public section

/-!
# One step of short-step BCFW (Lemma 1.4 (i))

For an active block with gap `G = ⟪g_t^i, x_t^i - v_t^i⟫` and `b = M‖x_t^i - v_t^i‖²`, the short
step gains exactly `⟪g_t^i, x_t^i - x_{t+1}^i⟫ - M‖x_t^i - x_{t+1}^i‖²/2 = ρ(G, b)`. The quantity
`P_t = ⟪g_t, x_t - x_{t+1}⟫ - M‖x_t - x_{t+1}‖²/2 + ‖(g_t - g_{t+1})^{I \ I_t}‖²/(2M)` adds the
change of the gradient on the inactive blocks; by Cauchy–Schwarz it pays for the error
`⟪(g_t - g_{t+1})^J, x_t^J - w^J⟫` on any set `J` of inactive blocks, and subadditivity collects
everything into one Huber term.
-/

namespace Lemmata.BlockFW

open scoped InnerProductSpace

section HuberMore

theorem huber_zero (x : ℝ) : huber x 0 = |x| := by
  simp [huber_def]

theorem huber_le_abs {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : huber x b ≤ |x| := by
  rcases hb.lt_or_eq with hb | hb
  · rw [huber_def]
    split_ifs with h
    · linarith
    · push Not at h
      rw [div_le_iff₀ (by positivity), ← sq_abs]
      nlinarith [abs_nonneg x]
  · rw [← hb, huber_zero]

theorem huber_nonneg' {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : 0 ≤ huber x b := by
  rcases hb.lt_or_eq with hb | hb
  · exact huber_nonneg hb x
  · rw [← hb, huber_zero]; exact abs_nonneg x

theorem huber_mono' {b : ℝ} (hb : 0 ≤ b) {x y : ℝ} (hxy : |x| ≤ |y|) : huber x b ≤ huber y b := by
  rcases hb.lt_or_eq with hb | hb
  · exact huber_mono hb hxy
  · rw [← hb, huber_zero, huber_zero]; exact hxy

theorem huber_anti' {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (x : ℝ) : huber x b' ≤ huber x b := by
  rcases hb.lt_or_eq with hb | hb
  · exact huber_anti hb x hbb
  · rw [← hb, huber_zero]; exact huber_le_abs (hb.le.trans hbb) x

/-- `ρ(·, b)` is `1`-Lipschitz. -/
theorem huber_add_le {b : ℝ} (hb : 0 ≤ b) (x y : ℝ) : huber (x + y) b ≤ huber x b + |y| := by
  rcases hb.lt_or_eq with hb | hb
  · have h1 : huber (x + y) b ≤ huber (|x| + |y|) b := by
      apply huber_mono hb
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| + |y|)]
      exact abs_add_le x y
    have h2 := max_quad_aux (x := |x| + |y|) (c := max (|x| - b) 0 + |y|) (b := b)
      (by positivity) (by positivity) hb
    have h3 := huber_eq_quad (abs_nonneg x) hb
    rw [huber_abs] at h3
    have e : |x| + |y| - (max (|x| - b) 0 + |y|) = |x| - max (|x| - b) 0 := by ring
    rw [e] at h2
    linarith
  · rw [← hb, huber_zero, huber_zero]
    exact abs_add_le x y

/-- Fact 1.2: subadditivity, allowing `b_i = 0`. -/
theorem huber_subadd0 {α : Type*} (s : Finset α) (x b : α → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) :
    huber (∑ i ∈ s, x i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, huber (x i) (b i) := by
  classical
  set sp := s.filter (fun i => 0 < b i) with hsp
  set sz := s.filter (fun i => ¬ 0 < b i) with hsz
  have hbz : ∀ i ∈ sz, b i = 0 := by
    intro i hi
    rw [hsz, Finset.mem_filter] at hi
    exact le_antisymm (not_lt.mp hi.2) (hb i hi.1)
  have hsx : ∑ i ∈ s, x i = ∑ i ∈ sp, x i + ∑ i ∈ sz, x i :=
    (Finset.sum_filter_add_sum_filter_not s _ x).symm
  have hsb : ∑ i ∈ s, b i = ∑ i ∈ sp, b i := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < b i) b]
    rw [Finset.sum_eq_zero hbz, add_zero]
  have hsh : ∑ i ∈ s, huber (x i) (b i) = ∑ i ∈ sp, huber (x i) (b i) + ∑ i ∈ sz, |x i| := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 < b i)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hbz i hi, huber_zero]
  rw [hsx, hsb, hsh]
  have hB : 0 ≤ ∑ i ∈ sp, b i := Finset.sum_nonneg fun i hi => (hb i (Finset.mem_filter.mp hi).1)
  calc huber (∑ i ∈ sp, x i + ∑ i ∈ sz, x i) (∑ i ∈ sp, b i)
      ≤ huber (∑ i ∈ sp, x i) (∑ i ∈ sp, b i) + |∑ i ∈ sz, x i| := huber_add_le hB _ _
    _ ≤ ∑ i ∈ sp, huber (x i) (b i) + ∑ i ∈ sz, |x i| := by
        apply add_le_add
        · exact huber_subadd sp x b fun i hi => (Finset.mem_filter.mp hi).2
        · exact Finset.abs_sum_le_sum_abs _ _

theorem huber_add2 {x y b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    huber (x + y) (b + c) ≤ huber x b + huber y c := by
  have := huber_subadd0 (Finset.univ : Finset (Fin 2)) ![x, y] ![b, c]
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

end HuberMore

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]

omit [Fintype ι] [DecidableEq ι] in
/-- The block gap is attained at a linear minimizer. -/
theorem blockGap_eq {C : ∀ i, Set (E i)} {i : ι} (hC : Bornology.IsBounded (C i))
    (g x : PiLp 2 E) {v : E i} (hv : v ∈ C i) (hmin : ∀ w ∈ C i, ⟪g i, v⟫_ℝ ≤ ⟪g i, w⟫_ℝ) :
    blockGap C g x i = ⟪g i, x i - v⟫_ℝ := by
  apply le_antisymm
  · have : Nonempty (C i) := ⟨⟨v, hv⟩⟩
    apply ciSup_le
    rintro ⟨w, hw⟩
    rw [inner_sub_right, inner_sub_right]
    linarith [hmin w hw]
  · exact le_blockGap hC g x hv

omit [Fintype ι] [DecidableEq ι] in
theorem exists_lmo {C : ∀ i, Set (E i)} {i : ι} (hc : IsCompact (C i)) (hne : (C i).Nonempty)
    (a : E i) : ∃ v ∈ C i, ∀ w ∈ C i, ⟪a, v⟫_ℝ ≤ ⟪a, w⟫_ℝ := by
  have hcont : Continuous fun w : E i => ⟪a, w⟫_ℝ :=
    (continuous_const (y := a)).inner (𝕜 := ℝ) continuous_id
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  exact ⟨v, hv, fun w hw => hmin hw⟩

omit [Fintype ι] [DecidableEq ι] in
theorem run_mem {C : ∀ i, Set (E i)} (hC : ∀ i, Convex ℝ (C i)) {grad : PiLp 2 E → PiLp 2 E}
    {I : ℕ → Finset ι} {x v : ℕ → PiLp 2 E} {γ : ℕ → ι → ℝ} (hrun : IsBCFWRun C grad I x v γ) :
    ∀ t, x t ∈ prodSet C := by
  intro t
  induction t with
  | zero => exact hrun.1
  | succ t ih =>
    intro i
    by_cases hi : i ∈ I t
    · obtain ⟨hv, -, hγ, hx⟩ := (hrun.2 t i).1 hi
      rw [hx]
      exact (hC i).add_smul_sub_mem (ih i) hv hγ
    · rw [(hrun.2 t i).2 hi]
      exact ih i

omit [DecidableEq ι] [∀ i, InnerProductSpace ℝ (E i)] in
/-- The squared norm in the Hilbert sum is the sum over the blocks. -/
theorem norm_sq_sum (y : PiLp 2 E) : ‖y‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 E y

omit [Fintype ι] [DecidableEq ι] in
/-- The per-block identity (22): the short step on block `i` gains exactly `ρ(G_i, b_i)`. -/
theorem block_gain {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {M : ℕ → ℝ} {x v : ℕ → PiLp 2 E} (hrun : IsShortRun C grad I M x v) (hM : 0 < M (t + 1))
    (hx : x t ∈ prodSet C) {i : ι} (hi : i ∈ I t) :
    0 ≤ ⟪grad (x t) i, x t i - v t i⟫_ℝ ∧
    ⟪grad (x t) i, x t i - x (t + 1) i⟫_ℝ - M (t + 1) / 2 * ‖x t i - x (t + 1) i‖ ^ 2 =
      huber ⟪grad (x t) i, x t i - v t i⟫_ℝ (M (t + 1) * ‖x t i - v t i‖ ^ 2) := by
  obtain ⟨hv, hmin, -, hx1⟩ := (hrun.2 t i).1 hi
  set g := grad (x t) i
  set d := x t i - v t i with hd
  set G := ⟪g, d⟫_ℝ with hG
  set m := M (t + 1)
  have hG0 : 0 ≤ G := by
    have := hmin (x t i) (hx i)
    rw [hG, hd, inner_sub_right]; linarith
  refine ⟨hG0, ?_⟩
  set γ := min 1 (G / (m * ‖d‖ ^ 2)) with hγ
  have hstep : x t i - x (t + 1) i = γ • d := by
    rw [hx1, hd]
    simp only [hγ, hG, hd]
    module
  rw [hstep, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rcases (norm_nonneg d).lt_or_eq with hd0 | hd0
  · have hb : 0 < m * ‖d‖ ^ 2 := by positivity
    rw [huber_def, abs_of_nonneg hG0]
    split_ifs with h
    · have : γ = 1 := min_eq_left (by rw [le_div_iff₀ hb]; linarith)
      rw [this]; ring
    · push Not at h
      have : γ = G / (m * ‖d‖ ^ 2) := min_eq_right (by rw [div_le_one hb]; exact h.le)
      rw [this]
      field_simp
      ring
  · have hd' : d = 0 := norm_eq_zero.mp hd0.symm
    rw [← hd0]
    have : G = 0 := by rw [hG, hd', inner_zero_right]
    rw [this, huber_def]
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      abs_zero, le_refl, ite_true, zero_div, sub_self]
    simp [hd']

/-- The progress term `P_t` of Lemma 1.4. -/
noncomputable def progress (grad : PiLp 2 E → PiLp 2 E) (I : ℕ → Finset ι) (M : ℕ → ℝ)
    (x : ℕ → PiLp 2 E) (t : ℕ) : ℝ :=
  ⟪grad (x t), x t - x (t + 1)⟫_ℝ - M (t + 1) / 2 * ‖x t - x (t + 1)‖ ^ 2 +
    (∑ i ∈ (I t)ᶜ, ‖grad (x t) i - grad (x (t + 1)) i‖ ^ 2) / (2 * M (t + 1))

omit [DecidableEq ι] in
/-- The first two terms of `P_t` split over the active blocks. -/
theorem progress_split {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {M : ℕ → ℝ} {x v : ℕ → PiLp 2 E} (hrun : IsShortRun C grad I M x v) (t : ℕ) :
    ⟪grad (x t), x t - x (t + 1)⟫_ℝ - M (t + 1) / 2 * ‖x t - x (t + 1)‖ ^ 2 =
      ∑ i ∈ I t, (⟪grad (x t) i, x t i - x (t + 1) i⟫_ℝ -
        M (t + 1) / 2 * ‖x t i - x (t + 1) i‖ ^ 2) := by
  rw [PiLp.inner_apply, norm_sq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have := (hrun.2 t i).2 hi
  simp only [this, sub_self, inner_zero_right, norm_zero]
  ring

/-- Lemma 1.4 (i), in the form used for the window: for a set `J` of inactive blocks with linear
minimizers `w`,
`P_t ≥ ρ(|G_{I_t}(x_t) + ∑_{i ∈ J} ⟪g_t^i - g_{t+1}^i, x_t^i - w^i⟫|, M_{t+1} D²)`. -/
theorem step_bound {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {M : ℕ → ℝ} {x v : ℕ → PiLp 2 E} {D : ℝ} (hrun : IsShortRun C grad I M x v)
    (hCb : ∀ i, Bornology.IsBounded (C i)) (hD : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D)
    (hM : 0 < M (t + 1)) (hx : x t ∈ prodSet C) (J : Finset ι) (hJ : Disjoint J (I t))
    (w : ∀ i, E i) (hw : ∀ i ∈ J, w i ∈ C i) :
    huber |partialGap C (grad (x t)) (x t) (I t) +
        ∑ i ∈ J, ⟪grad (x t) i - grad (x (t + 1)) i, x t i - w i⟫_ℝ| (M (t + 1) * D ^ 2) ≤
      progress grad I M x t := by
  set m := M (t + 1) with hm
  set g := grad (x t)
  set g' := grad (x (t + 1))
  -- the active blocks
  have hact : ∑ i ∈ I t, (⟪g i, x t i - x (t + 1) i⟫_ℝ - m / 2 * ‖x t i - x (t + 1) i‖ ^ 2) =
      ∑ i ∈ I t, huber (⟪g i, x t i - v t i⟫_ℝ) (m * ‖x t i - v t i‖ ^ 2) :=
    Finset.sum_congr rfl fun i hi => (block_gain hrun hM hx hi).2
  have hGI : partialGap C g (x t) (I t) = ∑ i ∈ I t, ⟪g i, x t i - v t i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hv, hmin, -, -⟩ := (hrun.2 t i).1 hi
    exact blockGap_eq (hCb i) g (x t) hv hmin
  -- the inactive blocks in `J`
  set S := ∑ i ∈ J, ⟪g i - g' i, x t i - w i⟫_ℝ with hS
  set bJ := m * ∑ i ∈ J, ‖x t i - w i‖ ^ 2 with hbJ
  have hbJ0 : 0 ≤ bJ := mul_nonneg hM.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hJsub : J ⊆ (I t)ᶜ := fun i hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp hJ hi)
  have hinact : huber |S| bJ ≤ (∑ i ∈ (I t)ᶜ, ‖g i - g' i‖ ^ 2) / (2 * m) := by
    have hsub : ∑ i ∈ J, ‖g i - g' i‖ ^ 2 ≤ ∑ i ∈ (I t)ᶜ, ‖g i - g' i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hJsub fun i _ _ => sq_nonneg _
    -- Cauchy–Schwarz
    have hCS : S ^ 2 ≤ (∑ i ∈ J, ‖g i - g' i‖ ^ 2) * ∑ i ∈ J, ‖x t i - w i‖ ^ 2 := by
      have h1 : |S| ≤ ∑ i ∈ J, ‖g i - g' i‖ * ‖x t i - w i‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
      have h3 : (∑ i ∈ J, ‖g i - g' i‖ * ‖x t i - w i‖) ^ 2 ≤
          (∑ i ∈ J, ‖g i - g' i‖ ^ 2) * ∑ i ∈ J, ‖x t i - w i‖ ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq J (fun i => ‖g i - g' i‖)
          (fun i => ‖x t i - w i‖)
        simpa using this
      calc S ^ 2 = |S| ^ 2 := (sq_abs S).symm
        _ ≤ (∑ i ∈ J, ‖g i - g' i‖ * ‖x t i - w i‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ _ := h3
    rcases hbJ0.lt_or_eq with hb | hb
    · have hq := max_quad_aux (x := |S|) (c := 0) (b := bJ) (abs_nonneg _) le_rfl hb
      rw [sub_zero, add_zero, sq_abs] at hq
      refine hq.trans ?_
      rw [div_le_div_iff₀ (mul_pos two_pos hb) (mul_pos two_pos hM), hbJ]
      calc S ^ 2 * (2 * m) ≤ (∑ i ∈ J, ‖g i - g' i‖ ^ 2) * (∑ i ∈ J, ‖x t i - w i‖ ^ 2) *
            (2 * m) := mul_le_mul_of_nonneg_right hCS (by positivity)
        _ ≤ (∑ i ∈ (I t)ᶜ, ‖g i - g' i‖ ^ 2) * (∑ i ∈ J, ‖x t i - w i‖ ^ 2) * (2 * m) := by
            gcongr
        _ = (∑ i ∈ (I t)ᶜ, ‖g i - g' i‖ ^ 2) * (2 * (m * ∑ i ∈ J, ‖x t i - w i‖ ^ 2)) := by
            ring
    · -- `bJ = 0`: all `x_t^i = w^i` on `J`, so `S = 0`
      have hdz : ∀ i ∈ J, x t i - w i = 0 := by
        intro i hi
        have hsum : ∑ i ∈ J, ‖x t i - w i‖ ^ 2 = 0 := by
          rw [hbJ] at hb
          rcases mul_eq_zero.mp hb.symm with h | h
          · linarith
          · exact h
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖x t i - w i‖)).mp hsum i hi
        exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
      have hS0 : S = 0 := Finset.sum_eq_zero fun i hi => by rw [hdz i hi, inner_zero_right]
      rw [hS0, abs_zero, ← hb, huber_zero, abs_zero]
      positivity
  -- collect
  have hP : progress grad I M x t = ∑ i ∈ I t, huber (⟪g i, x t i - v t i⟫_ℝ)
      (m * ‖x t i - v t i‖ ^ 2) + (∑ i ∈ (I t)ᶜ, ‖g i - g' i‖ ^ 2) / (2 * m) := by
    unfold progress
    rw [progress_split hrun t, hact]
  have hsub1 := huber_subadd0 (I t) (fun i => ⟪g i, x t i - v t i⟫_ℝ)
    (fun i => m * ‖x t i - v t i‖ ^ 2) (fun i _ => by positivity)
  have hb1 : 0 ≤ ∑ i ∈ I t, m * ‖x t i - v t i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have h2 := huber_add2 (x := ∑ i ∈ I t, ⟪g i, x t i - v t i⟫_ℝ) (y := |S|) hb1 hbJ0
  -- the total weight is at most `m D²`
  have hBD : ∑ i ∈ I t, m * ‖x t i - v t i‖ ^ 2 + bJ ≤ m * D ^ 2 := by
    let u : PiLp 2 E :=
      WithLp.toLp 2 fun i => if i ∈ I t then v t i else if i ∈ J then w i else x t i
    have hu : u ∈ prodSet C := by
      intro i
      show (if i ∈ I t then v t i else if i ∈ J then w i else x t i) ∈ C i
      split_ifs with h1 h2
      · exact ((hrun.2 t i).1 h1).1
      · exact hw i h2
      · exact hx i
    have hui : ∀ i, u i = if i ∈ I t then v t i else if i ∈ J then w i else x t i :=
      fun i => rfl
    have hnorm : ‖x t - u‖ ^ 2 =
        ∑ i ∈ I t, ‖x t i - v t i‖ ^ 2 + ∑ i ∈ J, ‖x t i - w i‖ ^ 2 := by
      have hdisj : Disjoint (I t) J := hJ.symm
      calc ‖x t - u‖ ^ 2 = ∑ i, ‖x t i - u i‖ ^ 2 := by
            rw [norm_sq_sum]; rfl
        _ = ∑ i ∈ I t ∪ J, ‖x t i - u i‖ ^ 2 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro i _ hi
            rw [Finset.mem_union] at hi
            push Not at hi
            rw [hui, ite_eq_right hi.1, ite_eq_right hi.2, sub_self, norm_zero]
            ring
        _ = ∑ i ∈ I t, ‖x t i - u i‖ ^ 2 + ∑ i ∈ J, ‖x t i - u i‖ ^ 2 :=
            Finset.sum_union hdisj
        _ = ∑ i ∈ I t, ‖x t i - v t i‖ ^ 2 + ∑ i ∈ J, ‖x t i - w i‖ ^ 2 := by
            congr 1
            · exact Finset.sum_congr rfl fun i hi => by rw [hui, ite_eq_left hi]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have : i ∉ I t := Finset.disjoint_left.mp hJ hi
              rw [hui, ite_eq_right this, ite_eq_left hi]
    have hdu := hD _ hx _ hu
    have hD0 : 0 ≤ D := (norm_nonneg _).trans hdu
    have hsq : ‖x t - u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdu 2
    rw [hbJ, ← Finset.mul_sum, ← mul_add, ← hnorm]
    exact mul_le_mul_of_nonneg_left hsq hM.le
  -- the final chain
  have hG0 : 0 ≤ ∑ i ∈ I t, ⟪g i, x t i - v t i⟫_ℝ :=
    Finset.sum_nonneg fun i hi => (block_gain hrun hM hx hi).1
  rw [hP, hGI]
  calc huber |∑ i ∈ I t, ⟪g i, x t i - v t i⟫_ℝ + S| (m * D ^ 2)
      ≤ huber |∑ i ∈ I t, ⟪g i, x t i - v t i⟫_ℝ + S|
          (∑ i ∈ I t, m * ‖x t i - v t i‖ ^ 2 + bJ) := huber_anti' (by positivity) hBD _
    _ ≤ huber (∑ i ∈ I t, ⟪g i, x t i - v t i⟫_ℝ + |S|)
          (∑ i ∈ I t, m * ‖x t i - v t i‖ ^ 2 + bJ) := by
        apply huber_mono' (by positivity)
        rw [abs_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ + |S|)]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hG0])
    _ ≤ huber (∑ i ∈ I t, ⟪g i, x t i - v t i⟫_ℝ) (∑ i ∈ I t, m * ‖x t i - v t i‖ ^ 2) +
          huber |S| bJ := h2
    _ ≤ ∑ i ∈ I t, huber (⟪g i, x t i - v t i⟫_ℝ) (m * ‖x t i - v t i‖ ^ 2) +
          (∑ i ∈ (I t)ᶜ, ‖g i - g' i‖ ^ 2) / (2 * m) := add_le_add hsub1 hinact

end Lemmata.BlockFW

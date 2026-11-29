module

public import Lemmata.FWPivoting.Run

@[expose] public section

/-!
# Active set identification for BPFW over the simplex (Appendix C)

On the simplex the multipliers average to zero, `∑ x_i λ_i(x) = 0`, so stationarity gives
complementary slackness, and coordinates with positive multiplier at `x⋆` are at most
`‖x - x⋆‖₁/2` at `x`. Lemma 3.1 of Bomze, Rinaldi and Zeffiro splits `λ_i(x) - λ_i(x⋆)` into a
gradient term, bounded by Hölder with the `ℓ¹` Lipschitz constant, and `∑ λ_j(x⋆)(x⋆_j - x_j)`,
bounded by `δ/2 ‖x - x⋆‖₁` through positive parts. In Theorem 9.3 the away vertex lies in `J` and
the local Frank–Wolfe vertex outside it; the pairwise step is chosen because
`g_a - g_w ≥ δ_min - L‖x - x⋆‖₁` while the Frank–Wolfe gap is at most `‖x - x⋆‖₁(L + δ/2)`, and
Assumption 1 forces a drop step.
-/

namespace Lemmata.FWPivoting

variable {n : ℕ}

theorem sum_mul_mult {x : Fin n → ℝ} (hx : IsSimplexPt x) (g : Fin n → ℝ) :
    ∑ i, x i * mult g x i = 0 := by
  unfold mult
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem mult_eq_sum {x : Fin n → ℝ} (hx : IsSimplexPt x) (g : Fin n → ℝ) (i : Fin n) :
    mult g x i = ∑ k, x k * (g i - g k) := by
  unfold mult
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem comp_slack {xs gs : Fin n → ℝ} (hxs : IsSimplexPt xs) (hstat : ∀ i, 0 ≤ mult gs xs i)
    {j : Fin n} (hj : 0 < mult gs xs j) : xs j = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hxs.1 i) (hstat i)).1
    (sum_mul_mult hxs gs) j (Finset.mem_univ j)
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · exact absurd h hj.ne'

theorem sum_pos_part {x xs : Fin n → ℝ} (hx : IsSimplexPt x) (hxs : IsSimplexPt xs) :
    ∑ j, max (x j - xs j) 0 = (∑ j, |x j - xs j|) / 2 ∧
      ∑ j, max (xs j - x j) 0 = (∑ j, |x j - xs j|) / 2 := by
  have h1 : ∀ t : ℝ, max t 0 = 1 / 2 * |t| + 1 / 2 * t := fun t => by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [max_eq_right ht.le, abs_of_neg ht]; ring
  have hsum : ∑ j, (x j - xs j) = 0 := by rw [Finset.sum_sub_distrib, hx.2, hxs.2, sub_self]
  have hsum' : ∑ j, (xs j - x j) = 0 := by rw [Finset.sum_sub_distrib, hx.2, hxs.2, sub_self]
  have habs : ∑ j, |xs j - x j| = ∑ j, |x j - xs j| :=
    Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  constructor
  · rw [Finset.sum_congr rfl fun j _ => h1 (x j - xs j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum]
    ring
  · rw [Finset.sum_congr rfl fun j _ => h1 (xs j - x j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum', habs]
    ring

namespace Proof

theorem step_multipliers : StepMultipliers := by
  intro n L g x x' hx
  refine ⟨fun a w v => by unfold mult; constructor <;> intro h <;> linarith, ?_⟩
  rintro ⟨a, w, v, hxa, hxw, -, -, hv, hcase⟩ j hj hlam
  rcases hcase with ⟨-, η, -, -, -, rfl⟩ | ⟨-, η, -, -, rfl⟩
  · have hja : j ≠ a := fun h => by rw [h] at hj; linarith
    have hjw : j ≠ w := fun h => by rw [h] at hj; linarith
    simp [hja, hjw, hj]
  · have hjv : j ≠ v := by
      rintro rfl
      have : mult g x j ≤ 0 := by
        rw [mult_eq_sum hx]
        exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hx.1 k)
          (by linarith [hv k])
      linarith
    simp [hjv, hj]

theorem multiplier_perturbation : MultiplierPerturbation := by
  intro n L δ g gs x xs hx hxs hstat hlip hδ i
  set h := ∑ j, |x j - xs j|
  have hx1 : ∀ j, x j ≤ 1 := fun j => by
    have := Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ j); rw [hx.2] at this
    exact this
  -- the gradient term
  have hA : |(g i - gs i) - ∑ j, (g j - gs j) * x j| ≤ L * h := by
    have : (g i - gs i) - ∑ j, (g j - gs j) * x j =
        ∑ j, (g j - gs j) * ((Pi.single i 1 : Fin n → ℝ) j - x j) := by
      simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hlip)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_le]
    rcases eq_or_ne j i with rfl | hji
    · simp only [Pi.single_eq_same]; constructor <;> linarith [hx.1 j, hx1 j]
    · simp only [Pi.single_eq_of_ne hji]; constructor <;> linarith [hx.1 j, hx1 j]
  -- the multiplier term
  have hB : -(∑ j, gs j * (x j - xs j)) = ∑ j, mult gs xs j * (xs j - x j) := by
    have hz : ∑ j, (∑ k, gs k * xs k) * (xs j - x j) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx.2, hxs.2, sub_self, mul_zero]
    have e : ∑ j, mult gs xs j * (xs j - x j) =
        ∑ j, gs j * (xs j - x j) - ∑ j, (∑ k, gs k * xs k) * (xs j - x j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold mult; ring
    rw [e, hz, sub_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ j, mult gs xs j * (xs j - x j) ≤ δ * max (xs j - x j) 0 ∧
      -(mult gs xs j * (xs j - x j)) ≤ δ * max (x j - xs j) 0 := by
    intro j
    by_cases hO : 0 < mult gs xs j ∧ x j = 0
    · have hxsj := comp_slack hxs hstat hO.1
      rw [hO.2, hxsj]; simp
    · have hj : mult gs xs j = 0 ∨ 0 < x j := by
        by_contra hcon
        push Not at hcon
        exact hO ⟨lt_of_le_of_ne (hstat j) (Ne.symm hcon.1), le_antisymm hcon.2 (hx.1 j)⟩
      have hle := hδ j hj
      have h0 := hstat j
      constructor
      · rcases le_or_gt 0 (xs j - x j) with hd | hd
        · rw [max_eq_left hd]; nlinarith
        · rw [max_eq_right hd.le]; nlinarith
      · rcases le_or_gt 0 (x j - xs j) with hd | hd
        · rw [max_eq_left hd]; nlinarith
        · rw [max_eq_right hd.le]; nlinarith
  obtain ⟨hp1, hp2⟩ := sum_pos_part hx hxs
  have hBup : ∑ j, mult gs xs j * (xs j - x j) ≤ δ * (h / 2) := by
    rw [← hp2, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hterm j).1
  have hBlo : -(∑ j, mult gs xs j * (xs j - x j)) ≤ δ * (h / 2) := by
    rw [← hp1, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => (hterm j).2
  have hsplit : mult g x i - mult gs xs i = ((g i - gs i) - ∑ j, (g j - gs j) * x j) +
      -(∑ j, gs j * (x j - xs j)) := by
    unfold mult
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit, hB]
  rw [abs_le] at hA ⊢
  constructor <;> nlinarith [hA.1, hA.2]

theorem multiplier_bounds : MultiplierBounds := by
  intro n L δ dmin h g gs x xs hx hxs hstat hlip hδ hpos hh
  have hpert := multiplier_perturbation n L δ g gs x xs hx hxs hstat hlip hδ
  have hlt : (∑ j, |x j - xs j|) * (L + δ / 2) < h * (L + δ / 2) :=
    mul_lt_mul_of_pos_right hh hpos
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have := (abs_le.1 (hpert i)).2
    linarith
  · have := (abs_le.1 (hpert j)).1
    linarith

theorem bpfw_identification : BPFWIdentification := by
  classical
  intro n L δ dmin grad x x' xs hL hd hx hxs hstat hlip hdmin hδ hclose hstep
  set g := grad x
  set gs := grad xs
  set h := ∑ i, |x i - xs i| with hhdef
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hmax : dmin ≤ max δ dmin := le_max_right _ _
  have hden : 0 < 3 * L + max δ dmin := by linarith
  have hrad : h * (3 * L + max δ dmin) < dmin := (lt_div_iff₀ hden).1 hclose
  have hLh : L * h < dmin := by nlinarith
  have h2Lh : 2 * L * h < dmin := by nlinarith
  have hδh : h * (2 * L + δ / 2) < dmin := by
    have : 2 * L + δ / 2 ≤ 3 * L + max δ dmin := by
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · linarith [le_max_left δ dmin]
      · linarith
    nlinarith
  have hh1 : h < 1 := by
    have : h * dmin < dmin := by nlinarith
    nlinarith
  -- gradient differences
  have hgdiff : ∀ i k, i ≠ k → gs i - gs k - L * h ≤ g i - g k := by
    intro i k hik
    have h2 : |g i - gs i| + |g k - gs k| ≤ L * h := by
      refine le_trans ?_ hlip
      rw [← Finset.sum_pair (f := fun j => |g j - gs j|) hik]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => abs_nonneg _
    have := neg_abs_le (g i - gs i)
    have := le_abs_self (g k - gs k)
    linarith
  have hmultdiff : ∀ i k, gs i - gs k = mult gs xs i - mult gs xs k := fun i k => by
    unfold mult; ring
  have hsep : ∀ i j, mult gs xs i = 0 → 0 < mult gs xs j → g i < g j := by
    intro i j hi hj
    have hij : j ≠ i := fun e => by rw [e] at hj; linarith
    have := hgdiff j i hij
    rw [hmultdiff, hi] at this
    linarith [hdmin j hj]
  have hlam0 : ∀ i, ¬ 0 < mult gs xs i → mult gs xs i = 0 :=
    fun i hi => le_antisymm (not_lt.1 hi) (hstat i)
  obtain ⟨hp1, -⟩ := sum_pos_part hx hxs
  have hsmall : ∀ j, 0 < mult gs xs j → x j ≤ h / 2 := by
    intro j hj
    rw [← hp1]
    have : x j = max (x j - xs j) 0 := by
      rw [comp_slack hxs hstat hj, sub_zero, max_eq_left (hx.1 j)]
    rw [this]
    exact Finset.single_le_sum (f := fun k => max (x k - xs k) 0) (fun k _ => le_max_right _ _)
      (Finset.mem_univ j)
  have hsmallsum : ∑ k, (if 0 < mult gs xs k then x k else 0) ≤ h / 2 := by
    rw [← hp1]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · rw [comp_slack hxs hstat hk, sub_zero, max_eq_left (hx.1 k)]
    · exact le_max_right _ _
  have hJmem : ∀ y i, i ∈ identSet gs xs y ↔ 0 < mult gs xs i ∧ 0 < y i := fun y i => by
    simp [identSet]
  obtain ⟨a, w, v, hxa, hxw, ha, hw, hv, hcase⟩ := hstep
  rcases (identSet gs xs x).eq_empty_or_nonempty with hJ | ⟨j0, hj0⟩
  · -- no coordinate of `J` is positive, and none becomes positive
    rw [hJ, Finset.card_empty, Nat.zero_sub, Nat.le_zero, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    rw [hJmem] at hj
    have hxj : x j = 0 := by
      by_contra hne
      have : j ∈ identSet gs xs x := (hJmem x j).2 ⟨hj.1, lt_of_le_of_ne (hx.1 j) (Ne.symm hne)⟩
      rw [hJ] at this; simp at this
    have hpos : 0 < mult g x j := by
      rw [mult_eq_sum hx]
      have hsupp : ∀ k, 0 < x k → mult gs xs k = 0 := fun k hk => hlam0 k fun hk' => by
        have : k ∈ identSet gs xs x := (hJmem x k).2 ⟨hk', hk⟩
        rw [hJ] at this; simp at this
      obtain ⟨k0, hk0⟩ : ∃ k, 0 < x k := by
        by_contra hcon; push Not at hcon
        have : ∑ k, x k ≤ 0 := Finset.sum_nonpos fun k _ => hcon k
        rw [hx.2] at this; linarith
      refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
      · rcases (hx.1 k).lt_or_eq with hk | hk
        · exact mul_nonneg hk.le (sub_nonneg.2 (hsep k j (hsupp k hk) hj.1).le)
        · rw [← hk, zero_mul]
      · exact mul_pos hk0 (sub_pos.2 (hsep k0 j (hsupp k0 hk0) hj.1))
    have := (step_multipliers n L g x x' hx).2 ⟨a, w, v, hxa, hxw, ha, hw, hv, hcase⟩ j hxj hpos
    linarith [hj.2]
  · obtain ⟨hj0l, hj0x⟩ := (hJmem x j0).1 hj0
    -- the away vertex lies in `J`
    have haJ : 0 < mult gs xs a := by
      by_contra hcon
      have := hsep a j0 (hlam0 a hcon) hj0l
      linarith [ha j0 hj0x]
    -- some active coordinate has zero multiplier
    obtain ⟨i0, hi0x, hi0l⟩ : ∃ i, 0 < x i ∧ mult gs xs i = 0 := by
      by_contra hcon
      push Not at hcon
      have heq : ∑ k, x k = ∑ k, (if 0 < mult gs xs k then x k else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rfl
        · rcases (hx.1 k).lt_or_eq with hk' | hk'
          · exact absurd (hcon k hk') (hlam0 k hk ▸ fun h => h rfl)
          · exact hk'.symm
      rw [hx.2] at heq
      linarith [hsmallsum]
    -- the local Frank–Wolfe vertex has zero multiplier
    have hwI : mult gs xs w = 0 := by
      by_contra hcon
      have hpos : 0 < mult gs xs w := lt_of_le_of_ne (hstat w) (Ne.symm hcon)
      have := hsep i0 w hi0l hpos
      linarith [hw i0 hi0x]
    have haw : a ≠ w := fun e => by rw [e] at haJ; linarith
    -- the spread of the multipliers on the support
    have hspread : dmin - L * h ≤ g a - g w := by
      have := hgdiff a w haw
      rw [hmultdiff, hwI] at this
      linarith [hdmin a haJ]
    -- the Frank–Wolfe gap is small
    have hgap : -(h * (L + δ / 2)) ≤ g v - ∑ j, g j * x j := by
      have := multiplier_perturbation n L δ g gs x xs hx hxs hstat hlip hδ v
      have h1 := (abs_le.1 this).1
      have h2 := hstat v
      unfold mult at h1 h2
      linarith
    rcases hcase with ⟨-, η, hη0, hηa, hηmin, rfl⟩ | ⟨hfw, -⟩
    · -- the pairwise step drops the away vertex
      have hηeq : η = x a := by
        by_contra hne
        have hlt : η < x a := lt_of_le_of_ne hηa hne
        have hq : (g a - g w) / (2 * L) ≤ η := by
          rcases min_le_iff.1 hηmin with h1 | h1
          · linarith
          · exact h1
        have hq' : (dmin - L * h) / (2 * L) ≤ η :=
          le_trans (div_le_div_of_nonneg_right hspread (by positivity)) hq
        have hxa' := hsmall a haJ
        rw [div_le_iff₀ (by positivity)] at hq'
        nlinarith
      subst hηeq
      have hsub : identSet gs xs (x + x a • (Pi.single w 1 - Pi.single a 1)) ⊆
          (identSet gs xs x).erase a := by
        intro i hi
        rw [hJmem] at hi
        have hia : i ≠ a := by
          rintro rfl
          have := hi.2
          simp [haw.symm] at this
        have hiw : i ≠ w := fun e => by rw [e] at hi; linarith [hi.1]
        rw [Finset.mem_erase, hJmem]
        refine ⟨hia, hi.1, ?_⟩
        have := hi.2
        simpa [Pi.single_apply, hia, hiw] using this
      have hamem : a ∈ identSet gs xs x := (hJmem x a).2 ⟨haJ, hxa⟩
      calc (identSet gs xs (x + x a • (Pi.single w 1 - Pi.single a 1))).card
          ≤ ((identSet gs xs x).erase a).card := Finset.card_le_card hsub
        _ = (identSet gs xs x).card - 1 := Finset.card_erase_of_mem hamem
    · -- a Frank–Wolfe step is impossible this close to `x⋆`
      exfalso
      nlinarith

end Proof

end Lemmata.FWPivoting

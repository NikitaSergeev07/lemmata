module

public import Lemmata.CommonInfoUDISJ.Proof.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The information-theoretic fooling set method

For entries `(a i, b i)` of a nonnegative matrix with positive values, a uniform random choice of
one of the entries and the seed of a factorization given that entry have mutual information at
most the logarithm of the number of terms. Cut and paste bounds this information from below in
terms of the ratios `M (a i) (b j) · M (a j) (b i) / (M (a i) (b i) · M (a j) (b j))`. For a
fooling set the bound survives a small shift of the matrix, also when the rows are shifted by
different amounts, as in the slack matrix of a polytope in its dilate.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

namespace Proof

variable {I J ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The information-theoretic fooling set method.** Let `(a i, b i)` be finitely many entries
of a matrix `M` with positive values. If `M` has a nonnegative factorization with `r` terms, then
`log m - (log 2 / m) · ∑ √(M (a i) (b j) · M (a j) (b i) / (M (a i) (b i) · M (a j) (b j)))`
is at most `log r`, where `m` is the number of entries and the sum is over the ordered pairs of
distinct indices. -/
theorem foolingSet_info [Nonempty ι] (M : Matrix I J ℝ) (a : ι → I) (b : ι → J)
    (hpos : ∀ i, 0 < M (a i) (b i)) (r : ℕ) (hr : nonnegRank M ≤ r) :
    log (Fintype.card ι) - log 2 / Fintype.card ι * ∑ i, ∑ j, (if i = j then 0 else
      √(M (a i) (b j) * M (a j) (b i) / (M (a i) (b i) * M (a j) (b j)))) ≤ log r := by
  obtain ⟨T, U, h⟩ := nonnegRank_le_iff.mp hr
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL : 0 < log 2 := log_pos one_lt_two
  set P : ι × Fin r → ℝ := fun x =>
    T (a x.1) x.2 * U x.2 (b x.1) / (Fintype.card ι * M (a x.1) (b x.1)) with hPdef
  have hP0 : ∀ x, 0 ≤ P x := fun x =>
    div_nonneg (mul_nonneg (h.1 _ _) (h.2.1 _ _)) (mul_nonneg hm.le (hpos _).le)
  have hrow : ∀ i, ∑ k, P (i, k) = 1 / Fintype.card ι := by
    intro i
    simp only [hPdef]
    rw [← Finset.sum_div, ← h.2.2]
    have := (hpos i).ne'
    field_simp
  have hP : IsDistribution P := by
    refine ⟨hP0, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hid : law P (fun ω => (Prod.fst ω, Prod.snd ω)) = P := law_id P
  have hZ : ∀ i, law P Prod.fst i = 1 / Fintype.card ι := fun i => by
    rw [law_fst, hrow]
  have hent : entropy (law P Prod.fst) = log (Fintype.card ι) := by
    rw [entropy]
    simp only [hZ]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, negMulLog, one_div, log_inv]
    field_simp
  -- the upper bound by the number of terms
  have hup : mutualInfo P Prod.fst Prod.snd ≤ log r := by
    rw [mutualInfo_comm hP0, mutualInfo_eq_sub]
    have h1 := condEntropy_nonneg hP0 (Prod.snd : ι × Fin r → Fin r) (Prod.fst : ι × Fin r → ι)
    have h2 := entropy_law_le_log_card hP (Prod.snd : ι × Fin r → Fin r)
    rw [Fintype.card_fin] at h2
    linarith
  -- the lower bound
  have hb := condEntropy_le_sum_sqrt P hP0 Prod.fst Prod.snd
  rw [hid] at hb
  have hterm : ∀ i j, ∑ k, √(P (i, k) * P (j, k)) ≤
      1 / Fintype.card ι * √(M (a i) (b j) * M (a j) (b i) / (M (a i) (b i) * M (a j) (b j))) := by
    intro i j
    have hpp : 0 < M (a i) (b i) * M (a j) (b j) := mul_pos (hpos i) (hpos j)
    have e : ∀ k, √(P (i, k) * P (j, k)) =
        √(T (a i) k * U k (b i) * (T (a j) k * U k (b j))) /
          (Fintype.card ι * √(M (a i) (b i) * M (a j) (b j))) := by
      intro k
      simp only [hPdef]
      rw [show T (a i) k * U k (b i) / (Fintype.card ι * M (a i) (b i)) *
        (T (a j) k * U k (b j) / (Fintype.card ι * M (a j) (b j))) =
          T (a i) k * U k (b i) * (T (a j) k * U k (b j)) /
            ((Fintype.card ι : ℝ) ^ 2 * (M (a i) (b i) * M (a j) (b j))) by
          have := (hpos i).ne'
          have := (hpos j).ne'
          field_simp,
        sqrt_div' _ (mul_nonneg (sq_nonneg _) hpp.le), sqrt_mul (sq_nonneg _), sqrt_sq hm.le]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_div, sqrt_div' _ hpp.le]
    have hcp := (cut_and_paste h (a i) (a j) (b i) (b j)).2
    have hs : 0 < √(M (a i) (b i) * M (a j) (b j)) := sqrt_pos.mpr hpp
    rw [div_le_iff₀ (mul_pos hm hs)]
    calc ∑ k, √(T (a i) k * U k (b i) * (T (a j) k * U k (b j)))
        ≤ √(M (a i) (b j) * M (a j) (b i)) := hcp
      _ = 1 / Fintype.card ι * (√(M (a i) (b j) * M (a j) (b i)) /
          √(M (a i) (b i) * M (a j) (b j))) *
            (Fintype.card ι * √(M (a i) (b i) * M (a j) (b j))) := by
          field_simp
  have hsum : ∑ i, ∑ j, (if i = j then 0 else ∑ k, √(P (i, k) * P (j, k))) ≤
      1 / Fintype.card ι * ∑ i, ∑ j, (if i = j then 0 else
        √(M (a i) (b j) * M (a j) (b i) / (M (a i) (b i) * M (a j) (b j)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact hterm i j
  have hmi := mutualInfo_eq_sub P (Prod.fst : ι × Fin r → ι) (Prod.snd : ι × Fin r → Fin r)
  rw [hent] at hmi
  have e : log 2 / Fintype.card ι * ∑ i, ∑ j, (if i = j then 0 else
      √(M (a i) (b j) * M (a j) (b i) / (M (a i) (b i) * M (a j) (b j)))) =
        log 2 * (1 / Fintype.card ι * ∑ i, ∑ j, (if i = j then 0 else
          √(M (a i) (b j) * M (a j) (b i) / (M (a i) (b i) * M (a j) (b j))))) := by
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hsum hL.le]

/-- The sum of a constant over the ordered pairs of distinct indices. -/
theorem sum_sum_ite_const (κ : ℝ) :
    ∑ i : ι, ∑ j : ι, (if i = j then 0 else κ) =
      Fintype.card ι * ((Fintype.card ι - 1) * κ) := by
  have e : ∀ i : ι, ∑ j : ι, (if i = j then 0 else κ) = (Fintype.card ι - 1) * κ := by
    intro i
    have e1 : ∀ j : ι, (if i = j then 0 else κ) = κ - if i = j then κ else 0 := by
      intro j
      by_cases hij : i = j <;> simp [hij]
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Fooling sets and shifts by rows.** Let `(a i, b i)` be a fooling set of `m ≥ 2` entries of
a matrix `M`: the entries are at least `δm > 0`, and for two different entries one of the two
crossed entries of `M` vanishes and the other is at most `δp`, where `δm ≤ 2 δp`. Let the row `i`
of `M` be shifted by `y i`, where `0 ≤ y i ≤ x` and
`x ≤ δm² / δp · (log₂ (m / α) / (m - 1))²` for some `0 < α < m`. Then every nonnegative
factorization of the shifted matrix has at least `α` terms. -/
theorem foolingSet_rowShift (M : Matrix I J ℝ) (a : ι → I) (b : ι → J) (δm δp x α : ℝ)
    (y : I → ℝ) (hcard : 2 ≤ Fintype.card ι) (hδm : 0 < δm) (hδ : δm ≤ 2 * δp)
    (hdiag : ∀ i, δm ≤ M (a i) (b i)) (hcross : ∀ i j, i ≠ j → M (a i) (b j) ≤ δp)
    (hfool : ∀ i j, i ≠ j → M (a i) (b j) = 0 ∨ M (a j) (b i) = 0) (hy0 : ∀ i, 0 ≤ y i)
    (hyx : ∀ i, y i ≤ x) (hα0 : 0 < α) (hα : α < Fintype.card ι)
    (hx : x ≤ δm ^ 2 / δp * (logb 2 (Fintype.card ι / α) / (Fintype.card ι - 1)) ^ 2)
    (r : ℕ) (hr : nonnegRank (fun i j => M i j + y i : Matrix I J ℝ) ≤ r) : α ≤ r := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hm2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hδp : 0 < δp := by linarith
  have hL : 0 < log 2 := log_pos one_lt_two
  have i₀ : ι := Classical.arbitrary ι
  have hx0 : 0 ≤ x := (hy0 (a i₀)).trans (hyx (a i₀))
  have hpos : ∀ i, 0 < M (a i) (b i) + y (a i) := fun i => by linarith [hdiag i, hy0 (a i)]
  -- the rank is positive
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    have hz : nonnegRank (fun i j => M i j + y i : Matrix I J ℝ) = 0 :=
      le_antisymm (by simpa using hr) zero_le
    have h0 := congrFun (congrFun ((nonnegRank_small _).1.mp hz) (a i₀)) (b i₀)
    simp only [Matrix.zero_apply] at h0
    linarith [hpos i₀]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hfi := foolingSet_info (ι := ι) (fun i j => M i j + y i : Matrix I J ℝ) a b hpos r hr
  -- the constant
  set κ := logb 2 (Fintype.card ι / α) / (Fintype.card ι - 1) with hκ
  have hratio : 1 < (Fintype.card ι : ℝ) / α := by
    rw [one_lt_div hα0]
    exact hα
  have hκ0 : 0 ≤ κ := div_nonneg (logb_nonneg one_lt_two hratio.le) (by linarith)
  have hxκ : x * δp ≤ δm ^ 2 * κ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hx hδp.le
    have e : δm ^ 2 / δp * κ ^ 2 * δp = δm ^ 2 * κ ^ 2 := by field_simp
    linarith
  have hR : x * (x + δp) ≤ κ ^ 2 * (x + δm) ^ 2 := by
    have key : δp * (κ ^ 2 * (x + δm) ^ 2 - x * (x + δp)) =
        (x + δp) * (δm ^ 2 * κ ^ 2 - x * δp) + κ ^ 2 * x * (δp * x + δm * (2 * δp - δm)) := by
      ring
    have h1 : 0 ≤ (x + δp) * (δm ^ 2 * κ ^ 2 - x * δp) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ κ ^ 2 * x * (δp * x + δm * (2 * δp - δm)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hx0)
        (add_nonneg (mul_nonneg hδp.le hx0) (mul_nonneg hδm.le (by linarith)))
    have h3 : 0 ≤ δp * (κ ^ 2 * (x + δm) ^ 2 - x * (x + δp)) := by
      rw [key]
      linarith
    have h4 := (mul_nonneg_iff_of_pos_left hδp).mp h3
    linarith
  -- the bound for two shifts in `[0, x]`: the difference is affine in each shift, and it is
  -- nonnegative at the four corners
  have hG : ∀ u v : ℝ, 0 ≤ u → u ≤ x → 0 ≤ v → v ≤ x →
      u * (δp + v) ≤ κ ^ 2 * ((δm + u) * (δm + v)) := by
    intro u v hu0 hux hv0 hvx
    rcases hx0.eq_or_lt with hx00 | hxpos
    · have hu : u = 0 := le_antisymm (by linarith) hu0
      rw [hu, zero_mul]
      positivity
    · have key : x ^ 2 * (κ ^ 2 * ((δm + u) * (δm + v)) - u * (δp + v)) =
          (x - u) * (x - v) * (κ ^ 2 * δm ^ 2) + (x - u) * v * (κ ^ 2 * (δm * (δm + x))) +
            u * (x - v) * (κ ^ 2 * δm * x + (δm ^ 2 * κ ^ 2 - x * δp)) +
              u * v * (κ ^ 2 * (x + δm) ^ 2 - x * (x + δp)) := by
        ring
      have h1 : 0 ≤ (x - u) * (x - v) * (κ ^ 2 * δm ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      have h2 : 0 ≤ (x - u) * v * (κ ^ 2 * (δm * (δm + x))) :=
        mul_nonneg (mul_nonneg (by linarith) hv0) (by positivity)
      have h3 : 0 ≤ u * (x - v) * (κ ^ 2 * δm * x + (δm ^ 2 * κ ^ 2 - x * δp)) :=
        mul_nonneg (mul_nonneg hu0 (by linarith))
          (add_nonneg (by positivity) (by linarith))
      have h4 : 0 ≤ u * v * (κ ^ 2 * (x + δm) ^ 2 - x * (x + δp)) :=
        mul_nonneg (mul_nonneg hu0 hv0) (by linarith)
      have h5 : 0 ≤ x ^ 2 * (κ ^ 2 * ((δm + u) * (δm + v)) - u * (δp + v)) := by
        rw [key]
        linarith
      have h6 := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < x ^ 2)).mp h5
      linarith
  -- every term is at most `κ`
  have hterm : ∀ i j, i ≠ j → √((M (a i) (b j) + y (a i)) * (M (a j) (b i) + y (a j)) /
      ((M (a i) (b i) + y (a i)) * (M (a j) (b j) + y (a j)))) ≤ κ := by
    intro i j hij
    have hu0 := hy0 (a i)
    have hv0 := hy0 (a j)
    have hnum : (M (a i) (b j) + y (a i)) * (M (a j) (b i) + y (a j)) ≤
        κ ^ 2 * ((δm + y (a i)) * (δm + y (a j))) := by
      rcases hfool i j hij with h0 | h0
      · rw [h0, zero_add]
        refine le_trans ?_ (hG _ _ hu0 (hyx _) hv0 (hyx _))
        exact mul_le_mul_of_nonneg_left (by linarith [hcross j i (Ne.symm hij)]) hu0
      · rw [h0, zero_add]
        have h1 : (M (a i) (b j) + y (a i)) * y (a j) ≤ y (a j) * (δp + y (a i)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [hcross i j hij]) hv0
        have h2 := hG _ _ hv0 (hyx (a j)) hu0 (hyx (a i))
        rw [mul_comm (δm + y (a j))] at h2
        exact h1.trans h2
    have hden : (δm + y (a i)) * (δm + y (a j)) ≤
        (M (a i) (b i) + y (a i)) * (M (a j) (b j) + y (a j)) :=
      mul_le_mul (by linarith [hdiag i]) (by linarith [hdiag j]) (by linarith) (hpos i).le
    have hd0 : 0 < (δm + y (a i)) * (δm + y (a j)) := by positivity
    rw [sqrt_le_left hκ0, div_le_iff₀ (mul_pos (hpos i) (hpos j))]
    exact hnum.trans (mul_le_mul_of_nonneg_left hden (sq_nonneg κ))
  have hsum : ∑ i, ∑ j, (if i = j then 0 else
      √((M (a i) (b j) + y (a i)) * (M (a j) (b i) + y (a j)) /
        ((M (a i) (b i) + y (a i)) * (M (a j) (b j) + y (a j))))) ≤
          Fintype.card ι * ((Fintype.card ι - 1) * κ) := by
    rw [← sum_sum_ite_const]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact hterm i j hij
  have hm0 : (0 : ℝ) < Fintype.card ι := by linarith
  have hκlog : log 2 * ((Fintype.card ι - 1) * κ) = log (Fintype.card ι) - log α := by
    rw [hκ, logb, log_div hm0.ne' hα0.ne']
    have h1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hfin : log α ≤ log r := by
    have h1 : log 2 / Fintype.card ι * ∑ i, ∑ j, (if i = j then 0 else
        √((M (a i) (b j) + y (a i)) * (M (a j) (b i) + y (a j)) /
          ((M (a i) (b i) + y (a i)) * (M (a j) (b j) + y (a j))))) ≤
            log 2 / Fintype.card ι * (Fintype.card ι * ((Fintype.card ι - 1) * κ)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hL.le hm0.le)
    have h2 : log 2 / Fintype.card ι * (Fintype.card ι * ((Fintype.card ι - 1) * κ)) =
        log 2 * ((Fintype.card ι - 1) * κ) := by
      field_simp
    linarith
  exact (log_le_log_iff hα0 hrpos).mp hfin

/-- **Fooling sets and shifts.** Let `(a i, b i)` be a fooling set of `m ≥ 2` entries of a matrix
`M`: the entries are at least `δm > 0`, and for two different entries one of the two crossed
entries of `M` vanishes and the other is at most `δp`, where `δm ≤ 2 δp`. If
`0 ≤ x ≤ δm² / δp · (log₂ (m / α) / (m - 1))²` for some `0 < α < m`, then every nonnegative
factorization of the shift of `M` by `x` has at least `α` terms. -/
theorem foolingSet_shift (M : Matrix I J ℝ) (a : ι → I) (b : ι → J) (δm δp x α : ℝ)
    (hcard : 2 ≤ Fintype.card ι) (hδm : 0 < δm) (hδ : δm ≤ 2 * δp)
    (hdiag : ∀ i, δm ≤ M (a i) (b i)) (hcross : ∀ i j, i ≠ j → M (a i) (b j) ≤ δp)
    (hfool : ∀ i j, i ≠ j → M (a i) (b j) = 0 ∨ M (a j) (b i) = 0) (hx0 : 0 ≤ x)
    (hα0 : 0 < α) (hα : α < Fintype.card ι)
    (hx : x ≤ δm ^ 2 / δp * (logb 2 (Fintype.card ι / α) / (Fintype.card ι - 1)) ^ 2)
    (r : ℕ) (hr : nonnegRank (fun i j => M i j + x : Matrix I J ℝ) ≤ r) : α ≤ r :=
  foolingSet_rowShift M a b δm δp x α (fun _ => x) hcard hδm hδ hdiag hcross hfool
    (fun _ => hx0) (fun _ => le_rfl) hα0 hα hx r hr

end Proof

end Lemmata.CommonInfoUDISJ

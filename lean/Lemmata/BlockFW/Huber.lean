module

public import Lemmata.BlockFW.Statement

@[expose] public section

/-!
# The Huber perspective (Fact 1.2, Lemmas 1.2 and 1.3)

For `y ≥ 0`, `ρ(y, b) = (y - c)²/(2b) + c` with `c = max(y - b, 0)`, and the quadratic
`(y - c)²/(2b) + c` is at least `ρ(y, b)` for every `c ≥ 0` (Lemma 1.2). Together with
`∑ a_i²/b_i ≥ (∑ a_i)²/∑ b_i` this gives the subadditivity of `ρ`. For the recursion, `h_1 ≤ b/2`
forces `h_k + a_k ≤ b` from `k = 1` on, where `ρ` is the quadratic `(h_k + a_k)²/(2b)`, and the
reciprocals `1/h_k` grow by at least `(1 + 2a_k/h_1 + (a_k/h_1)²)/(2b)` per step.
-/

namespace Lemmata.BlockFW

universe u

section Facts

theorem huber_def (x b : ℝ) :
    huber x b = if b ≤ |x| then |x| - b / 2 else x ^ 2 / (2 * b) := rfl

theorem huber_abs (x b : ℝ) : huber |x| b = huber x b := by
  simp [huber_def, sq_abs]

theorem huber_nonneg {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ huber x b := by
  rw [huber_def]
  split_ifs with h
  · linarith
  · positivity

theorem huber_neg (x b : ℝ) : huber (-x) b = huber x b := by
  simp [huber_def, abs_neg]

theorem huber_mono {b : ℝ} (hb : 0 < b) {x y : ℝ} (hxy : |x| ≤ |y|) : huber x b ≤ huber y b := by
  rw [huber_def, huber_def]
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hx0 := abs_nonneg x
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · -- `|x| < b ≤ |y|`
    rw [div_le_iff₀ (by positivity), hx2]
    push Not at h1
    nlinarith
  · push Not at h1 h2
    rw [hx2, hy2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ hx0 hxy 2

theorem huber_anti {b : ℝ} (hb : 0 < b) (x : ℝ) {b' : ℝ} (hbb : b ≤ b') :
    huber x b' ≤ huber x b := by
  rw [huber_def, huber_def]
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hx0 := abs_nonneg x
  have hb' : 0 < b' := hb.trans_le hbb
  split_ifs with h1 h2 h2
  · linarith
  · exact absurd (hbb.trans h1) h2
  · -- `b ≤ |x| < b'`
    push Not at h1
    rw [div_le_iff₀ (by positivity), hx2]
    nlinarith
  · rw [hx2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem huber_tangent {b : ℝ} (hb : 0 < b) (x : ℝ) : x - b / 2 ≤ huber x b := by
  rw [huber_def]
  split_ifs with h
  · linarith [le_abs_self x]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - b)]

/-- Lemma 1.2. -/
theorem max_quad_aux {x c b : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hb : 0 < b) :
    huber x b ≤ (x - c) ^ 2 / (2 * b) + c := by
  rw [huber_def, abs_of_nonneg hx]
  split_ifs with h
  · have : x - b / 2 - c ≤ (x - c) ^ 2 / (2 * b) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x - c - b)]
    linarith
  · push Not at h
    have : x ^ 2 / (2 * b) - c ≤ (x - c) ^ 2 / (2 * b) := by
      rw [← sub_nonneg]
      have e : (x - c) ^ 2 / (2 * b) - (x ^ 2 / (2 * b) - c) = c * (c + 2 * (b - x)) / (2 * b) := by
        field_simp; ring
      rw [e]
      apply div_nonneg _ (by positivity)
      exact mul_nonneg hc (by linarith)
    linarith

/-- For `y ≥ 0`, `ρ(y, b)` is the minimum of the quadratic of Lemma 1.2. -/
theorem huber_eq_quad {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) :
    huber y b = (y - max (y - b) 0) ^ 2 / (2 * b) + max (y - b) 0 := by
  rw [huber_def, abs_of_nonneg hy]
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    field_simp
    ring
  · push Not at h
    rw [max_eq_right (by linarith)]
    ring

/-- Fact 1.2: subadditivity. -/
theorem huber_subadd {α : Type*} (s : Finset α) (x b : α → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    huber (∑ i ∈ s, x i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, huber (x i) (b i) := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp [huber_def]
  have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  set y : α → ℝ := fun i => |x i| with hy
  set c : α → ℝ := fun i => max (y i - b i) 0 with hc
  -- reduce to `|x_i|`
  have h1 : huber (∑ i ∈ s, x i) (∑ i ∈ s, b i) ≤ huber (∑ i ∈ s, y i) (∑ i ∈ s, b i) := by
    apply huber_mono hB
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (x i))]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i ∈ s, huber (x i) (b i) =
      ∑ i ∈ s, ((y i - c i) ^ 2 / (2 * b i) + c i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← huber_abs, huber_eq_quad (abs_nonneg _) (hb i hi)]
  have hS := Finset.sq_sum_div_le_sum_sq_div s (fun i => y i - c i)
    (g := fun i => 2 * b i) (fun i hi => by have := hb i hi; positivity)
  have hS' : (∑ i ∈ s, (y i - c i)) ^ 2 / (2 * ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, (y i - c i) ^ 2 / (2 * b i) := by
    rw [← Finset.mul_sum] at hS
    exact hS
  have h3 := max_quad_aux (x := ∑ i ∈ s, y i) (c := ∑ i ∈ s, c i) (b := ∑ i ∈ s, b i)
    (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (Finset.sum_nonneg fun i _ => le_max_right _ _) hB
  rw [← Finset.sum_sub_distrib] at h3
  rw [h2, Finset.sum_add_distrib]
  linarith

end Facts

/-- Lemma 1.3. -/
theorem huber_recursion_aux {h a : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (hh : ∀ t, 0 ≤ h t)
    (ha : ∀ t, 0 ≤ a t) (hrec : ∀ t, huber (h t + a t) b ≤ h t - h (t + 1)) :
    (∀ t, h (t + 1) ≤ h t) ∧ h 1 ≤ b / 2 - a 0 ∧
      ∀ t : ℕ, 2 ≤ t → h t ≤ 2 * b / ((t : ℝ) - 1 + 2 * b / h 1 +
        ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2)) := by
  have hmono : ∀ t, h (t + 1) ≤ h t := fun t => by
    have := huber_nonneg hb (h t + a t); linarith [hrec t]
  have h1 : h 1 ≤ b / 2 - a 0 := by
    have := huber_tangent hb (h 0 + a 0); linarith [hrec 0]
  refine ⟨hmono, h1, ?_⟩
  have hanti : ∀ k j, k ≤ j → h j ≤ h k := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hmono j).trans ih
  have hh1 : h 1 ≤ b / 2 := by linarith [ha 0]
  -- from `k = 1` on, `ρ` is quadratic
  have hquad : ∀ k, 1 ≤ k → (h k + a k) ^ 2 / (2 * b) ≤ h k - h (k + 1) := by
    intro k hk
    have hhk : h k ≤ b / 2 := (hanti 1 k hk).trans hh1
    have hr := hrec k
    rw [huber_def, abs_of_nonneg (by linarith [hh k, ha k])] at hr
    split_ifs at hr with hc
    · -- then `h k + a k = b`
      have hk1 := hh (k + 1)
      have : h k + a k ≤ b := by linarith
      have heq : h k + a k = b := le_antisymm this hc
      rw [heq]
      have : b ^ 2 / (2 * b) = b / 2 := by field_simp
      rw [this]
      rw [heq] at hr
      linarith
    · exact hr
  intro t ht
  have hden : 0 < (t : ℝ) - 1 + 2 * b / h 1 +
      ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2) := by
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have : 0 ≤ 2 * b / h 1 := div_nonneg (by linarith) (hh 1)
    have : 0 ≤ ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2) :=
      Finset.sum_nonneg fun k _ => add_nonneg (div_nonneg (by linarith [ha k]) (hh 1))
        (sq_nonneg _)
    linarith
  rcases (hh t).lt_or_eq with htpos | ht0
  swap
  · rw [← ht0]; positivity
  -- all `h_k`, `k ≤ t`, are positive
  have hpos : ∀ k ≤ t, 0 < h k := fun k hk => lt_of_lt_of_le htpos (hanti k t hk)
  have hh1p : 0 < h 1 := hpos 1 (by omega)
  -- the reciprocals grow
  have hstep : ∀ k, 1 ≤ k → k < t →
      (1 + 2 * a k / h 1 + (a k / h 1) ^ 2) / (2 * b) ≤ 1 / h (k + 1) - 1 / h k := by
    intro k hk hkt
    have hk0 := hpos k hkt.le
    have hk1 := hpos (k + 1) hkt
    have hq := hquad k hk
    have hle1 : h k ≤ h 1 := hanti 1 k hk
    have hle2 : h (k + 1) ≤ h 1 := hanti 1 (k + 1) (by omega)
    have hle3 : h (k + 1) ≤ h k := hmono k
    have e : 1 / h (k + 1) - 1 / h k = (h k - h (k + 1)) / (h k * h (k + 1)) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    -- `(h_k + a_k)² ≥ (1 + 2a_k/h_1 + (a_k/h_1)²) h_k h_{k+1}`
    have hak := ha k
    have key : (1 + 2 * a k / h 1 + (a k / h 1) ^ 2) * (h k * h (k + 1)) ≤ (h k + a k) ^ 2 := by
      have t1 : h k * h (k + 1) ≤ h k ^ 2 := by nlinarith
      have t2 : 2 * a k / h 1 * (h k * h (k + 1)) ≤ 2 * a k * h k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hh1p]
        have : h k * h (k + 1) ≤ h k * h 1 := mul_le_mul_of_nonneg_left hle2 hk0.le
        nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * a k)]
      have t3 : (a k / h 1) ^ 2 * (h k * h (k + 1)) ≤ a k ^ 2 := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : h k * h (k + 1) ≤ h 1 ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (a k))]
      nlinarith
    have : (h k + a k) ^ 2 ≤ (h k - h (k + 1)) * (2 * b) := by
      rw [div_le_iff₀ (by positivity)] at hq; linarith
    calc (1 + 2 * a k / h 1 + (a k / h 1) ^ 2) / (2 * b) * (h k * h (k + 1))
        = (1 + 2 * a k / h 1 + (a k / h 1) ^ 2) * (h k * h (k + 1)) / (2 * b) := by ring
      _ ≤ (h k + a k) ^ 2 / (2 * b) := div_le_div_of_nonneg_right key (by positivity)
      _ ≤ h k - h (k + 1) := hq
  -- telescoping
  have htele : ∀ n, 1 ≤ n → n ≤ t →
      (∑ k ∈ Finset.Ico 1 n, (1 + 2 * a k / h 1 + (a k / h 1) ^ 2)) / (2 * b) ≤
        1 / h n - 1 / h 1 := by
    intro n hn hnt
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, add_div]
      have := hstep n hn (by omega)
      linarith [ih (by omega)]
  have hT := htele t (by omega) le_rfl
  have hsum : ∑ k ∈ Finset.Ico 1 t, (1 + 2 * a k / h 1 + (a k / h 1) ^ 2) =
      ((t : ℝ) - 1) + ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2) := by
    rw [show (fun k => 1 + 2 * a k / h 1 + (a k / h 1) ^ 2) =
      fun k => 1 + (2 * a k / h 1 + (a k / h 1) ^ 2) by funext k; ring]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    push_cast [show 1 ≤ t by omega]
    ring
  rw [hsum] at hT
  -- invert
  rw [le_div_iff₀ hden]
  have e2 : 2 * b / h 1 = 2 * b * (1 / h 1) := by ring
  have hinv : 1 / h t * h t = 1 := by field_simp
  have : ((t : ℝ) - 1 + ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2)) ≤
      2 * b * (1 / h t - 1 / h 1) := by
    rw [div_le_iff₀ (by positivity)] at hT; linarith
  calc h t * ((t : ℝ) - 1 + 2 * b / h 1 +
        ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2))
      = h t * (((t : ℝ) - 1 + ∑ k ∈ Finset.Ico 1 t, (2 * a k / h 1 + (a k / h 1) ^ 2)) +
          2 * b * (1 / h 1)) := by rw [e2]; ring
    _ ≤ h t * (2 * b * (1 / h t - 1 / h 1) + 2 * b * (1 / h 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) htpos.le
    _ = 2 * b * (1 / h t * h t) := by ring
    _ = 2 * b := by rw [hinv, mul_one]

namespace Proof

theorem huber_facts : HuberFacts := by
  intro b hb
  exact ⟨huber_nonneg hb, fun x => huber_neg x b, fun x y h => huber_mono hb h,
    fun x b' hbb => huber_anti hb x hbb, huber_tangent hb⟩

theorem huber_subadditive : HuberSubadditive.{u} := by
  intro α s x b hb
  exact huber_subadd s x b hb

theorem max_quad' : MaxQuad := by
  intro x c b hx hc hb
  exact max_quad_aux hx hc hb

theorem huber_recursion' : HuberRecursion := by
  intro h a b hb hh ha hrec
  exact huber_recursion_aux hb hh ha hrec

end Proof

end Lemmata.BlockFW

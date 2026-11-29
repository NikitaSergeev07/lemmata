module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Sequence lemmas

Facts about real sequences that turn the per-step guarantees of an algorithm into a rate. They do
not mention the algorithm.

*Drop-step accounting.* Algorithms with active sets alternate between steps that contract the
primal gap and may enlarge the active set by one vertex, and drop steps that only remove a vertex.
A drop step needs an earlier step that added the vertex, so at least half of the steps contract.
-/

namespace Lemmata.FrankWolfe

/-- **Drop-step accounting**, general form. Let `P k t` be a property of time `t` after `k`
progress steps. If every step from a time with `P k t` is either a progress step, giving
`P (k + 1) (t + 1)` while the counter `c` grows by at most one, or a drop step, keeping `P k` while
`c` drops by at least one, then the first `t` steps split into `k` progress steps and `b` drop
steps with `c t + b ≤ c 0 + k` and `P k t`. -/
theorem drop_step_induction {c : ℕ → ℕ} {P : ℕ → ℕ → Prop} (h0 : P 0 0)
    (hstep : ∀ t k, P k t → (P (k + 1) (t + 1) ∧ c (t + 1) ≤ c t + 1) ∨
      (P k (t + 1) ∧ c (t + 1) + 1 ≤ c t)) :
    ∀ t, ∃ k b : ℕ, k + b = t ∧ c t + b ≤ c 0 + k ∧ P k t := by
  intro t
  induction t with
  | zero => exact ⟨0, 0, rfl, le_rfl, h0⟩
  | succ t ih =>
    obtain ⟨k, b, hkb, hc, hP⟩ := ih
    rcases hstep t k hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k + 1, b, by omega, by omega, h1⟩
    · exact ⟨k, b + 1, by omega, by omega, h1⟩

/-- **Drop-step accounting.** Let every step either contract `h` by the factor `q ≥ 0` while the
counter `c` grows by at most one, or not increase `h` while `c` drops by at least one. Then the
first `t` steps split into `k` contracting steps and `b` drop steps with `c t + b ≤ c 0 + k`, and
`h t ≤ q ^ k * h 0`. -/
theorem drop_step_count {h : ℕ → ℝ} {c : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ t, (h (t + 1) ≤ q * h t ∧ c (t + 1) ≤ c t + 1) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t)) :
    ∀ t, ∃ k b : ℕ, k + b = t ∧ c t + b ≤ c 0 + k ∧ h t ≤ q ^ k * h 0 :=
  drop_step_induction (P := fun k t => h t ≤ q ^ k * h 0) (by simp) fun t k hP =>
    (hstep t).imp
      (fun ⟨h1, h2⟩ => ⟨by
        calc h (t + 1) ≤ q * h t := h1
          _ ≤ q * (q ^ k * h 0) := mul_le_mul_of_nonneg_left hP hq
          _ = q ^ (k + 1) * h 0 := by ring, h2⟩)
      (fun ⟨h1, h2⟩ => ⟨h1.trans hP, h2⟩)

/-- With `q ≤ 1`, `h 0 ≥ 0` and a counter that never falls below its initial value, drop-step
accounting gives a geometric rate at half speed: `h t ≤ q ^ ⌈t/2⌉ * h 0`. -/
theorem drop_step_geometric {h : ℕ → ℝ} {c : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : 0 ≤ h 0) (hc : ∀ t, c 0 ≤ c t)
    (hstep : ∀ t, (h (t + 1) ≤ q * h t ∧ c (t + 1) ≤ c t + 1) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t)) :
    ∀ t, h t ≤ q ^ ((t + 1) / 2) * h 0 := by
  intro t
  obtain ⟨k, b, hkb, hcard, hh⟩ := drop_step_count hq hstep t
  have hk : (t + 1) / 2 ≤ k := by have := hc t; omega
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 hk) h0)

/-! ### Restarts -/

/-- **Restart-product bound.** Let `c ≥ 0`. Suppose that from every `t ≥ S` the next value
satisfies `a (t + 1) ≤ B t` (a restart) or `a (t + 1) ≤ c t * a t` (a contraction). Then every
`t ≥ S` has an index `R` with `S ≤ R ≤ t` and `a t ≤ T R * ∏ i ∈ [R, t), c i`, where `T S = a S`
and `T R = B (R - 1)` for `R > S`: the value after the last restart, contracted since. -/
theorem restart_product {a B c : ℕ → ℝ} {S : ℕ} (hc : ∀ i, 0 ≤ c i)
    (hstep : ∀ t, S ≤ t → a (t + 1) ≤ B t ∨ a (t + 1) ≤ c t * a t) :
    ∀ t, S ≤ t → ∃ R, S ≤ R ∧ R ≤ t ∧
      a t ≤ (if R = S then a S else B (R - 1)) * ∏ i ∈ Finset.Ico R t, c i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨S, le_rfl, le_rfl, by simp⟩
  | succ t ht ih =>
    obtain ⟨R, hSR, hRt, hR⟩ := ih
    rcases hstep t ht with hsmall | hbig
    · refine ⟨t + 1, by omega, le_rfl, ?_⟩
      rw [Finset.Ico_self, Finset.prod_empty, mul_one, ite_eq_right (by omega), Nat.add_sub_cancel]
      exact hsmall
    · refine ⟨R, hSR, by omega, ?_⟩
      rw [Finset.prod_Ico_succ_top hRt]
      calc a (t + 1) ≤ c t * a t := hbig
        _ ≤ c t * ((if R = S then a S else B (R - 1)) * ∏ i ∈ Finset.Ico R t, c i) :=
            mul_le_mul_of_nonneg_left hR (hc t)
        _ = (if R = S then a S else B (R - 1)) * ((∏ i ∈ Finset.Ico R t, c i) * c t) := by ring

/-! ### Geometric contraction -/

/-- **Geometric contraction.** If `h (t + 1) ≤ q h t` for all `t ≥ S`, with `q ≥ 0`, then
`h t ≤ q ^ (t - S) h S` for all `t ≥ S`. -/
theorem geometric_of_contraction {h : ℕ → ℝ} {q : ℝ} {S : ℕ} (hq : 0 ≤ q)
    (hstep : ∀ t, S ≤ t → h (t + 1) ≤ q * h t) : ∀ t, S ≤ t → h t ≤ q ^ (t - S) * h S := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [show t + 1 - S = (t - S) + 1 by omega, pow_succ]
    calc h (t + 1) ≤ q * h t := hstep t ht
      _ ≤ q * (q ^ (t - S) * h S) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (t - S) * q * h S := by ring

/-- Geometric contraction by the factor `e^{-γ}`: if `W (k + 1) ≤ e^{-γ} W k` for all `k`, then
`W (k + j) ≤ e^{-γ j} W k`. -/
theorem geometric_exp {W : ℕ → ℝ} {γ : ℝ} (hstep : ∀ k, W (k + 1) ≤ Real.exp (-γ) * W k)
    (k j : ℕ) : W (k + j) ≤ Real.exp (-(γ * j)) * W k := by
  have h := geometric_of_contraction (h := W) (S := k) (Real.exp_pos (-γ)).le
    (fun t _ => hstep t) (k + j) (Nat.le_add_right k j)
  rwa [Nat.add_sub_cancel_left, ← Real.exp_nat_mul, mul_neg, mul_comm (j : ℝ) γ] at h

/-- Telescoping the per-run bounds of scheduled restarts: if `W_{k+1} ≤ e^{-γ} W_k` and the total
count `T` is at most `K ∑_{k<R} W_k^{-a}`, then
`W_R ≤ W₀/(1 + T₊ (e^{γa} - 1)/(K W₀^{-a}))^{1/a}`. -/
theorem rate_of_telescope {W : ℕ → ℝ} {γ a K T : ℝ} (R : ℕ) (hγ : 0 < γ) (ha : 0 < a)
    (hWnn : ∀ k, 0 ≤ W k) (hWstep : ∀ k, W (k + 1) ≤ Real.exp (-γ) * W k) (hK0 : 0 ≤ K)
    (hK : 0 < W 0 → 0 < K) (hT : T ≤ K * ∑ k ∈ Finset.range R, W k ^ (-a)) :
    W R ≤ W 0 / (1 + max 0 T * ((Real.exp (γ * a) - 1) / (K * W 0 ^ (-a)))) ^ (1 / a) := by
  set ρ := Real.exp (γ * a) with hρdef
  have hρ1 : 1 < ρ := Real.one_lt_exp_iff.mpr (mul_pos hγ ha)
  have hT0 : 0 ≤ max 0 T := le_max_left _ _
  have hC0 : 0 ≤ (ρ - 1) / (K * W 0 ^ (-a)) :=
    div_nonneg (by linarith) (mul_nonneg hK0 (Real.rpow_nonneg (hWnn 0) _))
  have hbase : 1 ≤ 1 + max 0 T * ((ρ - 1) / (K * W 0 ^ (-a))) := by
    have := mul_nonneg hT0 hC0
    linarith
  have hchain : ∀ k j : ℕ, W (k + j) ≤ Real.exp (-(γ * j)) * W k := geometric_exp hWstep
  rcases eq_or_lt_of_le (hWnn R) with hR0 | hRpos
  · rw [← hR0]
    exact div_nonneg (hWnn 0) (Real.rpow_nonneg (by linarith) _)
  have hWpos : ∀ k ≤ R, 0 < W k := by
    intro k hk
    have := hchain k (R - k)
    rw [Nat.add_sub_cancel' hk] at this
    by_contra hneg
    push Not at hneg
    have : Real.exp (-(γ * ↑(R - k))) * W k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
    linarith
  have hgrow : ∀ k < R, ρ * W k ^ (-a) ≤ W (k + 1) ^ (-a) := by
    intro k hk
    have h1 : (Real.exp (-γ) * W k) ^ (-a) ≤ W (k + 1) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (hWpos (k + 1) hk) (hWstep k) (by linarith)
    rw [Real.mul_rpow (Real.exp_pos _).le (hWnn k), ← Real.exp_mul] at h1
    have e : -γ * -a = γ * a := by ring
    rwa [e] at h1
  have htel : ∀ R' ≤ R, (ρ - 1) * ∑ k ∈ Finset.range R', W k ^ (-a) ≤
      W R' ^ (-a) - W 0 ^ (-a) := by
    intro R' hR'
    induction R' with
    | zero => simp
    | succ R' ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 := ih (by omega)
      have h2 := hgrow R' (by omega)
      linarith
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range R, W k ^ (-a) :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hWnn k) _
  have hW0pos : 0 < W 0 := hWpos 0 (Nat.zero_le _)
  have hKpos : 0 < K := hK hW0pos
  have hu0 : 0 < W 0 ^ (-a) := Real.rpow_pos_of_pos hW0pos _
  have hkey : W 0 ^ (-a) * (1 + max 0 T * ((ρ - 1) / (K * W 0 ^ (-a)))) ≤ W R ^ (-a) := by
    have e : W 0 ^ (-a) * (1 + max 0 T * ((ρ - 1) / (K * W 0 ^ (-a)))) =
        W 0 ^ (-a) + (ρ - 1) * max 0 T / K := by
      field_simp
    rw [e]
    have h2 := htel R le_rfl
    have h3 : (ρ - 1) * max 0 T / K ≤ (ρ - 1) * ∑ k ∈ Finset.range R, W k ^ (-a) := by
      rw [div_le_iff₀ hKpos]
      have hTle : max 0 T ≤ K * ∑ k ∈ Finset.range R, W k ^ (-a) :=
        max_le (mul_nonneg hK0 hsum0) hT
      have := mul_le_mul_of_nonneg_left hTle (by linarith : (0 : ℝ) ≤ ρ - 1)
      linarith
    linarith
  have hne : -a ≠ 0 := by linarith
  have hneg : (-a)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
  have hlhs : 0 < W 0 ^ (-a) * (1 + max 0 T * ((ρ - 1) / (K * W 0 ^ (-a)))) :=
    mul_pos hu0 (by linarith)
  have hfin := Real.rpow_le_rpow_of_nonpos hlhs hkey hneg
  rw [Real.rpow_rpow_inv (hWnn R) hne, Real.mul_rpow hu0.le (by linarith),
    Real.rpow_rpow_inv (hWnn 0) hne] at hfin
  have e2 : (-a)⁻¹ = -(1 / a) := by rw [inv_neg, one_div]
  rw [e2, Real.rpow_neg (by linarith), ← div_eq_mul_inv] at hfin
  exact hfin

/-! ### The open-loop recursion -/

/-- **The open-loop recursion**, up to a horizon. If
`h (t + 1) ≤ (1 - a/(t + ℓ)) h t + B/(t + ℓ)²` for `S ≤ t < T`, with `1 < a ≤ S + ℓ`, and
`h S ≤ M/(S + ℓ)` for some `M ≥ 0` with `B ≤ (a - 1) M`, then `h t ≤ M/(t + ℓ)` for
`S ≤ t ≤ T`. The step sizes `η_t = ℓ/(t + ℓ)` with a recursion
`h_{t+1} ≤ (1 - η_t) h_t + η_t² K/2` are the case `a = ℓ`, `B = ℓ² K/2`. -/
theorem rate_of_openLoop_recursion_upTo {h : ℕ → ℝ} {a ℓ B M : ℝ} {S T : ℕ} (ha : 1 < a)
    (haℓ : a ≤ S + ℓ) (hM : 0 ≤ M) (hBM : B ≤ (a - 1) * M) (hbase : h S ≤ M / (S + ℓ))
    (hrec : ∀ t, S ≤ t → t < T → h (t + 1) ≤ (1 - a / (t + ℓ)) * h t + B / (t + ℓ) ^ 2) :
    ∀ t, S ≤ t → t ≤ T → h t ≤ M / (t + ℓ) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; exact hbase
  | succ t ht ih =>
    intro htT
    have ih' := ih (by omega)
    have h1 := hrec t ht (by omega)
    have hSt : (S : ℝ) ≤ t := by exact_mod_cast ht
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t + ℓ := ⟨_, rfl⟩
    have hsa : a ≤ s := by rw [hs]; linarith
    have hs0 : 0 < s := by linarith
    rw [← hs] at h1 ih'
    have hc : 0 ≤ 1 - a / s := by rw [sub_nonneg, div_le_one hs0]; exact hsa
    have h2 := mul_le_mul_of_nonneg_left ih' hc
    have hcast : ((t + 1 : ℕ) : ℝ) + ℓ = s + 1 := by push_cast; rw [hs]; ring
    rw [hcast]
    have key : (1 - a / s) * (M / s) + B / s ^ 2 ≤ M / (s + 1) := by
      have e : (1 - a / s) * (M / s) + B / s ^ 2 = ((s - a) * M + B) / s ^ 2 := by
        field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hBM (by linarith : (0 : ℝ) ≤ s + 1)]
    linarith

/-- **The open-loop recursion.** If `h (t + 1) ≤ (1 - a/(t + ℓ)) h t + B/(t + ℓ)²` for `t ≥ S`,
with `1 < a ≤ S + ℓ`, and `h S ≤ M/(S + ℓ)` for some `M ≥ 0` with `B ≤ (a - 1) M`, then
`h t ≤ M/(t + ℓ)` for all `t ≥ S`. -/
theorem rate_of_openLoop_recursion {h : ℕ → ℝ} {a ℓ B M : ℝ} {S : ℕ} (ha : 1 < a)
    (haℓ : a ≤ S + ℓ) (hM : 0 ≤ M) (hBM : B ≤ (a - 1) * M) (hbase : h S ≤ M / (S + ℓ))
    (hrec : ∀ t, S ≤ t → h (t + 1) ≤ (1 - a / (t + ℓ)) * h t + B / (t + ℓ) ^ 2) :
    ∀ t, S ≤ t → h t ≤ M / (t + ℓ) := fun t ht =>
  rate_of_openLoop_recursion_upTo (T := t) ha haℓ hM hBM hbase (fun s hs _ => hrec s hs) t ht
    le_rfl

/-! ### The gap along the open-loop recursion -/

/-- The final inequality: `4N²(1/a + 1/(a-1) - 1/N) ≤ 27 m` for `N = t + 2 ≥ 3`, `a = ⌊N/2⌋ + 2`,
`m = N - a + 1`, written with `k₀ = ⌊N/2⌋`. -/
theorem gap_rate_key (t : ℕ) (ht : 1 ≤ t) :
    4 * ((t : ℝ) + 2) ^ 2 * (1 / (((t + 2) / 2 : ℕ) + 2 : ℝ) + 1 / (((t + 2) / 2 : ℕ) + 1 : ℝ) -
      1 / ((t : ℝ) + 2)) ≤ 27 * ((t : ℝ) + 1 - ((t + 2) / 2 : ℕ)) := by
  rcases Nat.even_or_odd t with ⟨n, hn⟩ | ⟨n, hn⟩
  · -- t = 2n, N = 2n + 2, k₀ = n + 1
    subst hn
    have hk : ((n + n + 2) / 2 : ℕ) = n + 1 := by omega
    rw [hk]; push_cast
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_sub_div _ _ (by positivity) (by positivity)]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hn1, sq_nonneg (n : ℝ),
      mul_pos (by linarith : (0 : ℝ) < n) (by linarith : (0 : ℝ) < n)]
  · -- t = 2n + 1, N = 2n + 3, k₀ = n + 1
    subst hn
    have hk : ((2 * n + 1 + 2) / 2 : ℕ) = n + 1 := by omega
    rw [hk]; push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_sub_div _ _ (by positivity) (by positivity)]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hn0, sq_nonneg (n : ℝ), mul_nonneg hn0 hn0, mul_nonneg (mul_nonneg hn0 hn0) hn0]

/-- The gap bound for real sequences: if `γ_k g_k ≤ h_k - h_{k+1} + γ_k² K/2` with `γ_k = 2/(k+2)`,
`0 ≤ h_k`, and `h_k ≤ 2K/(k+2)` for `k ≥ 1`, then for `t ≥ 1` some `g_τ` with `1 ≤ τ ≤ t` is at
most `27/4 · K/(t+2)`. -/
theorem gap_rate_abstract_pos {g h : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ k : ℕ, 2 / ((k : ℝ) + 2) * g k ≤ h k - h (k + 1) + (2 / ((k : ℝ) + 2)) ^ 2 * K / 2)
    (hB : ∀ k : ℕ, 1 ≤ k → h k ≤ 2 * K / ((k : ℝ) + 2)) (hC : ∀ k, 0 ≤ h k)
    (t : ℕ) (ht : 1 ≤ t) : ∃ τ, 1 ≤ τ ∧ τ ≤ t ∧ g τ ≤ 27 / 4 * K / ((t : ℝ) + 2) := by
  set k0 := (t + 2) / 2 with hk0
  have hk01 : 1 ≤ k0 := by omega
  have hk0t : k0 ≤ t := by omega
  obtain ⟨τ, hτ, hmin⟩ := Finset.exists_min_image (Finset.Icc k0 t) g
    ⟨k0, Finset.mem_Icc.mpr ⟨le_rfl, hk0t⟩⟩
  refine ⟨τ, hk01.trans (Finset.mem_Icc.mp hτ).1, (Finset.mem_Icc.mp hτ).2, ?_⟩
  have hN : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  rcases le_or_gt (g τ) 0 with hneg | hpos
  · exact hneg.trans (by positivity)
  -- telescoping the per-step inequality
  have hsum : ∀ n, k0 ≤ n → ∑ k ∈ Finset.Ico k0 n, 2 / ((k : ℝ) + 2) * g k ≤
      h k0 - h n + K / 2 * ∑ k ∈ Finset.Ico k0 n, (2 / ((k : ℝ) + 2)) ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn]
      have := hA n
      linarith
  -- `Σ 1/(k+2)² ≤ 1/(k₀+1) - 1/(n+1)`
  have hsq : ∀ n, k0 ≤ n → ∑ k ∈ Finset.Ico k0 n, (2 / ((k : ℝ) + 2)) ^ 2 ≤
      4 * (1 / ((k0 : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have e1 : (2 / ((n : ℝ) + 2)) ^ 2 = 4 / (((n : ℝ) + 2) ^ 2) := by rw [div_pow]; norm_num
      have e2 : 4 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1)) =
          4 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp; ring
      have hstep : (2 / ((n : ℝ) + 2)) ^ 2 ≤ 4 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1)) := by
        rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      push_cast
      linarith
  have hS := hsum (t + 1) (by omega)
  have hQ := hsq (t + 1) (by omega)
  -- the lower bound by the minimum
  have hlow : g τ * (((t + 1 - k0 : ℕ) : ℝ) * (2 / ((t : ℝ) + 2))) ≤
      ∑ k ∈ Finset.Ico k0 (t + 1), 2 / ((k : ℝ) + 2) * g k := by
    have hcard := Finset.card_nsmul_le_sum (Finset.Ico k0 (t + 1))
      (fun k => 2 / ((k : ℝ) + 2) * g k) (2 / ((t : ℝ) + 2) * g τ) (fun k hk => by
        have hk' := Finset.mem_Ico.mp hk
        have hkt : (k : ℝ) ≤ t := by exact_mod_cast Nat.lt_succ_iff.mp hk'.2
        have hγk : 2 / ((t : ℝ) + 2) ≤ 2 / ((k : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have hgk : g τ ≤ g k := hmin k (Finset.mem_Icc.mpr ⟨hk'.1, Nat.lt_succ_iff.mp hk'.2⟩)
        nlinarith [mul_le_mul hγk hgk hpos.le (by positivity)])
    rw [Nat.card_Ico, nsmul_eq_mul] at hcard
    nlinarith [hcard]
  have hB0 := hB k0 hk01
  have hCt := hC (t + 1)
  have hkey := gap_rate_key t ht
  rw [← hk0] at hkey
  have hm : ((t + 1 - k0 : ℕ) : ℝ) = (t : ℝ) + 1 - k0 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hm] at hlow
  have hmpos : (0 : ℝ) < (t : ℝ) + 1 - k0 := by
    have : (k0 : ℝ) ≤ t := by exact_mod_cast hk0t
    linarith
  -- `g τ · m · 2/N ≤ 2K(1/a + 1/(a-1) - 1/N)` and `4N²(…) ≤ 27 m`
  push_cast at hQ
  have hupper : g τ * (((t : ℝ) + 1 - k0) * (2 / ((t : ℝ) + 2))) ≤
      2 * K * (1 / ((k0 : ℝ) + 2) + 1 / ((k0 : ℝ) + 1) - 1 / ((t : ℝ) + 2)) := by
    have : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
    rw [this] at hQ
    have hKQ := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ K / 2)
    have e : 2 * K * (1 / ((k0 : ℝ) + 2) + 1 / ((k0 : ℝ) + 1) - 1 / ((t : ℝ) + 2)) =
        2 * K / ((k0 : ℝ) + 2) + K / 2 * (4 * (1 / ((k0 : ℝ) + 1) - 1 / ((t : ℝ) + 2))) := by ring
    rw [e]
    linarith [hS, hKQ, hB0, hCt, hlow]
  set Q := 1 / ((k0 : ℝ) + 2) + 1 / ((k0 : ℝ) + 1) - 1 / ((t : ℝ) + 2) with hQdef
  set m := (t : ℝ) + 1 - k0 with hmdef
  set N := (t : ℝ) + 2 with hNdef
  have h1 : g τ * m * 2 ≤ 2 * K * Q * N := by
    have := mul_le_mul_of_nonneg_right hupper hN.le
    rw [show g τ * (m * (2 / N)) * N = g τ * m * 2 by field_simp] at this
    linarith
  have h2 : g τ * m * (4 * N) ≤ 27 * K * m := by
    have := mul_le_mul_of_nonneg_left hkey hK
    nlinarith [h1, hN, hK]
  rw [show 27 / 4 * K / N = 27 * K * m / (4 * N * m) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h2]

/-- The gap bound for real sequences, as `gap_rate_abstract_pos` without the lower bound on `τ`. -/
theorem gap_rate_abstract {g h : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ k : ℕ, 2 / ((k : ℝ) + 2) * g k ≤ h k - h (k + 1) + (2 / ((k : ℝ) + 2)) ^ 2 * K / 2)
    (hB : ∀ k : ℕ, 1 ≤ k → h k ≤ 2 * K / ((k : ℝ) + 2)) (hC : ∀ k, 0 ≤ h k)
    (t : ℕ) (ht : 1 ≤ t) : ∃ τ ≤ t, g τ ≤ 27 / 4 * K / ((t : ℝ) + 2) := by
  obtain ⟨τ, -, hτ, hg⟩ := gap_rate_abstract_pos hK hA hB hC t ht
  exact ⟨τ, hτ, hg⟩

end Lemmata.FrankWolfe

module

public import Lemmata.GreedySharp.Recursion

@[expose] public section

/-!
# The greedy algorithm under sharpness (Theorems 1 and 3, Corollary 1, Lemmas 1 and 2)

Submodularity bounds the gain of adding a set `D` disjoint from `S` by the sum of the marginal
values of its elements, so `∑_{e ∈ S⋆ \ S} f_S(e) ≥ f(S ∪ S⋆) - f(S) ≥ f(S⋆) - f(S)`. The greedy
step gains at least the largest marginal value over `S⋆ \ S_i`, which submodular sharpness bounds
below by `(f(S⋆) - f(S_i))^{1-θ} f(S⋆)^θ/(kc)`; the sharpness recursion then gives Theorem 3.
Monotonic sharpness bounds the number `|S⋆ \ S|` of terms of the sum, so the average marginal value
is large (Lemma 2), and Theorem 1 follows from Theorem 3. With `θ = 0` and `c = 1` the recursion is
the classical `f(S⋆) - f(S_{i+1}) ≤ (1 - 1/k)(f(S⋆) - f(S_i))`, which gives `1 - 1/e`.
-/

namespace Lemmata.GreedySharp

universe u

section Facts

variable {α : Type*} [DecidableEq α] {f : Finset α → ℝ}

/-- The gain of adding a disjoint set is at most the sum of the marginal values. -/
theorem sum_marginal_ge (hsub : IsSubmodular f) (S : Finset α) :
    ∀ D : Finset α, Disjoint S D → f (S ∪ D) - f S ≤ ∑ e ∈ D, marginal f S e := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert e D he ih =>
    intro hdisj
    have hdisj' : Disjoint S D := hdisj.mono_right (Finset.subset_insert _ _)
    have heS : e ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self _ _)
    have h1 := ih hdisj'
    have h2 := hsub S (S ∪ D) Finset.subset_union_left e (by
      rw [Finset.mem_union]; push Not; exact ⟨heS, he⟩)
    rw [Finset.sum_insert he]
    have e1 : S ∪ insert e D = insert e (S ∪ D) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [e1]
    have h2' : f (insert e (S ∪ D)) - f (S ∪ D) ≤ marginal f S e := h2
    linarith

theorem gain_ge (hmono : Monotone f) (hsub : IsSubmodular f) (S Sstar : Finset α) :
    f Sstar - f S ≤ ∑ e ∈ Sstar \ S, marginal f S e := by
  have h1 := sum_marginal_ge hsub S (Sstar \ S) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_self_eq_union] at h1
  have h2 : f Sstar ≤ f (S ∪ Sstar) := hmono Finset.subset_union_right
  linarith

theorem marginal_nonneg (hmono : Monotone f) (S : Finset α) (e : α) : 0 ≤ marginal f S e := by
  unfold marginal
  have := hmono (Finset.subset_insert e S)
  linarith

variable {V : Finset α} {k : ℕ} {S : ℕ → Finset α}

theorem greedy_facts (hrun : IsGreedyRun V f k S) :
    ∀ i ≤ k, S i ⊆ V ∧ (S i).card = i := by
  intro i
  induction i with
  | zero => intro _; rw [hrun.1]; simp
  | succ i ih =>
    intro hi
    obtain ⟨hV, hc⟩ := ih (by omega)
    obtain ⟨e, he, hS, -⟩ := hrun.2 i (by omega)
    rw [Finset.mem_sdiff] at he
    rw [hS]
    exact ⟨Finset.insert_subset he.1 hV, by rw [Finset.card_insert_of_notMem he.2, hc]⟩

theorem greedy_gain (hrun : IsGreedyRun V f k S) {i : ℕ} (hi : i < k) {e' : α}
    (he' : e' ∈ V \ S i) : marginal f (S i) e' ≤ f (S (i + 1)) - f (S i) := by
  obtain ⟨e, -, hS, hmax⟩ := hrun.2 i hi
  have := hmax e' he'
  rw [hS]
  exact this

theorem greedy_mono (hmono : Monotone f) (hrun : IsGreedyRun V f k S) {i : ℕ} (hi : i < k) :
    f (S i) ≤ f (S (i + 1)) := by
  obtain ⟨e, -, hS, -⟩ := hrun.2 i hi
  rw [hS]
  exact hmono (Finset.subset_insert _ _)

end Facts

section Lemma2

variable {α : Type*} [DecidableEq α] {V : Finset α} {f : Finset α → ℝ} {k : ℕ}
  {Sstar : Finset α}

omit [DecidableEq α] in
theorem fstar_pos (hmono : Monotone f) (h0 : 0 ≤ f ∅) {S : Finset α} (hlt : f S < f Sstar) :
    0 < f Sstar := by
  have := hmono (Finset.empty_subset S)
  linarith

theorem sdiff_nonempty (hmono : Monotone f) {S : Finset α} (hlt : f S < f Sstar) :
    (Sstar \ S).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  have := hmono h
  linarith

/-- Lemma 2 (1): the inequality of Definition 3 with `c = 1` and `θ = 0`. -/
theorem classic_sharp (hmono : Monotone f) (hsub : IsSubmodular f) (hk : 1 ≤ k)
    (hopt : IsOptimal V f k Sstar) {S : Finset α} (hlt : f S < f Sstar) :
    ∃ e ∈ Sstar \ S, (f Sstar - f S) / k ≤ marginal f S e := by
  have hne := sdiff_nonempty hmono hlt
  have hg := gain_ge hmono hsub S Sstar
  have hcard : ((Sstar \ S).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hopt.2.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply Finset.exists_le_of_sum_le hne
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((Sstar \ S).card : ℝ) * ((f Sstar - f S) / k) ≤ f Sstar - f S := by
    rw [mul_div_assoc', div_le_iff₀ hk']
    have : 0 ≤ f Sstar - f S := by linarith
    nlinarith
  linarith

/-- The core of Lemma 2 (3) at one set `S`: the inequality of monotonic sharpness at `S` gives
an element of `S⋆ \ S` with the bound of submodular sharpness at `S`. -/
theorem mono_to_sub_at (hmono : Monotone f) (hsub : IsSubmodular f) (h0 : 0 ≤ f ∅)
    (hk : 1 ≤ k) {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {S : Finset α}
    (hlt : f S < f Sstar)
    (hs0 : ((Sstar \ S).card / (k * c) : ℝ) ^ (1 / θ) * f Sstar ≤
      ∑ e ∈ Sstar \ S, marginal f S e) :
    ∃ e ∈ Sstar \ S, (f Sstar - f S) ^ (1 - θ) * f Sstar ^ θ / (k * c) ≤ marginal f S e := by
  have hne := sdiff_nonempty hmono hlt
  have hf := fstar_pos hmono h0 hlt
  set D := Sstar \ S with hD
  set sg := ∑ e ∈ D, marginal f S e with hsg
  have hg : f Sstar - f S ≤ sg := gain_ge hmono hsub S Sstar
  have hsg0 : 0 < sg := by linarith
  have hm1' : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  set m : ℝ := (D.card : ℝ) with hm
  have hm1 : 1 ≤ m := hm1'
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkc : 0 < (k : ℝ) * c := mul_pos hk' hc
  -- `m ≤ kc (Σ/f⋆)^θ`
  have hs := hs0
  have hm_le : m / (k * c) ≤ (sg / f Sstar) ^ θ := by
    have h1 : (m / (k * c)) ^ (1 / θ) ≤ sg / f Sstar := by
      rw [le_div_iff₀ hf]; exact hs
    have hm0 : 0 ≤ m / (k * c) := div_nonneg (by linarith) hkc.le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) h1 hθ0.le
    rwa [← Real.rpow_mul hm0, one_div_mul_cancel hθ0.ne', Real.rpow_one] at h2
  -- the average marginal value
  have havg : sg ^ (1 - θ) * f Sstar ^ θ / (k * c) ≤ sg / m := by
    rw [div_le_div_iff₀ hkc (by linarith)]
    have e1 : sg ^ (1 - θ) * f Sstar ^ θ * m ≤ sg ^ (1 - θ) * f Sstar ^ θ * ((k * c) *
        (sg / f Sstar) ^ θ) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (Real.rpow_nonneg hsg0.le _) (Real.rpow_nonneg hf.le _))
      rw [div_le_iff₀ hkc] at hm_le
      linarith
    have e2 : sg ^ (1 - θ) * f Sstar ^ θ * ((k * c) * (sg / f Sstar) ^ θ) = sg * (k * c) := by
      rw [Real.div_rpow hsg0.le hf.le]
      have h3 : sg ^ (1 - θ) * sg ^ θ = sg := by
        rw [← Real.rpow_add hsg0, show 1 - θ + θ = 1 by ring, Real.rpow_one]
      have h4 : f Sstar ^ θ ≠ 0 := (Real.rpow_pos_of_pos hf θ).ne'
      calc sg ^ (1 - θ) * f Sstar ^ θ * ((k * c) * (sg ^ θ / f Sstar ^ θ))
          = (sg ^ (1 - θ) * sg ^ θ) * (k * c) * (f Sstar ^ θ / f Sstar ^ θ) := by ring
        _ = sg * (k * c) := by rw [h3, div_self h4, mul_one]
    linarith
  have hmon : (f Sstar - f S) ^ (1 - θ) ≤ sg ^ (1 - θ) :=
    Real.rpow_le_rpow (by linarith) hg (by linarith)
  have hbound : (f Sstar - f S) ^ (1 - θ) * f Sstar ^ θ / (k * c) ≤ sg / m := by
    refine le_trans ?_ havg
    apply div_le_div_of_nonneg_right _ hkc.le
    exact mul_le_mul_of_nonneg_right hmon (Real.rpow_nonneg hf.le _)
  -- some element has at least the average marginal value
  obtain ⟨e, he, hle⟩ := Finset.exists_le_of_sum_le hne (f := fun _ => sg / m)
    (g := fun e => marginal f S e) (by
      rw [Finset.sum_const, nsmul_eq_mul, ← hm]
      field_simp
      rfl)
  exact ⟨e, he, hbound.trans hle⟩

/-- Lemma 2 (3): monotonic sharpness implies submodular sharpness. -/
theorem monotonic_to_submodular (hmono : Monotone f) (hsub : IsSubmodular f) (h0 : 0 ≤ f ∅)
    (hk : 1 ≤ k) {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hsharp : IsMonotonicSharp V f k c θ Sstar) :
    IsSubmodularSharp V f k c θ Sstar := fun S hSV hSk hlt =>
  mono_to_sub_at hmono hsub h0 hk hc hθ0 hθ1 hlt (hsharp S hSV hSk)

/-- Lemmas 1 and 2 (2): monotonicity of sharpness in the parameters. -/
theorem sharp_monotone (hmono : Monotone f) (h0 : 0 ≤ f ∅) (hopt : IsOptimal V f k Sstar)
    {c θ c' θ' : ℝ} (hc : 1 ≤ c) (hcc : c ≤ c') (hθ' : 0 < θ') (hθθ : θ' ≤ θ) (hθ1 : θ ≤ 1) :
    (IsMonotonicSharp V f k c θ Sstar → IsMonotonicSharp V f k c' θ' Sstar) ∧
      (IsSubmodularSharp V f k c θ Sstar → IsSubmodularSharp V f k c' θ' Sstar) := by
  have hθ : 0 < θ := hθ'.trans_le hθθ
  have hfs : 0 ≤ f Sstar := (h0.trans (hmono (Finset.empty_subset _)))
  constructor
  · intro h S hSV hSk
    refine le_trans ?_ (h S hSV hSk)
    apply mul_le_mul_of_nonneg_right _ hfs
    have hmk' : (((Sstar \ S).card : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hopt.2.1
    set m : ℝ := ((Sstar \ S).card : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hc0 : 0 < c := by linarith
    have hc0' : 0 < c' := by linarith
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [CharP.cast_eq_zero, zero_mul, div_zero]
      rw [Real.zero_rpow (one_div_pos.mpr hθ').ne', Real.zero_rpow (one_div_pos.mpr hθ).ne']
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkc : 0 < (k : ℝ) * c := mul_pos hk' hc0
    have hkc' : 0 < (k : ℝ) * c' := mul_pos hk' hc0'
    have hb1 : m / (k * c) ≤ 1 := by
      rw [div_le_one hkc]; nlinarith
    have hb' : m / (k * c') ≤ m / (k * c) :=
      div_le_div_of_nonneg_left hm0 hkc (mul_le_mul_of_nonneg_left hcc hk'.le)
    calc (m / (k * c')) ^ (1 / θ') ≤ (m / (k * c)) ^ (1 / θ') :=
          Real.rpow_le_rpow (div_nonneg hm0 hkc'.le) hb' (one_div_pos.mpr hθ').le
      _ ≤ (m / (k * c)) ^ (1 / θ) :=
          Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hm0 hkc.le) hb1
            (one_div_pos.mpr hθ).le (one_div_le_one_div_of_le hθ' hθθ)
  · intro h S hSV hSk hlt
    obtain ⟨e, he, hle⟩ := h S hSV hSk hlt
    refine ⟨e, he, le_trans ?_ hle⟩
    have hf := fstar_pos hmono h0 hlt
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    -- `(f⋆ - f)^{1-θ} f⋆^θ = f⋆ r^{1-θ}` with `r = (f⋆ - f)/f⋆ ≤ 1`
    set r := (f Sstar - f S) / f Sstar with hr
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hf.le
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_one hf]
      have := hmono (Finset.empty_subset S)
      linarith
    have hform : ∀ t : ℝ, (f Sstar - f S) ^ (1 - t) * f Sstar ^ t = f Sstar * r ^ (1 - t) := by
      intro t
      have hpow : f Sstar ^ t = f Sstar / f Sstar ^ (1 - t) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hf _).ne', ← Real.rpow_add hf,
          show t + (1 - t) = 1 by ring, Real.rpow_one]
      rw [hr, Real.div_rpow (by linarith) hf.le, hpow]
      ring
    rw [hform, hform]
    have h1 : r ^ (1 - θ') ≤ r ^ (1 - θ) :=
      Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 (by linarith) (by linarith)
    have h2 : f Sstar * r ^ (1 - θ') ≤ f Sstar * r ^ (1 - θ) :=
      mul_le_mul_of_nonneg_left h1 hf.le
    have hc0 : 0 < c := by linarith
    calc f Sstar * r ^ (1 - θ') / (k * c') ≤ f Sstar * r ^ (1 - θ) / (k * c') :=
          div_le_div_of_nonneg_right h2 (mul_nonneg hk'.le (by linarith))
      _ ≤ f Sstar * r ^ (1 - θ) / (k * c) :=
          div_le_div_of_nonneg_left (mul_nonneg hf.le (Real.rpow_nonneg hr0 _))
            (mul_pos hk' hc0) (mul_le_mul_of_nonneg_left hcc hk'.le)

end Lemma2

section Theorems

variable {α : Type*} [DecidableEq α] {V : Finset α} {f : Finset α → ℝ} {k : ℕ} {c θ : ℝ}
  {Sstar : Finset α} {S : ℕ → Finset α}

/-- Theorem 3. -/
theorem submodular_sharp_greedy_aux (hmono : Monotone f) (h0 : 0 ≤ f ∅) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hsharp : IsSubmodularSharp V f k c θ Sstar)
    (hrun : IsGreedyRun V f k S) (hSV : Sstar ⊆ V) :
    (1 - (1 - θ / c) ^ (1 / θ)) * f Sstar ≤ f (S k) := by
  have hfs : 0 ≤ f Sstar := h0.trans (hmono (Finset.empty_subset _))
  have hx0 : 0 ≤ f (S 0) := by rw [hrun.1]; exact h0
  have hfacts := greedy_facts hrun
  have hrec := sharp_recursion hk hc hθ0 hθ1 hfs (x := fun i => f (S i)) hx0
    (fun i hi => greedy_mono hmono hrun hi) (fun i hi hlt => by
      obtain ⟨hV, hcard⟩ := hfacts i hi.le
      obtain ⟨e, he, hle⟩ := hsharp (S i) hV (by rw [hcard]; exact hi.le) hlt
      rw [Finset.mem_sdiff] at he
      have hg := greedy_gain hrun hi (Finset.mem_sdiff.mpr ⟨hSV he.1, he.2⟩)
      have e1 : (k : ℝ) * c = c * k := mul_comm _ _
      linarith) k le_rfl
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (k : ℝ) ≠ 0 := by linarith
  have hc' : c ≠ 0 := by linarith
  have e : bSeq (f Sstar) c θ k k = (1 - (1 - θ / c) ^ (1 / θ)) * f Sstar := by
    unfold bSeq
    rw [show θ * (k : ℝ) / (c * k) = θ / c by field_simp]
    ring
  rw [← e]
  exact hrec

/-- Theorem 1. -/
theorem monotonic_sharp_greedy_aux (hmono : Monotone f) (hsub : IsSubmodular f) (h0 : 0 ≤ f ∅)
    (hk : 1 ≤ k) (hc : 1 ≤ c) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hopt : IsOptimal V f k Sstar)
    (hsharp : IsMonotonicSharp V f k c θ Sstar) (hrun : IsGreedyRun V f k S) :
    (1 - (1 - θ / c) ^ (1 / θ)) * f Sstar ≤ f (S k) :=
  submodular_sharp_greedy_aux hmono h0 hk hc hθ0 hθ1
    (monotonic_to_submodular hmono hsub h0 hk (by linarith) hθ0 hθ1 hsharp) hrun hopt.1

/-- Corollary 1. -/
theorem greedy_classic_aux (hmono : Monotone f) (hsub : IsSubmodular f) (h0 : 0 ≤ f ∅)
    (hk : 1 ≤ k) (hopt : IsOptimal V f k Sstar) (hrun : IsGreedyRun V f k S) :
    (1 - Real.exp (-1)) * f Sstar ≤ f (S k) := by
  have hfs : 0 ≤ f Sstar := h0.trans (hmono (Finset.empty_subset _))
  have hfacts := greedy_facts hrun
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set q : ℝ := 1 - 1 / k with hq
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one (by linarith)]; exact hk'
  -- `f⋆ - f(S_i) ≤ q^i f⋆`
  have key : ∀ i ≤ k, f Sstar - f (S i) ≤ q ^ i * f Sstar := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hrun.1, pow_zero, one_mul]
      linarith
    | succ i ih =>
      intro hi
      have hik : i < k := by omega
      have ih' := ih hik.le
      have hm := greedy_mono hmono hrun hik
      rcases le_or_gt (f Sstar) (f (S i)) with hle | hlt
      · have : 0 ≤ q ^ (i + 1) * f Sstar := mul_nonneg (pow_nonneg hq0 _) hfs
        linarith
      · obtain ⟨hV, hcard⟩ := hfacts i hik.le
        obtain ⟨e, he, hle⟩ := classic_sharp hmono hsub hk hopt hlt
        rw [Finset.mem_sdiff] at he
        have hg := greedy_gain hrun hik (Finset.mem_sdiff.mpr ⟨hopt.1 he.1, he.2⟩)
        have h1 : f Sstar - f (S (i + 1)) ≤ q * (f Sstar - f (S i)) := by
          rw [hq]
          have : (f Sstar - f (S i)) / k ≤ f (S (i + 1)) - f (S i) := hle.trans hg
          have e1 : (1 - 1 / (k : ℝ)) * (f Sstar - f (S i)) =
              (f Sstar - f (S i)) - (f Sstar - f (S i)) / k := by ring
          linarith
        calc f Sstar - f (S (i + 1)) ≤ q * (f Sstar - f (S i)) := h1
          _ ≤ q * (q ^ i * f Sstar) := mul_le_mul_of_nonneg_left ih' hq0
          _ = q ^ (i + 1) * f Sstar := by ring
  have hqe : q ^ k ≤ Real.exp (-1) := by
    have h1 : q ≤ Real.exp (-1 / k) := by
      have := Real.add_one_le_exp (-1 / k)
      rw [hq]
      linarith [show -1 / (k : ℝ) + 1 = 1 - 1 / k by ring]
    calc q ^ k ≤ Real.exp (-1 / k) ^ k := pow_le_pow_left₀ hq0 h1 k
      _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have := key k le_rfl
  have : q ^ k * f Sstar ≤ Real.exp (-1) * f Sstar := mul_le_mul_of_nonneg_right hqe hfs
  linarith

end Theorems

namespace Proof

theorem monotonic_sharp_greedy : MonotonicSharpGreedy.{u} := by
  intro α _ V f k c θ Sstar S hmono hsub h0 hk hc hθ0 hθ1 hopt hsharp hrun
  exact monotonic_sharp_greedy_aux hmono hsub h0 hk hc hθ0 hθ1 hopt hsharp hrun

theorem submodular_sharp_greedy : SubmodularSharpGreedy.{u} := by
  intro α _ V f k c θ Sstar S hmono h0 hk hc hθ0 hθ1 hsharp hrun hSV
  exact submodular_sharp_greedy_aux hmono h0 hk hc hθ0 hθ1 hsharp hrun hSV

theorem greedy_classic : GreedyClassic.{u} := by
  intro α _ V f k Sstar S hmono hsub h0 hk hopt hrun
  exact greedy_classic_aux hmono hsub h0 hk hopt hrun

theorem submodular_sharp_facts : SubmodularSharpFacts.{u} := by
  intro α _ V f k Sstar hmono hsub h0 hk hopt
  exact ⟨fun S _ _ hlt => classic_sharp hmono hsub hk hopt hlt,
    fun c θ hc hθ0 hθ1 h => monotonic_to_submodular hmono hsub h0 hk hc hθ0 hθ1 h⟩

theorem sharpness_monotone : SharpnessMonotone.{u} := by
  intro α _ V f k Sstar c θ c' θ' hmono h0 hopt hc hcc hθ' hθθ hθ1
  exact sharp_monotone hmono h0 hopt hc hcc hθ' hθθ hθ1

end Proof

end Lemmata.GreedySharp

module

public import Lemmata.GreedySharp.Greedy

@[expose] public section

/-!
# Dynamic sharpness (Theorems 2 and 4, Observation 1)

With parameters `(c_j, θ_j)` that change from step to step, the comparison values are
`a(1 - G_j)` with `G_0 = 1` and `G_{j+1} = (G_j^{θ_j} - θ_j/(c_j k))^{1/θ_j}`. One step of
Bernoulli's inequality gives `G_{j+1} ≥ G_j - G_j^{1-θ_j}/(c_j k) ≥ G_j - 1/k`, so
`G_j ≥ 1 - j/k ≥ 1/k` for `j < k`. This keeps the recursion well defined and puts `a(1 - G_{j+1})`
below the point up to which the step map `h_j` increases, for every `k`. The rest is the argument of
Theorem 3, step by step.
-/

namespace Lemmata.GreedySharp

universe u

/-- Bernoulli's inequality for the exponent `1/θ ≥ 1`:
`(u - θ/(ck))^{1/θ} ≥ u^{1/θ} - u^{1/θ}/(u kc)`. -/
theorem bern_step {θ c u : ℝ} {k : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hu0 : 0 < u) (huδ : θ / (c * k) ≤ u) :
    u ^ (1 / θ) - u ^ (1 / θ) / u / (k * c) ≤ (u - θ / (c * k)) ^ (1 / θ) := by
  set δ := θ / (c * k) with hδ
  have hup : 0 < u ^ (1 / θ) := Real.rpow_pos_of_pos hu0 _
  have hB := one_add_mul_self_le_rpow_one_add (s := -(δ / u))
    (by have : δ / u ≤ 1 := by rw [div_le_one hu0]; exact huδ
        linarith) (p := 1 / θ) (by rw [le_div_iff₀ hθ0]; linarith)
  have e2 : (1 + -(δ / u)) = (u - δ) / u := by field_simp; ring
  rw [e2, Real.div_rpow (by linarith [huδ]) hu0.le, le_div_iff₀ hup] at hB
  have e4 : 1 / θ * (δ / u) * u ^ (1 / θ) = u ^ (1 / θ) / u / (k * c) := by
    rw [hδ]
    field_simp
  nlinarith [e4]

section DynG

variable {c θ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hc : ∀ j, 1 ≤ c j) (hθ0 : ∀ j, 0 < θ j)
  (hθ1 : ∀ j, θ j ≤ 1)
include hk hc hθ0 hθ1

omit hk hc hθ0 hθ1 in
theorem dynG_succ (j : ℕ) :
    dynG c θ k (j + 1) = (dynG c θ k j ^ θ j - θ j / (c j * k)) ^ (1 / θ j) := rfl

omit hθ0 hθ1 in
theorem kc_pos' (j : ℕ) : 0 < c j * (k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := hc j
  positivity

/-- `1 - j/k ≤ G_j ≤ 1` for `j ≤ k`. -/
theorem dynG_bounds : ∀ j ≤ k, 1 - (j : ℝ) / k ≤ dynG c θ k j ∧ dynG c θ k j ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  intro j
  induction j with
  | zero => intro _; simp [dynG]
  | succ j ih =>
    intro hj
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    rw [dynG_succ]
    set G := dynG c θ k j with hG
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hG1k : 1 / (k : ℝ) ≤ G := by
      have : 1 - (j : ℝ) / k ≥ 1 / k := by
        rw [ge_iff_le, div_le_iff₀ (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
        linarith
      linarith
    have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG1k
    set u := G ^ θ j with hu
    have hGu : G ≤ u := by
      have := Real.rpow_le_rpow_of_exponent_ge' hG0.le hhi (hθ0 j).le (hθ1 j)
      rwa [Real.rpow_one] at this
    have hu1 : u ≤ 1 := Real.rpow_le_one hG0.le hhi (hθ0 j).le
    have hkc := kc_pos' hk hc j
    have hδ : θ j / (c j * k) ≤ 1 / k := by
      rw [div_le_div_iff₀ hkc (by linarith)]
      nlinarith [hc j, hθ1 j]
    have hδu : θ j / (c j * k) ≤ u := hδ.trans (hG1k.trans hGu)
    have hu0 : 0 < u := lt_of_lt_of_le hG0 hGu
    have huG : u ^ (1 / θ j) = G := by
      rw [hu, ← Real.rpow_mul hG0.le, mul_one_div_cancel (hθ0 j).ne', Real.rpow_one]
    constructor
    · have hB := bern_step (hθ0 j) (hθ1 j) hu0 hδu
      rw [huG] at hB
      have h1 : G / u / (k * c j) ≤ 1 / k := by
        have hcj := hc j
        rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
        have hk0 : (0 : ℝ) ≤ k := by positivity
        have h2 : G * k ≤ u * k := mul_le_mul_of_nonneg_right hGu hk0
        have h3 : u * k * 1 ≤ u * k * c j :=
          mul_le_mul_of_nonneg_left hcj (mul_nonneg hu0.le hk0)
        nlinarith
      push_cast
      have e : 1 - ((j : ℝ) + 1) / k = 1 - (j : ℝ) / k - 1 / k := by ring
      linarith
    · have hδpos : 0 < θ j / (c j * k) := div_pos (hθ0 j) hkc
      calc (u - θ j / (c j * k)) ^ (1 / θ j) ≤ u ^ (1 / θ j) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (one_div_pos.mpr (hθ0 j)).le
        _ = G := huG
        _ ≤ 1 := hhi

theorem dynG_facts {j : ℕ} (hj : j < k) :
    0 < dynG c θ k j ∧ dynG c θ k j ≤ dynG c θ k j ^ θ j ∧
      1 / (k : ℝ) ≤ dynG c θ k j ∧ θ j / (c j * k) ≤ dynG c θ k j ^ θ j := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hlo, hhi⟩ := dynG_bounds hk hc hθ0 hθ1 j hj.le
  have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hG1k : 1 / (k : ℝ) ≤ dynG c θ k j := by
    have : 1 - (j : ℝ) / k ≥ 1 / k := by
      rw [ge_iff_le, div_le_iff₀ (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
      linarith
    linarith
  have hG0 : 0 < dynG c θ k j := lt_of_lt_of_le (by positivity) hG1k
  have hGu : dynG c θ k j ≤ dynG c θ k j ^ θ j := by
    have := Real.rpow_le_rpow_of_exponent_ge' hG0.le hhi (hθ0 j).le (hθ1 j)
    rwa [Real.rpow_one] at this
  have hkc := kc_pos' hk hc j
  have hδ : θ j / (c j * k) ≤ 1 / k := by
    rw [div_le_div_iff₀ hkc (by linarith)]
    nlinarith [hc j, hθ1 j]
  exact ⟨hG0, hGu, hG1k, hδ.trans (hG1k.trans hGu)⟩

/-- `h_j(a(1 - G_j)) ≥ a(1 - G_{j+1})`. -/
theorem dyn_step {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j < k) :
    a * (1 - dynG c θ k (j + 1)) ≤ a * (1 - dynG c θ k j) +
      (a - a * (1 - dynG c θ k j)) ^ (1 - θ j) * a ^ θ j / (k * c j) := by
  obtain ⟨hG0, hGu, -, hδu⟩ := dynG_facts hk hc hθ0 hθ1 hj
  rw [dynG_succ]
  set G := dynG c θ k j with hG
  set u := G ^ θ j with hu
  have hu0 : 0 < u := lt_of_lt_of_le hG0 hGu
  have hkc := kc_pos' hk hc j
  have huG : u ^ (1 / θ j) = G := by
    rw [hu, ← Real.rpow_mul hG0.le, mul_one_div_cancel (hθ0 j).ne', Real.rpow_one]
  have hB := bern_step (hθ0 j) (hθ1 j) hu0 hδu
  rw [huG] at hB
  -- `(aG)^{1-θ} a^θ = a G/u`
  have e1 : (a - a * (1 - G)) ^ (1 - θ j) * a ^ θ j = a * (G / u) := by
    have : a - a * (1 - G) = a * G := by ring
    rw [this, Real.mul_rpow ha.le hG0.le]
    have h2 : a ^ (1 - θ j) * a ^ θ j = a := by
      rw [← Real.rpow_add ha, show 1 - θ j + θ j = 1 by ring, Real.rpow_one]
    have h3 : G ^ (1 - θ j) = G / u := by
      rw [hu, Real.rpow_sub hG0, Real.rpow_one]
    rw [h3]
    calc a ^ (1 - θ j) * (G / u) * a ^ θ j = (a ^ (1 - θ j) * a ^ θ j) * (G / u) := by ring
      _ = a * (G / u) := by rw [h2]
  rw [e1]
  have : a * (G / u) / (k * c j) = a * (G / u / (k * c j)) := by ring
  rw [this]
  nlinarith

/-- `a(1 - G_{j+1})` lies below the point up to which `h_j` increases. -/
theorem dyn_xmax {a : ℝ} (ha : 0 ≤ a) {j : ℕ} (hj : j < k) :
    a * (1 - dynG c θ k (j + 1)) ≤ a * (1 - ((1 - θ j) / (c j * k)) ^ (1 / θ j)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hG0, hGu, hG1k, hδu⟩ := dynG_facts hk hc hθ0 hθ1 hj
  have hkc := kc_pos' hk hc j
  have hq : (1 - θ j) / (c j * k) ≤ dynG c θ k j ^ θ j - θ j / (c j * k) := by
    have h1 : 1 / (c j * k) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hkc (by linarith)]
      nlinarith [hc j]
    have e : (1 - θ j) / (c j * k) + θ j / (c j * k) = 1 / (c j * k) := by
      field_simp; ring
    linarith
  rw [dynG_succ]
  have := Real.rpow_le_rpow (div_nonneg (by linarith [hθ1 j]) hkc.le) hq
    (one_div_pos.mpr (hθ0 j)).le
  nlinarith

/-- **The dynamic sharpness recursion.** -/
theorem dyn_recursion {a : ℝ} (ha : 0 ≤ a) {x : ℕ → ℝ} (hx0 : 0 ≤ x 0)
    (hmono : ∀ i < k, x i ≤ x (i + 1))
    (hstep : ∀ i < k, x i < a →
      x i + (a - x i) ^ (1 - θ i) * a ^ θ i / (k * c i) ≤ x (i + 1)) :
    ∀ i ≤ k, a * (1 - dynG c θ k i) ≤ x i := by
  rcases ha.lt_or_eq with ha | ha
  · intro i
    induction i with
    | zero =>
      intro _
      simp only [dynG, sub_self, mul_zero]
      exact hx0
    | succ i ih =>
      intro hi
      have hik : i < k := by omega
      have ih' := ih hik.le
      rcases le_or_gt a (x i) with hxa | hxa
      · have h1 : a * (1 - dynG c θ k (i + 1)) ≤ a := by
          have := (dynG_bounds hk hc hθ0 hθ1 (i + 1) hi).1
          have h0 : 0 ≤ dynG c θ k (i + 1) := by
            have : 1 - ((i + 1 : ℕ) : ℝ) / k ≥ 0 := by
              have hk' : (0 : ℝ) < k := by exact_mod_cast hk
              have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
              rw [ge_iff_le, sub_nonneg, div_le_one hk']
              exact this
            linarith
          nlinarith
        exact h1.trans (hxa.trans (hmono i hik))
      · have hs := hstep i hik hxa
        rcases le_or_gt (x i) (a * (1 - ((1 - θ i) / (c i * k)) ^ (1 / θ i))) with hxm | hxm
        · have h1 := h_mono hk (hc i) (hθ0 i) (hθ1 i) ha ih' hxa hxm
          have h2 := dyn_step hk hc hθ0 hθ1 ha hik
          linarith
        · have := dyn_xmax hk hc hθ0 hθ1 ha.le hik
          linarith [hmono i hik]
  · intro i hi
    rw [← ha, zero_mul]
    have : ∀ j ≤ k, 0 ≤ x j := by
      intro j
      induction j with
      | zero => intro _; exact hx0
      | succ j ih => intro hj; exact (ih (by omega)).trans (hmono j (by omega))
    exact this i hi

end DynG

section Theorems

variable {α : Type*} [DecidableEq α] {V : Finset α} {f : Finset α → ℝ} {k : ℕ}
  {c θ : ℕ → ℝ} {Sstar : Finset α} {S : ℕ → Finset α}

/-- Theorem 4. -/
theorem dyn_submodular_greedy_aux (hmono : Monotone f) (h0 : 0 ≤ f ∅) (hk : 1 ≤ k)
    (hc : ∀ j, 1 ≤ c j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hsharp : IsDynSubmodularSharp V f k c θ Sstar) (hrun : IsGreedyRun V f k S)
    (hSV : Sstar ⊆ V) : (1 - dynG c θ k k) * f Sstar ≤ f (S k) := by
  have hfs : 0 ≤ f Sstar := h0.trans (hmono (Finset.empty_subset _))
  have hx0 : 0 ≤ f (S 0) := by rw [hrun.1]; exact h0
  have hfacts := greedy_facts hrun
  have hrec := dyn_recursion hk hc hθ0 hθ1 hfs (x := fun i => f (S i)) hx0
    (fun i hi => greedy_mono hmono hrun hi) (fun i hi hlt => by
      obtain ⟨hV, hcard⟩ := hfacts i hi.le
      obtain ⟨e, he, hle⟩ := hsharp (S i) hV (by rw [hcard]; exact hi) hlt
      rw [hcard] at hle
      rw [Finset.mem_sdiff] at he
      have hg := greedy_gain hrun hi (Finset.mem_sdiff.mpr ⟨hSV he.1, he.2⟩)
      linarith) k le_rfl
  rw [mul_comm]
  exact hrec

/-- Theorem 2. -/
theorem dyn_monotonic_greedy_aux (hmono : Monotone f) (hsub : IsSubmodular f) (h0 : 0 ≤ f ∅)
    (hk : 1 ≤ k) (hc : ∀ j, 1 ≤ c j) (hθ0 : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hopt : IsOptimal V f k Sstar) (hsharp : IsDynMonotonicSharp V f k c θ Sstar)
    (hrun : IsGreedyRun V f k S) : (1 - dynG c θ k k) * f Sstar ≤ f (S k) :=
  dyn_submodular_greedy_aux hmono h0 hk hc hθ0 hθ1
    (fun S' hSV hSk hlt => mono_to_sub_at hmono hsub h0 hk (by linarith [hc S'.card])
      (hθ0 _) (hθ1 _) hlt (hsharp S' hSV hSk)) hrun hopt.1

/-- Observation 1. -/
theorem dyn_constant_aux (c θ : ℝ) (k : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∀ j ≤ k, dynG (fun _ => c) (fun _ => θ) k j = (1 - θ * j / (c * k)) ^ (1 / θ) := by
  intro j
  induction j with
  | zero => intro _; simp [dynG]
  | succ j ih =>
    intro hj
    rw [dynG_succ, ih (by omega)]
    have hb := base_nonneg hk hc hθ0 hθ1 (i := j) (by omega)
    rw [← Real.rpow_mul hb, one_div_mul_cancel hθ0.ne', Real.rpow_one]
    congr 1
    push_cast
    ring

end Theorems

namespace Proof

theorem dyn_monotonic_sharp_greedy : DynMonotonicSharpGreedy.{u} := by
  intro α _ V f k c θ Sstar S hmono hsub h0 hk hc hθ0 hθ1 hopt hsharp hrun
  exact dyn_monotonic_greedy_aux hmono hsub h0 hk hc hθ0 hθ1 hopt hsharp hrun

theorem dyn_submodular_sharp_greedy : DynSubmodularSharpGreedy.{u} := by
  intro α _ V f k c θ Sstar S hmono h0 hk hc hθ0 hθ1 hsharp hrun hSV
  exact dyn_submodular_greedy_aux hmono h0 hk hc hθ0 hθ1 hsharp hrun hSV

theorem dyn_constant : DynConstant := by
  intro c θ k hk hc hθ0 hθ1
  exact dyn_constant_aux c θ k hk hc hθ0 hθ1

end Proof

end Lemmata.GreedySharp

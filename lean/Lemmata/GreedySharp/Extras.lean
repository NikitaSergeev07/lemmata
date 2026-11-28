module

public import Lemmata.GreedySharp.Dynamic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# The guarantee, linear functions, and two counterexamples

The guarantee `1 - (1 - θ/c)^{1/θ}` is compared with `1 - e^{-1/c}` through `1 - x ≤ e^{-x}`, and
its monotonicity in `θ` is Bernoulli's inequality `(1 - θ/c)^{θ'/θ} ≤ 1 - θ'/c`. For linear
functions the marginal values are the weights, so monotonic sharpness is a condition on the subsets
of `S⋆` alone. Lemma 1 (3) pads a set with elements outside `S⋆`, which needs room outside `S⋆`;
without it both Lemma 1 (3) and the region of Proposition 4 fail.
-/

namespace Lemmata.GreedySharp

universe u

open Filter Topology

section Guarantee

variable {c : ℝ} (hc : 1 ≤ c)
include hc

theorem guarantee_ge_exp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    1 - Real.exp (-(1 / c)) ≤ 1 - (1 - θ / c) ^ (1 / θ) := by
  have hc0 : 0 < c := by linarith
  have hb : 0 ≤ 1 - θ / c := by rw [sub_nonneg, div_le_one hc0]; linarith
  have h1 : 1 - θ / c ≤ Real.exp (-(θ / c)) := by
    have := Real.add_one_le_exp (-(θ / c)); linarith
  have h2 := Real.rpow_le_rpow hb h1 (one_div_pos.mpr hθ0).le
  rw [← Real.exp_mul, show -(θ / c) * (1 / θ) = -(1 / c) by field_simp] at h2
  linarith

theorem guarantee_mono_theta {θ θ' : ℝ} (hθ' : 0 < θ') (hθθ : θ' ≤ θ) (hθ1 : θ ≤ 1) :
    1 - (1 - θ' / c) ^ (1 / θ') ≤ 1 - (1 - θ / c) ^ (1 / θ) := by
  have hc0 : 0 < c := by linarith
  have hθ0 : 0 < θ := hθ'.trans_le hθθ
  have hb : 0 ≤ 1 - θ / c := by rw [sub_nonneg, div_le_one hc0]; linarith
  -- Bernoulli: `(1 - θ/c)^{θ'/θ} ≤ 1 - θ'/c`
  have hB := rpow_one_add_le_one_add_mul_self (s := -(θ / c))
    (by have : θ / c ≤ 1 := by rw [div_le_one hc0]; linarith
        linarith) (p := θ' / θ) (div_nonneg hθ'.le hθ0.le) (by rw [div_le_one hθ0]; exact hθθ)
  have e1 : 1 + θ' / θ * -(θ / c) = 1 - θ' / c := by field_simp; ring
  rw [show 1 + -(θ / c) = 1 - θ / c by ring, e1] at hB
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hb _) hB (one_div_pos.mpr hθ').le
  rw [← Real.rpow_mul hb, show θ' / θ * (1 / θ') = 1 / θ by field_simp] at h2
  linarith

theorem guarantee_anti_c {θ c' : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hcc : c ≤ c') :
    1 - (1 - θ / c') ^ (1 / θ) ≤ 1 - (1 - θ / c) ^ (1 / θ) := by
  have hc0 : 0 < c := by linarith
  have hb : 0 ≤ 1 - θ / c := by rw [sub_nonneg, div_le_one hc0]; linarith
  have h1 : 1 - θ / c ≤ 1 - θ / c' := by
    have : θ / c' ≤ θ / c := div_le_div_of_nonneg_left hθ0.le hc0 hcc
    linarith
  have := Real.rpow_le_rpow hb h1 (one_div_pos.mpr hθ0).le
  linarith

theorem guarantee_tendsto :
    Tendsto (fun θ : ℝ => 1 - (1 - θ / c) ^ (1 / θ)) (𝓝[>] 0)
      (𝓝 (1 - Real.exp (-(1 / c)))) := by
  have h := ((Real.tendsto_one_add_div_rpow_exp (-(1 / c))).comp tendsto_inv_nhdsGT_zero).const_sub
    (1 : ℝ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ0 : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
  simp only [Function.comp_apply]
  rw [show 1 + -(1 / c) / θ⁻¹ = 1 - θ / c by field_simp; ring, one_div θ]

end Guarantee

section Linear

variable {α : Type*} [DecidableEq α]

theorem linear_marginal (w : α → ℝ) {S : Finset α} {e : α} (he : e ∉ S) :
    marginal (fun S => ∑ x ∈ S, w x) S e = w e := by
  show (∑ x ∈ insert e S, w x) - ∑ x ∈ S, w x = w e
  rw [Finset.sum_insert he]
  ring

theorem linear_sharp_aux (V : Finset α) (w : α → ℝ) (k : ℕ) (c θ : ℝ) (Sstar : Finset α)
    (hSV : Sstar ⊆ V) (hk : Sstar.card ≤ k) :
    IsMonotonicSharp V (fun S => ∑ e ∈ S, w e) k c θ Sstar ↔
      ∀ T ⊆ Sstar, ((T.card : ℝ) / (k * c)) ^ (1 / θ) * ∑ e ∈ Sstar, w e ≤ ∑ e ∈ T, w e := by
  have hsum : ∀ S : Finset α, ∑ e ∈ Sstar \ S, marginal (fun S => ∑ x ∈ S, w x) S e =
      ∑ e ∈ Sstar \ S, w e := fun S =>
    Finset.sum_congr rfl fun e he => linear_marginal w (Finset.mem_sdiff.mp he).2
  constructor
  · intro h T hT
    have h1 := h (Sstar \ T) (Finset.sdiff_subset.trans hSV)
      ((Finset.card_le_card Finset.sdiff_subset).trans hk)
    rw [hsum, Finset.sdiff_sdiff_eq_self hT] at h1
    exact h1
  · intro h S _ _
    rw [hsum]
    exact h (Sstar \ S) Finset.sdiff_subset

end Linear

section SizeK

variable {α : Type*} [DecidableEq α]

theorem size_k_suffices_aux (V : Finset α) (f : Finset α → ℝ) (k : ℕ) (c θ : ℝ)
    (Sstar : Finset α) (hsub : IsSubmodular f) (hroom : k ≤ (V \ Sstar).card)
    (hk : ∀ S ⊆ V, S.card = k → ((Sstar \ S).card / (k * c) : ℝ) ^ (1 / θ) * f Sstar ≤
      ∑ e ∈ Sstar \ S, marginal f S e) :
    IsMonotonicSharp V f k c θ Sstar := by
  intro S hS hSk
  -- room to pad `S` outside `S⋆`
  set pool := V \ (S ∪ Sstar) with hpool
  have hpool_card : k - S.card ≤ pool.card := by
    have h1 : V \ Sstar ⊆ pool ∪ S := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_union, hpool, Finset.mem_sdiff, Finset.mem_union]
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · exact Or.inl ⟨hx.1, by tauto⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq hpool_card
  have hRS : Disjoint S R := by
    rw [Finset.disjoint_right]
    intro x hx hxS
    have := hR hx
    rw [hpool, Finset.mem_sdiff, Finset.mem_union] at this
    exact this.2 (Or.inl hxS)
  have hRstar : ∀ x ∈ R, x ∉ Sstar := by
    intro x hx hxs
    have := hR hx
    rw [hpool, Finset.mem_sdiff, Finset.mem_union] at this
    exact this.2 (Or.inr hxs)
  set S' := S ∪ R with hS'
  have hS'V : S' ⊆ V := Finset.union_subset hS (fun x hx => (Finset.mem_sdiff.mp (hR hx)).1)
  have hS'c : S'.card = k := by
    rw [hS', Finset.card_union_of_disjoint hRS, hRc]
    omega
  have hdiff : Sstar \ S' = Sstar \ S := by
    ext x
    simp only [hS', Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.elim h2 (fun h' => hRstar x h' h1)⟩
  have h1 := hk S' hS'V hS'c
  rw [hdiff] at h1
  refine h1.trans (Finset.sum_le_sum fun e he => ?_)
  rw [Finset.mem_sdiff] at he
  exact hsub S S' Finset.subset_union_left e (by
    rw [hS', Finset.mem_union]
    push Not
    exact ⟨he.2, fun h => hRstar e h he.1⟩)

/-- The function `min(|S|, 1)` on `Fin 2`. -/
noncomputable def capOne (S : Finset (Fin 2)) : ℝ := min (S.card : ℝ) 1

theorem size_k_counterexample_aux : SizeKCounterexample := by
  have hmono : Monotone (fun S : Finset (Fin 2) => min (S.card : ℝ) 1) := by
    intro A B hAB
    simp only
    have : (A.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hAB
    exact min_le_min_right 1 this
  refine ⟨⟨Finset.subset_univ _, by simp, fun S _ _ => by simp⟩, hmono, ?_, ?_, ?_⟩
  · -- submodular
    intro A B hAB e heB
    have heA : e ∉ A := fun h => heB (hAB h)
    show min ((insert e B).card : ℝ) 1 - min (B.card : ℝ) 1 ≤
      min ((insert e A).card : ℝ) 1 - min (A.card : ℝ) 1
    rw [Finset.card_insert_of_notMem heB, Finset.card_insert_of_notMem heA]
    push_cast
    rcases Nat.eq_zero_or_pos B.card with hB | hB
    · have hA : A.card = 0 := by
        have := Finset.card_le_card hAB; omega
      rw [hB, hA]
    · have hB' : (1 : ℝ) ≤ B.card := by exact_mod_cast hB
      have hl : min ((B.card : ℝ) + 1) 1 - min (B.card : ℝ) 1 = 0 := by
        rw [min_eq_right (by linarith), min_eq_right hB']; ring
      rw [hl]
      have : (A.card : ℝ) ≤ A.card + 1 := by linarith
      have := min_le_min_right 1 this
      linarith
  · -- the sets of size two pass
    intro c θ hθ S hS
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    subst hSu
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_div,
      Finset.sum_empty]
    rw [Real.zero_rpow (one_div_pos.mpr hθ).ne', zero_mul]
  · -- but `S = {0}` fails
    intro c θ hc hθ h
    have h1 := h {0} (Finset.subset_univ _) (by decide)
    have e1 : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by decide
    rw [e1, Finset.sum_singleton] at h1
    have e2 : marginal (fun S : Finset (Fin 2) => min (S.card : ℝ) 1) {0} 1 = 0 := by
      show min ((insert (1 : Fin 2) ({0} : Finset (Fin 2))).card : ℝ) 1 -
        min (({0} : Finset (Fin 2)).card : ℝ) 1 = 0
      have : (insert (1 : Fin 2) ({0} : Finset (Fin 2))).card = 2 := by decide
      rw [this]
      norm_num
    rw [e2] at h1
    have hc0 : 0 < c := by linarith
    have hpos : 0 < (((({1} : Finset (Fin 2)).card : ℕ) : ℝ) / ((2 : ℕ) * c)) ^ (1 / θ) *
        min ((Finset.univ : Finset (Fin 2)).card : ℝ) 1 := by
      have : (({1} : Finset (Fin 2)).card : ℝ) = 1 := by simp
      rw [this]
      have : min ((Finset.univ : Finset (Fin 2)).card : ℝ) 1 = 1 := by simp
      rw [this, mul_one]
      apply Real.rpow_pos_of_pos
      push_cast
      positivity
    linarith

theorem coverFn_eq (S : Finset (Fin 3)) : coverFn S = ((S.biUnion coverSet).card : ℝ) := rfl

theorem coverage_counterexample_aux : CoverageCounterexample := by
  have h12 : coverFn {1, 2} = 4 := by
    rw [coverFn_eq]
    have : (({1, 2} : Finset (Fin 3)).biUnion coverSet).card = 4 := by decide
    rw [this]; norm_num
  have hle : ∀ S : Finset (Fin 3), coverFn S ≤ 4 := by
    intro S
    rw [coverFn_eq]
    have : (S.biUnion coverSet).card ≤ 4 :=
      (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast this
  refine ⟨⟨Finset.subset_univ _, by decide, fun S _ _ => h12 ▸ hle S⟩, ?_, ?_⟩
  · intro S hS h
    rw [h12, coverFn_eq] at h
    have hS4 : 4 ≤ (S.biUnion coverSet).card := by exact_mod_cast h
    have key : ∀ S : Finset (Fin 3), S.card ≤ 2 → 4 ≤ (S.biUnion coverSet).card →
        S = {1, 2} := by decide
    exact key S hS hS4
  · intro c θ hc hθ h
    have h1 := h {0} (Finset.subset_univ _) (by decide)
    have e1 : ({1, 2} \ {0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [e1] at h1
    have e2 : ∑ e ∈ ({1, 2} : Finset (Fin 3)), marginal coverFn {0} e = 2 := by
      rw [Finset.sum_pair (by decide)]
      unfold marginal
      simp only [coverFn_eq]
      have a1 : ((insert (1 : Fin 3) ({0} : Finset (Fin 3))).biUnion coverSet).card = 3 := by
        decide
      have a2 : ((insert (2 : Fin 3) ({0} : Finset (Fin 3))).biUnion coverSet).card = 3 := by
        decide
      have a0 : (({0} : Finset (Fin 3)).biUnion coverSet).card = 2 := by decide
      rw [a1, a2, a0]
      norm_num
    have e3 : (({1, 2} : Finset (Fin 3)).card : ℝ) = 2 := by
      have : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      rw [this]; norm_num
    rw [e2, e3, h12] at h1
    -- `(1/c)^{1/θ} ≤ 1/2`
    have h2 : (1 / c) ^ (1 / θ) ≤ 1 / 2 := by
      have e4 : (2 : ℝ) / ((2 : ℕ) * c) = 1 / c := by
        push_cast; field_simp
      rw [e4] at h1
      linarith
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2 hθ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one,
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow] at h3
    have h2θ : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_div_iff₀ hc h2θ] at h3
    linarith

end SizeK

namespace Proof

theorem guarantee_properties : GuaranteeProperties := by
  intro c hc
  refine ⟨fun θ hθ0 hθ1 => guarantee_ge_exp hc hθ0 hθ1,
    fun θ θ' hθ' hθθ hθ1 => guarantee_mono_theta hc hθ' hθθ hθ1,
    fun θ c' hθ0 hθ1 hcc => guarantee_anti_c hc hθ0 hθ1 hcc, ?_, guarantee_tendsto hc⟩
  rw [div_one, Real.rpow_one]
  ring

theorem linear_sharp : LinearSharp.{u} := by
  intro α _ V w k c θ Sstar hSV hk
  exact linear_sharp_aux V w k c θ Sstar hSV hk

theorem size_k_suffices : SizeKSuffices.{u} := by
  intro α _ V f k c θ Sstar hsub hSV hroom hk
  exact size_k_suffices_aux V f k c θ Sstar hsub hroom hk

theorem size_k_counterexample : SizeKCounterexample := size_k_counterexample_aux

theorem coverage_counterexample : CoverageCounterexample := coverage_counterexample_aux

end Proof

end Lemmata.GreedySharp

module

public import Lemmata.ExtendedFormulations.Proof.Information
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Independence and the direct sum inequality

Conditional mutual information vanishes exactly when the joint law is the product of the
conditional laws. For a family of random variables the conditional entropy is subadditive, and it
is additive when the conditional law of the family is a product. This gives the direct sum
inequality: mutually independent random variables together carry at least the sum of their
information about another random variable.
-/

namespace Lemmata.ExtendedFormulations

open Real

variable {Ω α β γ ι : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

/-- Equality in Gibbs' inequality forces the two functions to agree. -/
theorem gibbs_eq {S : Type*} [Fintype S] (q r : S → ℝ) (hq : ∀ s, 0 ≤ q s) (hr : ∀ s, 0 ≤ r s)
    (hac : ∀ s, r s = 0 → q s = 0)
    (h : ∑ s, r s - ∑ s, q s ≤ ∑ s, q s * (log (r s) - log (q s))) : q = r := by
  have hterm : ∀ s, 0 ≤ r s - q s - q s * (log (r s) - log (q s)) := by
    intro s
    rcases (hq s).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hr s
    · have hr' : 0 < r s := lt_of_le_of_ne (hr s) fun h1 => h0.ne' (hac s h1.symm)
      have h1 := log_le_sub_one_of_pos (div_pos hr' h0)
      rw [log_div hr'.ne' h0.ne'] at h1
      have h2 : q s * (log (r s) - log (q s)) ≤ q s * (r s / q s - 1) :=
        mul_le_mul_of_nonneg_left h1 h0.le
      have h3 : q s * (r s / q s - 1) = r s - q s := by field_simp
      linarith
  have hsum : ∑ s, (r s - q s - q s * (log (r s) - log (q s))) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun s _ => hterm s)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hterm s).mp hsum
  funext s
  have hs := hzero s (Finset.mem_univ s)
  rcases (hq s).eq_or_lt with h0 | h0
  · rw [← h0] at hs ⊢
    simpa using hs.symm
  · have hr' : 0 < r s := lt_of_le_of_ne (hr s) fun h1 => h0.ne' (hac s h1.symm)
    by_contra hne
    have hx : r s / q s ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq h0.ne').mp h1).symm
    have h1 := log_lt_sub_one_of_pos (div_pos hr' h0) hx
    rw [log_div hr'.ne' h0.ne'] at h1
    have h2 : q s * (log (r s) - log (q s)) < q s * (r s / q s - 1) :=
      mul_lt_mul_of_pos_left h1 h0
    have h3 : q s * (r s / q s - 1) = r s - q s := by field_simp
    linarith

/-- **Conditional independence.** The conditional mutual information of `X` and `Y` given `Z`
vanishes if and only if the joint law is the product of the conditional laws. -/
theorem condMutualInfo_eq_zero_iff {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    condMutualInfo P X Y Z = 0 ↔
      ∀ a b c, law P (fun ω => (X ω, Y ω, Z ω)) (a, b, c) * law P Z c =
        law P (fun ω => (X ω, Z ω)) (a, c) * law P (fun ω => (Y ω, Z ω)) (b, c) := by
  have hlog := sum_law_mul_log_condProduct X Y Z hP
  have key : condMutualInfo P X Y Z = 0 ↔
      law P (fun ω => (X ω, Y ω, Z ω)) = condProduct P X Y Z := by
    constructor
    · intro h0
      refine gibbs_eq _ _ (law_nonneg hP _) (condProduct_nonneg X Y Z hP)
        (law_eq_zero_of_condProduct X Y Z hP) ?_
      rw [sum_condProduct, sum_law, sub_self]
      have e : ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t *
          (log (condProduct P X Y Z t) - log (law P (fun ω => (X ω, Y ω, Z ω)) t)) =
          ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t * log (condProduct P X Y Z t) +
            entropy (law P fun ω => (X ω, Y ω, Z ω)) := by
        rw [entropy, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [negMulLog]; ring
      rw [e, hlog]
      unfold condMutualInfo at h0
      linarith
    · intro h
      have e : ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t * log (condProduct P X Y Z t) =
          -entropy (law P fun ω => (X ω, Y ω, Z ω)) := by
        rw [entropy_eq_neg_sum, neg_neg]
        exact Finset.sum_congr rfl fun t _ => by rw [← h]
      rw [e] at hlog
      unfold condMutualInfo
      linarith
  rw [key]
  constructor
  · intro h a b c
    rw [h]
    change law P (fun ω => (X ω, Z ω)) (a, c) * law P (fun ω => (Y ω, Z ω)) (b, c) /
      law P Z c * law P Z c = _
    by_cases hc : law P Z c = 0
    · have h1 : law P (fun ω => (X ω, Z ω)) (a, c) = 0 :=
        le_antisymm (hc ▸ law_le_law_comp hP (fun ω => (X ω, Z ω)) Prod.snd (a, c))
          (law_nonneg hP _ _)
      rw [hc, h1]
      simp
    · field_simp
  · intro h
    funext t
    obtain ⟨a, b, c⟩ := t
    change _ = law P (fun ω => (X ω, Z ω)) (a, c) * law P (fun ω => (Y ω, Z ω)) (b, c) /
      law P Z c
    by_cases hc : law P Z c = 0
    · rw [hc, div_zero]
      exact le_antisymm (hc ▸ law_le_law_comp hP (fun ω => (X ω, Y ω, Z ω))
        (fun t => t.2.2) (a, b, c)) (law_nonneg hP _ _)
    · rw [eq_div_iff hc]
      exact h a b c

/-- **Product laws are conditionally independent.** If the joint law of `X`, `Y` and `Z` is a
product of a function of `(X, Z)` and a function of `(Y, Z)`, then `I[X; Y | Z] = 0`. -/
theorem condMutualInfo_eq_zero_of_prod {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) (f : α → γ → ℝ) (g : β → γ → ℝ)
    (h : ∀ a b c, law P (fun ω => (X ω, Y ω, Z ω)) (a, b, c) = f a c * g b c) :
    condMutualInfo P X Y Z = 0 := by
  have hu : ∀ a c, law P (fun ω => (X ω, Z ω)) (a, c) = f a c * ∑ b, g b c := fun a c => by
    rw [← sum_law_triple_mid P X Y Z a c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => h a b c
  have hv : ∀ b c, law P (fun ω => (Y ω, Z ω)) (b, c) = (∑ a, f a c) * g b c := fun b c => by
    rw [← sum_law_pair_fst P X (fun ω => (Y ω, Z ω)) (b, c), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => h a b c
  have hw : ∀ c, law P Z c = (∑ a, f a c) * ∑ b, g b c := fun c => by
    rw [← sum_law_pair_fst P X Z c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => hu a c
  refine (condMutualInfo_eq_zero_iff hP X Y Z).mpr fun a b c => ?_
  rw [h, hu, hv, hw]
  ring

section Family

variable [DecidableEq ι] (P : Ω → ℝ) (X : Ω → ι → α) (W : Ω → γ)

/-- The product of the conditional laws of the coordinates of `X` given `W`, times the law of
`W`. -/
noncomputable def piProduct (t : (ι → α) × γ) : ℝ :=
  law P W t.2 * ∏ i, (law P (fun ω => (X ω i, W ω)) (t.1 i, t.2) / law P W t.2)

variable {P}

omit [Fintype α] [Fintype γ] [DecidableEq ι] in
theorem piProduct_nonneg (hP : ∀ ω, 0 ≤ P ω) (t : (ι → α) × γ) : 0 ≤ piProduct P X W t :=
  mul_nonneg (law_nonneg hP _ _) (Finset.prod_nonneg fun _ _ =>
    div_nonneg (law_nonneg hP _ _) (law_nonneg hP _ _))

omit [Fintype α] [Fintype γ] [DecidableEq ι] in
/-- The joint law vanishes where the product of the conditional laws does. -/
theorem law_eq_zero_of_piProduct (hP : ∀ ω, 0 ≤ P ω) (t : (ι → α) × γ)
    (h : piProduct P X W t = 0) : law P (fun ω => (X ω, W ω)) t = 0 := by
  have h0 := law_nonneg hP (fun ω => (X ω, W ω)) t
  have hW : law P (fun ω => (X ω, W ω)) t ≤ law P W t.2 :=
    law_le_law_comp hP (fun ω => (X ω, W ω)) Prod.snd t
  rcases mul_eq_zero.mp h with h | h
  · exact le_antisymm (h ▸ hW) h0
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
    have hi' : law P (fun ω => (X ω, W ω)) t ≤ law P (fun ω => (X ω i, W ω)) (t.1 i, t.2) :=
      law_le_law_comp hP (fun ω => (X ω, W ω)) (fun t => (t.1 i, t.2)) t
    rcases div_eq_zero_iff.mp hi with hi | hi
    · exact le_antisymm (hi ▸ hi') h0
    · exact le_antisymm (hi ▸ hW) h0

/-- The product of the conditional laws has the total mass of `P`. -/
theorem sum_piProduct (P : Ω → ℝ) (X : Ω → ι → α) (W : Ω → γ) :
    ∑ t, piProduct P X W t = ∑ ω, P ω := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_law P W]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∑ x : ι → α, piProduct P X W (x, c) =
      law P W c * ∏ i, ∑ a, law P (fun ω => (X ω i, W ω)) (a, c) / law P W c := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    rfl
  rw [e]
  simp_rw [← Finset.sum_div, sum_law_pair_fst]
  by_cases h : law P W c = 0
  · rw [h, zero_mul]
  · simp [div_self h]

/-- The expected logarithm of the product of the conditional laws. -/
theorem sum_law_mul_log_piProduct (hP : ∀ ω, 0 ≤ P ω) :
    ∑ t, law P (fun ω => (X ω, W ω)) t * log (piProduct P X W t) =
      -entropy (law P W) + ∑ i, (-entropy (law P fun ω => (X ω i, W ω)) + entropy (law P W)) := by
  have e0 : ∑ t, law P (fun ω => (X ω, W ω)) t * log (law P W t.2) = -entropy (law P W) :=
    sum_law_mul_log_law_comp P (fun ω => (X ω, W ω)) Prod.snd
  have ei : ∀ i, ∑ t, law P (fun ω => (X ω, W ω)) t *
      log (law P (fun ω => (X ω i, W ω)) (t.1 i, t.2)) =
        -entropy (law P fun ω => (X ω i, W ω)) := fun i =>
    sum_law_mul_log_law_comp P (fun ω => (X ω, W ω)) fun t => (t.1 i, t.2)
  have e : ∑ t, law P (fun ω => (X ω, W ω)) t * log (piProduct P X W t) =
      ∑ t, law P (fun ω => (X ω, W ω)) t * log (law P W t.2) +
        ∑ i, (∑ t, law P (fun ω => (X ω, W ω)) t *
          log (law P (fun ω => (X ω i, W ω)) (t.1 i, t.2)) -
          ∑ t, law P (fun ω => (X ω, W ω)) t * log (law P W t.2)) := by
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases (law_nonneg hP (fun ω => (X ω, W ω)) t).eq_or_lt with h | h
    · rw [← h]
      simp
    · have hW : law P W t.2 ≠ 0 :=
        (h.trans_le (law_le_law_comp hP (fun ω => (X ω, W ω)) Prod.snd t)).ne'
      have hi : ∀ i, law P (fun ω => (X ω i, W ω)) (t.1 i, t.2) ≠ 0 := fun i =>
        (h.trans_le (law_le_law_comp hP (fun ω => (X ω, W ω)) (fun t => (t.1 i, t.2)) t)).ne'
      rw [piProduct, log_mul hW (Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hi i) hW),
        log_prod fun i _ => div_ne_zero (hi i) hW]
      simp_rw [log_div (hi _) hW]
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, e0]
  simp_rw [ei]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Subadditivity of the conditional entropy.** `H[X | W] ≤ ∑ i, H[X i | W]`. -/
theorem condEntropy_pi_le (hP : ∀ ω, 0 ≤ P ω) (X : Ω → ι → α) (W : Ω → γ) :
    condEntropy P X W ≤ ∑ i, condEntropy P (fun ω => X ω i) W := by
  have h := entropy_le_of_gibbs (law P fun ω => (X ω, W ω)) (piProduct P X W)
    (law_nonneg hP _) (piProduct_nonneg X W hP) (law_eq_zero_of_piProduct X W hP)
    (by rw [sum_piProduct, sum_law])
  rw [sum_law_mul_log_piProduct X W hP] at h
  have e : ∑ i, condEntropy P (fun ω => X ω i) W =
      -∑ i, (-entropy (law P fun ω => (X ω i, W ω)) + entropy (law P W)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold condEntropy; ring
  rw [e]
  unfold condEntropy
  linarith

/-- If the joint law is the product of the conditional laws of the coordinates, the conditional
entropy is additive. -/
theorem condEntropy_pi_of_eq_piProduct (hP : ∀ ω, 0 ≤ P ω)
    (h : law P (fun ω => (X ω, W ω)) = piProduct P X W) :
    condEntropy P X W = ∑ i, condEntropy P (fun ω => X ω i) W := by
  have hlog := sum_law_mul_log_piProduct X W hP
  have e : ∑ t, law P (fun ω => (X ω, W ω)) t * log (piProduct P X W t) =
      -entropy (law P fun ω => (X ω, W ω)) := by
    rw [entropy_eq_neg_sum, neg_neg]
    exact Finset.sum_congr rfl fun t _ => by rw [← h]
  rw [e] at hlog
  have e2 : ∑ i, condEntropy P (fun ω => X ω i) W =
      -∑ i, (-entropy (law P fun ω => (X ω i, W ω)) + entropy (law P W)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold condEntropy; ring
  rw [e2]
  unfold condEntropy
  linarith

open Classical in
/-- The law of a coordinate of `X` together with `W`, as a sum over the joint law. -/
theorem law_coord_pair (P : Ω → ℝ) (X : Ω → ι → α) (W : Ω → γ) (i : ι) (a : α) (c : γ) :
    law P (fun ω => (X ω i, W ω)) (a, c) =
      ∑ x : ι → α, if x i = a then law P (fun ω => (X ω, W ω)) (x, c) else 0 := by
  classical
  have h : (fun ω => (X ω i, W ω)) =
      (fun t : (ι → α) × γ => (t.1 i, t.2)) ∘ fun ω => (X ω, W ω) := rfl
  rw [h, law_comp]
  generalize law P (fun ω => (X ω, W ω)) = q
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x i = a
  · simp [hx]
  · simp [hx]

/-- **Product laws.** If the joint law of `X` and `W` is the law of `W` times a product of
functions of the single coordinates of `X`, it is the product of the conditional laws of the
coordinates. -/
theorem eq_piProduct_of_prod (g : ι → α → γ → ℝ)
    (h : ∀ x c, law P (fun ω => (X ω, W ω)) (x, c) = law P W c * ∏ i, g i (x i) c) :
    law P (fun ω => (X ω, W ω)) = piProduct P X W := by
  classical
  funext t
  obtain ⟨x, c⟩ := t
  by_cases hc : law P W c = 0
  · rw [h, piProduct, hc, zero_mul, zero_mul]
  · set s : ι → ℝ := fun j => ∑ b, g j b c with hs
    have htot : ∏ j, s j = 1 := by
      have h2 := sum_law_pair_fst P X W c
      simp_rw [h] at h2
      rw [← Finset.mul_sum] at h2
      have h3 : ∑ x : ι → α, ∏ i, g i (x i) c = ∏ j, s j := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      rw [h3] at h2
      exact mul_left_cancel₀ hc (by rw [h2, mul_one])
    have hsne : ∀ j, s j ≠ 0 := fun j hj => by
      have h0 : ∏ j, s j = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
      rw [htot] at h0
      exact one_ne_zero h0
    have hmarg : ∀ i a, law P (fun ω => (X ω i, W ω)) (a, c) / law P W c = g i a c / s i := by
      intro i a
      rw [law_coord_pair]
      simp_rw [h]
      have e1 : ∀ x : ι → α, (if x i = a then law P W c * ∏ j, g j (x j) c else 0) =
          law P W c * ∏ j, (if j = i then (if x j = a then g j (x j) c else 0)
            else g j (x j) c) := by
        intro x
        by_cases hx : x i = a
        · simp only [hx, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj
            simp [hx]
          · simp [hj]
        · simp only [hx, ↓reduceIte]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx]), mul_zero]
      simp_rw [e1]
      rw [← Finset.mul_sum]
      have e2 : ∑ x : ι → α, ∏ j, (if j = i then (if x j = a then g j (x j) c else 0)
          else g j (x j) c) =
          ∏ j, ∑ b, (if j = i then (if b = a then g j b c else 0) else g j b c) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      rw [e2]
      have e3 : ∀ j, ∑ b, (if j = i then (if b = a then g j b c else 0) else g j b c) =
          s j * (if j = i then g i a c / s i else 1) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
          rw [mul_div_cancel₀ _ (hsne j)]
        · simp [hj, hs]
      simp_rw [e3]
      rw [Finset.prod_mul_distrib, htot, one_mul, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [mul_div_assoc]
      field_simp
    rw [h, piProduct]
    simp_rw [hmarg]
    rw [Finset.prod_div_distrib, htot, div_one]

/-- If the joint law of `X` and `W` is the law of `W` times a product of functions of the single
coordinates of `X`, the conditional entropy is additive. -/
theorem condEntropy_pi_of_prod (hP : ∀ ω, 0 ≤ P ω) (g : ι → α → γ → ℝ)
    (h : ∀ x c, law P (fun ω => (X ω, W ω)) (x, c) = law P W c * ∏ i, g i (x i) c) :
    condEntropy P X W = ∑ i, condEntropy P (fun ω => X ω i) W :=
  condEntropy_pi_of_eq_piProduct X W hP (eq_piProduct_of_prod X W g h)

end Family

variable {P : Ω → ℝ} [DecidableEq ι]

/-- **Direct sum.** If the conditional entropy of a family given `Z` is the sum of the
conditional entropies of its members, the family carries at least the sum of the information of
its members about `Y`. -/
theorem sum_condMutualInfo_le (hP : ∀ ω, 0 ≤ P ω) (X : Ω → ι → α) (Y : Ω → β) (Z : Ω → γ)
    (h : condEntropy P X Z = ∑ i, condEntropy P (fun ω => X ω i) Z) :
    ∑ i, condMutualInfo P (fun ω => X ω i) Y Z ≤ condMutualInfo P X Y Z := by
  rw [condMutualInfo_eq_sub, h]
  have h2 := condEntropy_pi_le hP X fun ω => (Y ω, Z ω)
  have e : ∑ i, condMutualInfo P (fun ω => X ω i) Y Z =
      ∑ i, condEntropy P (fun ω => X ω i) Z -
        ∑ i, condEntropy P (fun ω => X ω i) fun ω => (Y ω, Z ω) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => condMutualInfo_eq_sub P _ Y Z
  rw [e]
  linarith

/-- **Direct sum, for product laws.** If the conditional law of a family given `Z` is a product
over its members, the family carries at least the sum of the information of its members about
`Y`. -/
theorem sum_condMutualInfo_le_of_prod (hP : ∀ ω, 0 ≤ P ω) (X : Ω → ι → α) (Y : Ω → β)
    (Z : Ω → γ) (g : ι → α → γ → ℝ)
    (h : ∀ x c, law P (fun ω => (X ω, Z ω)) (x, c) = law P Z c * ∏ i, g i (x i) c) :
    ∑ i, condMutualInfo P (fun ω => X ω i) Y Z ≤ condMutualInfo P X Y Z :=
  sum_condMutualInfo_le hP X Y Z (condEntropy_pi_of_prod X Z hP g h)

end Lemmata.ExtendedFormulations

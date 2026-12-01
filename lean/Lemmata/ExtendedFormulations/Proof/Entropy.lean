module

public import Lemmata.ExtendedFormulations.Defs.Information
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Laws and entropy

The law of a random variable, the change of variables for sums against a law, the law of a
function of a random variable, Gibbs' inequality, and the first properties of entropy: it lies
between zero and the logarithm of the number of values, and it does not increase when a function
is applied to the random variable.
-/

namespace Lemmata.ExtendedFormulations

open Real

variable {Ω α β γ : Type*} [Fintype Ω]

/-- The law of a random variable under a nonnegative function is nonnegative. -/
theorem law_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (a : α) : 0 ≤ law P X a :=
  Finset.sum_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => hP ω) ω

/-- **Change of variables.** A sum against the law of `X` is a sum against `P`. -/
theorem sum_law_mul [Fintype α] (P : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a, law P X a * g a = ∑ ω, P ω * g (X ω) := by
  classical
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (X ω)]
  · rw [Set.indicator_of_mem (by simp)]
  · intro a _ ha
    rw [Set.indicator_of_notMem (fun h => ha (by simpa using h.symm)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The law of a random variable has the total mass of `P`. -/
theorem sum_law [Fintype α] (P : Ω → ℝ) (X : Ω → α) : ∑ a, law P X a = ∑ ω, P ω := by
  simpa using sum_law_mul P X fun _ => 1

/-- The law of a random variable under a distribution is a distribution. -/
theorem IsDistribution.law [Fintype α] {P : Ω → ℝ} (hP : IsDistribution P) (X : Ω → α) :
    IsDistribution (law P X) :=
  ⟨law_nonneg hP.1 X, by rw [sum_law]; exact hP.2⟩

/-- The law of a function of a random variable is the law of the function under the law of the
random variable. -/
theorem law_comp [Fintype α] (P : Ω → ℝ) (X : Ω → α) (f : α → β) :
    law P (f ∘ X) = law (law P X) f := by
  classical
  funext b
  have h := sum_law_mul P X fun a => if f a = b then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Function.comp_apply] at h ⊢
  exact h.symm

/-- The law of the identity is the function itself. -/
theorem law_id [Fintype α] (p : α → ℝ) : law p id = p := by
  classical
  funext a
  simp [law, Set.indicator_apply]

/-- The mass of a value of `X` is at most the mass of its image under `f` in the law of
`f ∘ X`. -/
theorem law_le_law_comp {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (f : α → β) (a : α) :
    law P X a ≤ law P (f ∘ X) (f a) := by
  refine Finset.sum_le_sum fun ω _ => ?_
  refine Set.indicator_le_indicator_of_subset (fun ω' h => ?_) hP ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at h ⊢
  rw [h]

/-- The second marginal of a function on a product. -/
theorem law_snd [Fintype α] [Fintype γ] (q : α × γ → ℝ) (c : γ) :
    law q Prod.snd c = ∑ a, q (a, c) := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- The first marginal of a function on a product. -/
theorem law_fst [Fintype α] [Fintype γ] (q : α × γ → ℝ) (a : α) :
    law q Prod.fst a = ∑ c, q (a, c) := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Summing the law of a pair over the first component gives the law of the second. -/
theorem sum_law_pair_fst [Fintype α] [Fintype γ] (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (c : γ) :
    ∑ a, law P (fun ω => (X ω, Z ω)) (a, c) = law P Z c := by
  rw [← law_snd, ← law_comp]
  rfl

/-- Summing the law of a pair over the second component gives the law of the first. -/
theorem sum_law_pair_snd [Fintype α] [Fintype γ] (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (a : α) :
    ∑ c, law P (fun ω => (X ω, Z ω)) (a, c) = law P X a := by
  rw [← law_fst, ← law_comp]
  rfl

/-- **Gibbs' inequality.** For nonnegative `q` and `r` on a finite type, with `q` vanishing
where `r` does, `∑ q * (log r - log q) ≤ ∑ r - ∑ q`. -/
theorem gibbs {S : Type*} [Fintype S] (q r : S → ℝ) (hq : ∀ s, 0 ≤ q s) (hr : ∀ s, 0 ≤ r s)
    (hac : ∀ s, r s = 0 → q s = 0) :
    ∑ s, q s * (log (r s) - log (q s)) ≤ ∑ s, r s - ∑ s, q s := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rcases (hq s).eq_or_lt with h | h
  · rw [← h]
    simpa using hr s
  · have hr' : 0 < r s := lt_of_le_of_ne (hr s) fun h0 => h.ne' (hac s h0.symm)
    have h1 := log_le_sub_one_of_pos (div_pos hr' h)
    rw [log_div hr'.ne' h.ne'] at h1
    calc q s * (log (r s) - log (q s)) ≤ q s * (r s / q s - 1) :=
          mul_le_mul_of_nonneg_left h1 h.le
      _ = r s - q s := by field_simp

/-- Gibbs' inequality in terms of the entropy. -/
theorem entropy_le_of_gibbs {S : Type*} [Fintype S] (q r : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hr : ∀ s, 0 ≤ r s) (hac : ∀ s, r s = 0 → q s = 0) (hsum : ∑ s, r s ≤ ∑ s, q s) :
    entropy q ≤ -∑ s, q s * log (r s) := by
  have h := gibbs q r hq hr hac
  have e : ∑ s, q s * (log (r s) - log (q s)) = ∑ s, q s * log (r s) + entropy q := by
    rw [entropy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [negMulLog]; ring
  rw [e] at h
  linarith

/-- The entropy of a distribution is nonnegative. -/
theorem entropy_nonneg [Fintype α] {p : α → ℝ} (hp : IsDistribution p) : 0 ≤ entropy p := by
  refine Finset.sum_nonneg fun a _ => negMulLog_nonneg (hp.1 a) ?_
  rw [← hp.2]
  exact Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)

/-- The entropy of a distribution on `n` points is at most `log n`. -/
theorem entropy_le_log_card [Fintype α] {p : α → ℝ} (hp : IsDistribution p) :
    entropy p ≤ log (Fintype.card α) := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp at this
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := entropy_le_of_gibbs p (fun _ => (Fintype.card α : ℝ)⁻¹) hp.1
    (fun _ => (inv_pos.mpr hn).le) (fun a h0 => absurd h0 (inv_pos.mpr hn).ne') (by
      rw [hp.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
  rw [← Finset.sum_mul, hp.2, one_mul, log_inv, neg_neg] at h
  exact h

/-- The entropy of the law of `f ∘ X` as a sum against the law of `X`. -/
theorem sum_law_mul_log_law_comp [Fintype α] [Fintype β] (P : Ω → ℝ) (X : Ω → α) (f : α → β) :
    ∑ a, law P X a * log (law P (f ∘ X) (f a)) = -entropy (law P (f ∘ X)) := by
  rw [law_comp, ← sum_law_mul (law P X) f fun b => log (law (law P X) f b), entropy,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [negMulLog]; ring

/-- **Functions decrease entropy.** The entropy of `f ∘ X` is at most the entropy of `X`. -/
theorem entropy_law_comp_le [Fintype α] [Fintype β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (X : Ω → α) (f : α → β) : entropy (law P (f ∘ X)) ≤ entropy (law P X) := by
  have h := sum_law_mul_log_law_comp P X f
  have h2 : ∑ a, law P X a * log (law P X a) ≤ ∑ a, law P X a * log (law P (f ∘ X) (f a)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (law_nonneg hP X a).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_le_log h0 (law_le_law_comp hP X f a)) h0.le
  have e : entropy (law P X) = -∑ a, law P X a * log (law P X a) := by
    rw [entropy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [negMulLog]; ring
  rw [e]
  linarith

/-- An injective function does not change the entropy. -/
theorem entropy_law_comp_of_injective [Fintype α] [Fintype β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    entropy (law P (f ∘ X)) = entropy (law P X) := by
  refine le_antisymm (entropy_law_comp_le hP X f) ?_
  rcases isEmpty_or_nonempty α with hα | hα
  · have hΩ : IsEmpty Ω := ⟨fun ω => hα.false (X ω)⟩
    have e1 : law P X = fun _ => 0 := funext fun a => (hα.false a).elim
    have e2 : law P (f ∘ X) = fun _ => 0 := funext fun b => by simp [law]
    rw [e1, e2]
    simp [entropy]
  · have h := entropy_law_comp_le hP (f ∘ X) (Function.invFun f)
    have e : Function.invFun f ∘ f ∘ X = X := by
      rw [← Function.comp_assoc, Function.invFun_comp hf]
      rfl
    rwa [e] at h

end Lemmata.ExtendedFormulations

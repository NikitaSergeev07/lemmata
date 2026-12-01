module

public import Lemmata.KnapsackXC.Proof.Weights

@[expose] public section

/-!
# A system of equations for the correlation polytope

The variables are `b i` and its complement for every `i` in `Fin n`, and `z p`, `v p` and the
complement of `v p` for every pair `p = (i, j)` with `i < j`. The equations are

`b i + b̄ i = 1`, `v p + v̄ p = 1`, `b i + b j + 2 z p + v p = 3`.

Their solutions in natural numbers are 0/1 vectors: `b` is arbitrary, and `z p = 1 - b i * b j`.
The weighted sum of the equations, with weights that have no integer relation, is a single
knapsack equation with the same solutions in natural numbers.
-/

namespace Lemmata.KnapsackXC

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

section System

variable {n : ℕ}

/-- The variables of the system. -/
abbrev KVar (n : ℕ) := Fin n ⊕ Fin n ⊕ (OrdPair n × Fin 3)

/-- The equations of the system. -/
abbrev KCon (n : ℕ) := Fin n ⊕ OrdPair n ⊕ OrdPair n

/-- The variable `b i`. -/
def kB (i : Fin n) : KVar n := Sum.inl i

/-- The complement of the variable `b i`. -/
def kBc (i : Fin n) : KVar n := Sum.inr (Sum.inl i)

/-- The variable `z p`, the complement of the product of the pair `p`. -/
def kZ (p : OrdPair n) : KVar n := Sum.inr (Sum.inr (p, 0))

/-- The variable `v p`. -/
def kV (p : OrdPair n) : KVar n := Sum.inr (Sum.inr (p, 1))

/-- The complement of the variable `v p`. -/
def kVc (p : OrdPair n) : KVar n := Sum.inr (Sum.inr (p, 2))

/-- The coordinate of a variable, as a linear functional. -/
def kCoord (v : KVar n) : (KVar n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v

theorem kCoord_apply (v : KVar n) (x : KVar n → ℝ) : kCoord v x = x v := rfl

/-- The left sides of the equations, as linear functionals. -/
def kLhs : KCon n → (KVar n → ℝ) →ₗ[ℝ] ℝ
  | Sum.inl i => kCoord (kB i) + kCoord (kBc i)
  | Sum.inr (Sum.inl p) => kCoord (kV p) + kCoord (kVc p)
  | Sum.inr (Sum.inr p) => kCoord (kB p.1.1) + kCoord (kB p.1.2) + (2 : ℝ) • kCoord (kZ p) +
      kCoord (kV p)

/-- The right sides of the equations. -/
def kRhs : KCon n → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 3

/-- The left sides of the equations at a vector of natural numbers. -/
def kLhsNat : KCon n → (KVar n → ℕ) → ℕ
  | Sum.inl i, k => k (kB i) + k (kBc i)
  | Sum.inr (Sum.inl p), k => k (kV p) + k (kVc p)
  | Sum.inr (Sum.inr p), k => k (kB p.1.1) + k (kB p.1.2) + 2 * k (kZ p) + k (kV p)

theorem kLhs_cast (c : KCon n) (k : KVar n → ℕ) :
    kLhs c (fun v => (k v : ℝ)) = (kLhsNat c k : ℝ) := by
  rcases c with i | p | p <;> simp [kLhs, kLhsNat, kCoord_apply]

/-- The weighted sum of the left sides. -/
def kAgg (w : KCon n → ℝ) : (KVar n → ℝ) →ₗ[ℝ] ℝ := ∑ c, w c • kLhs c

/-- The weighted sum of the right sides: the capacity of the knapsack. -/
def kCap (w : KCon n → ℝ) : ℝ := ∑ c, w c * kRhs c

/-- The weights of the knapsack: the coefficients of the weighted sum of the left sides. -/
def kWeight (w : KCon n → ℝ) (v : KVar n) : ℝ := kAgg w fun u => if v = u then 1 else 0

theorem kAgg_apply (w : KCon n → ℝ) (x : KVar n → ℝ) : kAgg w x = ∑ c, w c * kLhs c x := by
  simp [kAgg, LinearMap.sum_apply]

theorem kAgg_eq_sum (w : KCon n → ℝ) (x : KVar n → ℝ) :
    kAgg w x = ∑ v, kWeight w v * x v := by
  rw [LinearMap.pi_apply_eq_sum_univ (kAgg w) x]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm, kWeight]

/-- The knapsack weights are positive. -/
theorem kWeight_pos {w : KCon n → ℝ} (hw : ∀ c, 0 < w c) (v : KVar n) : 0 < kWeight w v := by
  have hcast : (fun u : KVar n => if v = u then (1 : ℝ) else 0) =
      fun u => (((if v = u then 1 else 0 : ℕ)) : ℝ) := by
    funext u
    split_ifs <;> simp
  have hterm : ∀ c, 0 ≤ w c * kLhs c (fun u => if v = u then (1 : ℝ) else 0) := fun c => by
    rw [hcast, kLhs_cast]
    exact mul_nonneg (hw c).le (Nat.cast_nonneg _)
  have key : ∀ c₀ : KCon n, 1 ≤ kLhsNat c₀ (fun u => if v = u then 1 else 0) →
      0 < kWeight w v := by
    intro c₀ h1
    rw [kWeight, kAgg_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun c _ => hterm c) (Finset.mem_univ c₀))
    rw [hcast, kLhs_cast]
    exact mul_pos (hw c₀) (by exact_mod_cast h1)
  rcases v with i | i | ⟨p, r⟩
  · exact key (Sum.inl i) (by simp [kLhsNat, kB, kBc])
  · exact key (Sum.inl i) (by simp [kLhsNat, kB, kBc])
  · fin_cases r
    · exact key (Sum.inr (Sum.inr p)) (by simp [kLhsNat, kB, kZ, kV])
    · exact key (Sum.inr (Sum.inl p)) (by simp [kLhsNat, kV, kVc])
    · exact key (Sum.inr (Sum.inl p)) (by simp [kLhsNat, kV, kVc])

/-- The capacity is positive. -/
theorem kCap_pos {w : KCon n → ℝ} (hw : ∀ c, 0 < w c) (hn : 1 ≤ n) : 0 < kCap w := by
  have hterm : ∀ c, 0 ≤ w c * (kRhs c : ℝ) := fun c => mul_nonneg (hw c).le (Nat.cast_nonneg _)
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun c _ => hterm c) (Finset.mem_univ (Sum.inl ⟨0, hn⟩)))
  simpa [kRhs] using hw (Sum.inl ⟨0, hn⟩)

/-- **A solution of the knapsack equation solves every equation.** For weights without integer
relations, a vector of natural numbers satisfies the weighted sum of the equations exactly when
it satisfies each of them. -/
theorem kAgg_eq_cap_iff {w : KCon n → ℝ}
    (hind : ∀ d : KCon n → ℤ, ∑ c, w c * d c = 0 → ∀ c, d c = 0) (k : KVar n → ℕ) :
    kAgg w (fun v => (k v : ℝ)) = kCap w ↔ ∀ c, kLhsNat c k = kRhs c := by
  rw [kAgg_apply, kCap]
  constructor
  · intro h c
    have h0 : ∑ c, w c * (((kLhsNat c k : ℤ) - (kRhs c : ℤ) : ℤ) : ℝ) = 0 := by
      have e : ∀ c, w c * (((kLhsNat c k : ℤ) - (kRhs c : ℤ) : ℤ) : ℝ) =
          w c * kLhs c (fun v => (k v : ℝ)) - w c * (kRhs c : ℝ) := fun c => by
        rw [kLhs_cast]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, h, sub_self]
    have := hind (fun c => (kLhsNat c k : ℤ) - (kRhs c : ℤ)) h0 c
    omega
  · intro h
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [kLhs_cast, h c]

end System

end Lemmata.KnapsackXC

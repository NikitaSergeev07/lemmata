module

public import Lemmata.KnapsackXC.Proof.System

@[expose] public section

/-!
# The face of the knapsack polytope

On the face where the knapsack inequality is tight, the integer points are the solutions of the
system of equations, and reading off the products projects the face onto the correlation
polytope.
-/

namespace Lemmata.KnapsackXC

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

section Face

variable {n : ℕ}

/-- The projection as a function: the entry `(i, i)` is `b i`, and the entry of a pair is
`1 - z p`, written as `b i + b̄ i - z p` for the first element `i` of the pair. -/
def kProjFun (x : KVar n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if h : i < j then x (kB i) + x (kBc i) - x (kZ ⟨(i, j), h⟩)
  else if h' : j < i then x (kB j) + x (kBc j) - x (kZ ⟨(j, i), h'⟩)
  else x (kB i)

theorem kProjFun_lt (x : KVar n → ℝ) {i j : Fin n} (h : i < j) :
    kProjFun x i j = x (kB i) + x (kBc i) - x (kZ ⟨(i, j), h⟩) := by
  simp only [kProjFun, h, ↓reduceDIte]

theorem kProjFun_gt (x : KVar n → ℝ) {i j : Fin n} (h : j < i) :
    kProjFun x i j = x (kB j) + x (kBc j) - x (kZ ⟨(j, i), h⟩) := by
  have h' : ¬i < j := not_lt.mpr h.le
  simp only [kProjFun, h, h', ↓reduceDIte]

theorem kProjFun_diag (x : KVar n → ℝ) (i : Fin n) : kProjFun x i i = x (kB i) := by
  simp only [kProjFun, lt_irrefl, ↓reduceDIte]

/-- **The projection** from the space of the knapsack polytope to the space of the correlation
polytope. -/
def kProj (n : ℕ) : (KVar n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := kProjFun
  map_add' x y := by
    ext i j
    rw [Matrix.add_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [kProjFun_lt _ h, kProjFun_lt _ h, kProjFun_lt _ h]
      simp only [Pi.add_apply]
      ring
    · subst h
      rw [kProjFun_diag, kProjFun_diag, kProjFun_diag, Pi.add_apply]
    · rw [kProjFun_gt _ h, kProjFun_gt _ h, kProjFun_gt _ h]
      simp only [Pi.add_apply]
      ring
  map_smul' c x := by
    ext i j
    rw [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    rcases lt_trichotomy i j with h | h | h
    · rw [kProjFun_lt _ h, kProjFun_lt _ h]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · subst h
      rw [kProjFun_diag, kProjFun_diag, Pi.smul_apply, smul_eq_mul]
    · rw [kProjFun_gt _ h, kProjFun_gt _ h]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

theorem kProj_apply (x : KVar n → ℝ) : kProj n x = kProjFun x := rfl

/-- **From a solution to a vertex.** A solution of the system in natural numbers is projected to
the matrix `b bᵀ`, where `b` is the set of the `i` with `b i = 1`. -/
theorem kProj_of_solution (k : KVar n → ℕ) (hk : ∀ c, kLhsNat c k = kRhs c) :
    kProj n (fun v => (k v : ℝ)) = corPoint (Finset.univ.filter fun i => k (kB i) = 1) := by
  have hb : ∀ i, k (kB i) + k (kBc i) = 1 := fun i => hk (Sum.inl i)
  have hv : ∀ p, k (kV p) + k (kVc p) = 1 := fun p => hk (Sum.inr (Sum.inl p))
  have hp : ∀ p : OrdPair n, k (kB p.1.1) + k (kB p.1.2) + 2 * k (kZ p) + k (kV p) = 3 :=
    fun p => hk (Sum.inr (Sum.inr p))
  have key : ∀ p : OrdPair n, ((k (kB p.1.1) : ℝ) + k (kBc p.1.1) - k (kZ p)) =
      if k (kB p.1.1) = 1 ∧ k (kB p.1.2) = 1 then 1 else 0 := by
    intro p
    have h1 := hb p.1.1
    have h2 := hb p.1.2
    have h3 := hv p
    have h4 := hp p
    have hz : (k (kB p.1.1) = 1 ∧ k (kB p.1.2) = 1 → k (kZ p) = 0) ∧
        (¬(k (kB p.1.1) = 1 ∧ k (kB p.1.2) = 1) → k (kZ p) = 1) := by omega
    have hsum : ((k (kB p.1.1) : ℝ) + k (kBc p.1.1)) = 1 := by exact_mod_cast h1
    by_cases hc : k (kB p.1.1) = 1 ∧ k (kB p.1.2) = 1
    · rw [hsum, hz.1 hc]
      simp only [hc, and_self, ↓reduceIte, Nat.cast_zero, sub_zero]
    · rw [hsum, hz.2 hc]
      simp only [hc, ↓reduceIte, Nat.cast_one, sub_self]
  ext i j
  rw [kProj_apply, corPoint]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy i j with h | h | h
  · rw [kProjFun_lt _ h]
    exact key ⟨(i, j), h⟩
  · subst h
    rw [kProjFun_diag]
    have h1 := hb i
    by_cases hc : k (kB i) = 1
    · simp only [hc, and_self, ↓reduceIte, Nat.cast_one]
    · have h0 : k (kB i) = 0 := by omega
      simp only [h0, zero_ne_one, and_self, ↓reduceIte, Nat.cast_zero]
  · rw [kProjFun_gt _ h, key ⟨(j, i), h⟩]
    simp only [and_comm]

/-- The solution of the system that encodes the set `b`. -/
def kEnc (b : Finset (Fin n)) : KVar n → ℕ
  | Sum.inl i => if i ∈ b then 1 else 0
  | Sum.inr (Sum.inl i) => if i ∈ b then 0 else 1
  | Sum.inr (Sum.inr (p, r)) =>
      if r = 0 then (if p.1.1 ∈ b ∧ p.1.2 ∈ b then 0 else 1)
      else if r = 1 then (if (p.1.1 ∈ b ↔ p.1.2 ∈ b) then 1 else 0)
      else (if (p.1.1 ∈ b ↔ p.1.2 ∈ b) then 0 else 1)

theorem kEnc_solves (b : Finset (Fin n)) (c : KCon n) : kLhsNat c (kEnc b) = kRhs c := by
  rcases c with i | p | p
  · by_cases h : i ∈ b <;> simp [kLhsNat, kRhs, kEnc, kB, kBc, h]
  · by_cases h1 : p.1.1 ∈ b <;> by_cases h2 : p.1.2 ∈ b <;>
      simp [kLhsNat, kRhs, kEnc, kV, kVc, h1, h2]
  · by_cases h1 : p.1.1 ∈ b <;> by_cases h2 : p.1.2 ∈ b <;>
      simp [kLhsNat, kRhs, kEnc, kB, kZ, kV, h1, h2]

theorem kEnc_zero_one (b : Finset (Fin n)) (v : KVar n) : kEnc b v = 0 ∨ kEnc b v = 1 := by
  rcases v with i | i | ⟨p, r⟩
  · by_cases h : i ∈ b <;> simp [kEnc, h]
  · by_cases h : i ∈ b <;> simp [kEnc, h]
  · by_cases h1 : p.1.1 ∈ b <;> by_cases h2 : p.1.2 ∈ b <;> fin_cases r <;>
      simp [kEnc, h1, h2]

/-- **From a vertex to a solution.** The encoding of `b` is projected to `b bᵀ`. -/
theorem kProj_kEnc (b : Finset (Fin n)) :
    kProj n (fun v => (kEnc b v : ℝ)) = corPoint b := by
  rw [kProj_of_solution _ (kEnc_solves b)]
  congr 1
  ext i
  by_cases h : i ∈ b <;> simp [kEnc, kB, h]

end Face

end Lemmata.KnapsackXC

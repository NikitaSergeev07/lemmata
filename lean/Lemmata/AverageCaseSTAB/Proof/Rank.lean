module

public import Lemmata.AverageCaseSTAB.Proof.LowerBound

@[expose] public section

/-!
# From the slack matrix to the bound

In an LP factorization `M = T U + μ 𝟙ᵀ` of the slack matrix of the stable set problem, with `r`
terms, every pair of disjoint sets `(a, b)` with `a ≠ ∅` gets a colour: a term that is positive
at the sum of the two rows of `a` and the column of `S(b)`, or the shift. The pairs of one colour
form a set of disjoint pairs in which no `a` meets a `b` in exactly one element, so there are at
most `2 ^ t` of them. There are `3 ^ t - 2 ^ t` such pairs and `r + 1` colours.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [DecidableEq V] {t q : ℕ} {G : SimpleGraph V}

/-- The LP rank of the slack matrix of the stable set problem of a graph that contains the
gadget of `K_t`. -/
theorem three_pow_le (φ : gadget t (2 * q) ↪g G) (r : ℕ)
    (hr : lpRank (problemSlack 1
      (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
      (fun W => 1 * independentSetOpt G W) (fun W => independentSetOpt G W)) ≤ r) :
    3 ^ t ≤ (r + 2) * 2 ^ t := by
  classical
  obtain ⟨T, U, μ, hT, hU, hμ, hM⟩ := lpRank_le_iff.mp hr
  -- the rows and the columns
  have hsound : ∀ W : Finset V, IsSoundInstance 1
      (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
      (fun W => independentSetOpt G W) W := fun W I => by
    rw [one_mul, one_mul]
    exact le_independentSetOpt G W I
  let rowI : Finset (Fin t) → {W : Finset V // IsSoundInstance 1
      (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
      (fun W => independentSetOpt G W) W} := fun a => ⟨instImg φ a, hsound _⟩
  let rowM : Finset (Fin t) → {W : Finset V // IsSoundInstance 1
      (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
      (fun W => independentSetOpt G W) W} := fun a => ⟨midImg φ a, hsound _⟩
  let col : Finset (Fin t) → {I : Finset V // IsIndependentSet G I} := fun b =>
    ⟨stabImg φ b, isIndependentSet_stabImg φ b⟩
  let T' : Finset (Fin t) → Fin r → ℝ := fun a k => T (rowI a) k + T (rowM a) k
  let μ' : Finset (Fin t) → ℝ := fun a => μ (rowI a) + μ (rowM a)
  have hT' : ∀ a k, 0 ≤ T' a k := fun a k => add_nonneg (hT _ _) (hT _ _)
  have hμ' : ∀ a, 0 ≤ μ' a := fun a => add_nonneg (hμ _) (hμ _)
  have hN : ∀ a b, gadgetSlack φ a b = ∑ k, T' a k * U k (col b) + μ' a := by
    intro a b
    have h1 := hM (rowI a) (col b)
    have h2 := hM (rowM a) (col b)
    simp only [problemSlack, one_mul] at h1 h2
    unfold gadgetSlack
    change (independentSetOpt G (instImg φ a) - ((stabImg φ b ∩ instImg φ a).card : ℝ)) +
      (independentSetOpt G (midImg φ a) - ((stabImg φ b ∩ midImg φ a).card : ℝ)) = _
    rw [h1, h2]
    simp only [T', μ', add_mul, Finset.sum_add_distrib]
    ring
  -- the colour of a pair
  let colour : Finset (Fin t) × Finset (Fin t) → Option (Fin r) := fun p =>
    if h : ∃ k, 0 < T' p.1 k * U k (col p.2) then some h.choose else none
  -- the pairs of one colour
  have hfiber : ∀ c : Option (Fin r),
      ((univ.filter fun p : Finset (Fin t) × Finset (Fin t) =>
        Disjoint p.1 p.2 ∧ p.1.Nonempty).filter fun p => colour p = c).card ≤ 2 ^ t := by
    intro c
    refine le_trans (Proof.disjoint_pairs_bound _ (fun p hp => ?_)
      (fun p hp p' hp' hone => ?_)) (le_of_eq (by rw [Fintype.card_fin]))
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    · obtain ⟨hp1, hpc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1', hpc'⟩ := Finset.mem_filter.mp hp'
      obtain ⟨-, hd, hne⟩ := Finset.mem_filter.mp hp1
      obtain ⟨-, hd', hne'⟩ := Finset.mem_filter.mp hp1'
      have hzero := gadgetSlack_of_card_inter φ p.1 p'.2 hone
      rw [hN] at hzero
      have hterms : ∀ k, 0 ≤ T' p.1 k * U k (col p'.2) := fun k => mul_nonneg (hT' _ _) (hU _ _)
      have hsum0 : ∑ k, T' p.1 k * U k (col p'.2) = 0 := by
        have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hterms k
        linarith [hμ' p.1]
      have hμ0 : μ' p.1 = 0 := by linarith [hμ' p.1]
      rcases c with _ | k
      · -- the shift is positive at `p`
        have hno : ¬∃ k, 0 < T' p.1 k * U k (col p.2) := by
          intro hex
          have : colour p = some hex.choose := by simp only [colour, hex, ↓reduceDIte]
          rw [this] at hpc
          exact absurd hpc (by simp)
        have hone' := gadgetSlack_of_disjoint φ p.1 p.2 hne hd
        rw [hN, hμ0, add_zero] at hone'
        have hall : ∀ k ∈ Finset.univ, T' p.1 k * U k (col p.2) = 0 := fun k _ =>
          le_antisymm (not_lt.mp fun h => hno ⟨k, h⟩) (mul_nonneg (hT' _ _) (hU _ _))
        rw [Finset.sum_eq_zero hall] at hone'
        exact zero_ne_one hone'
      · -- the term `k` is positive at `p` and at `p'`
        have hk : ∀ p₀ : Finset (Fin t) × Finset (Fin t), colour p₀ = some k →
            0 < T' p₀.1 k * U k (col p₀.2) := by
          intro p₀ h₀
          by_cases hex : ∃ k, 0 < T' p₀.1 k * U k (col p₀.2)
          · have e : colour p₀ = some hex.choose := by simp only [colour, hex, ↓reduceDIte]
            rw [e, Option.some.injEq] at h₀
            rw [← h₀]
            exact hex.choose_spec
          · have e : colour p₀ = none := by simp only [colour, hex, ↓reduceDIte]
            rw [e] at h₀
            exact absurd h₀ (by simp)
        have h1 := hk p hpc
        have h2 := hk p' hpc'
        have hTpos : 0 < T' p.1 k := by
          rcases (hT' p.1 k).eq_or_lt with h | h
          · rw [← h, zero_mul] at h1
            exact absurd h1 (lt_irrefl 0)
          · exact h
        have hUpos : 0 < U k (col p'.2) := by
          rcases (hU k (col p'.2)).eq_or_lt with h | h
          · rw [← h, mul_zero] at h2
            exact absurd h2 (lt_irrefl 0)
          · exact h
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterms k).mp hsum0 k
          (Finset.mem_univ k)
        exact absurd h3 (mul_pos hTpos hUpos).ne'
  -- counting
  have hD : (univ.filter fun p : Finset (Fin t) × Finset (Fin t) =>
      Disjoint p.1 p.2 ∧ p.1.Nonempty).card ≤ (r + 1) * 2 ^ t := by
    rw [Finset.card_eq_sum_card_fiberwise (f := colour) (t := Finset.univ)
      fun p _ => Finset.mem_univ _]
    calc ∑ c : Option (Fin r), ((univ.filter fun p : Finset (Fin t) × Finset (Fin t) =>
          Disjoint p.1 p.2 ∧ p.1.Nonempty).filter fun p => colour p = c).card
        ≤ ∑ _c : Option (Fin r), 2 ^ t := Finset.sum_le_sum fun c _ => hfiber c
      _ = (r + 1) * 2 ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
            smul_eq_mul]
  have hE : (univ.filter fun p : Finset (Fin t) × Finset (Fin t) =>
      Disjoint p.1 p.2 ∧ ¬p.1.Nonempty).card ≤ 2 ^ t := by
    have h := Finset.card_le_card_of_injOn (s := univ.filter fun p :
      Finset (Fin t) × Finset (Fin t) => Disjoint p.1 p.2 ∧ ¬p.1.Nonempty)
      (t := (Finset.univ : Finset (Finset (Fin t)))) Prod.snd (fun _ _ => Finset.mem_coe.mpr
        (Finset.mem_univ _))
      (fun p hp p' hp' e => by
        have h1 := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hp).2.2
        have h2 := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hp').2.2
        exact Prod.ext (h1.trans h2.symm) e)
    rwa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h
  have hall : (univ.filter fun p : Finset (Fin t) × Finset (Fin t) => Disjoint p.1 p.2).card =
      3 ^ t := by
    rw [card_disjoint_pairs, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun p : Finset (Fin t) × Finset (Fin t) => Disjoint p.1 p.2)
    (fun p : Finset (Fin t) × Finset (Fin t) => p.1.Nonempty)
  rw [Finset.filter_filter, Finset.filter_filter, hall] at hsplit
  calc 3 ^ t = _ := hsplit.symm
    _ ≤ (r + 1) * 2 ^ t + 2 ^ t := add_le_add hD hE
    _ = (r + 2) * 2 ^ t := by ring

namespace Proof

/-- **Lemma 4.2.** If a graph `G` contains the gadget of `K_t` for an even `ℓ` as an induced
subgraph, then every natural number below `(3/2) ^ t - 2` is below the formulation complexity of
the stable set problem of `G`. -/
theorem gadget_lower_bound (G : SimpleGraph V) (t ℓ : ℕ) (hℓ : Even ℓ)
    (h : Nonempty (gadget t ℓ ↪g G)) (k : ℕ) (hk : (k : ℝ) < (3 / 2 : ℝ) ^ t - 2) :
    (k : ℕ∞) < fcIndependentSet G 1 := by
  obtain ⟨q, rfl⟩ := even_iff_two_dvd.mp hℓ
  obtain ⟨φ⟩ := h
  refine natCast_lt_of_forall_le (fun r hr => ?_) k hk
  unfold fcIndependentSet at hr
  rw [(problem_factorization 1 one_ne_zero _ _ _).1] at hr
  have h1 := three_pow_le φ r hr
  have h2 : (3 : ℝ) ^ t ≤ ((r : ℝ) + 2) * 2 ^ t := by exact_mod_cast h1
  rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  exact h2

end Proof

end Lemmata.AverageCaseSTAB

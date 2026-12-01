module

public import Lemmata.MatchingSchemes.Proof.Formulation
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# The matching problem with all graphs

The matching problem `Matching(n)` has all matchings of the complete graph as feasible solutions
and an objective function for every graph. Mapping an odd set to the complete graph on it and a
perfect matching to itself reduces the problem on odd sets with the guarantees
`(|U| - 1 + ε) / 2` to the matching problem with approximation factor `1 - ε / n`. Hence the
latter has exponential formulation complexity, and the matching problem has no fully
polynomial-size relaxation scheme.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations

variable {V : Type*}

/-- The complete graph on the set `U` of vertices. -/
def cliqueOn (U : Finset V) : SimpleGraph V := SimpleGraph.fromRel fun a b => a ∈ U ∧ b ∈ U

theorem cliqueOn_adj (U : Finset V) (a b : V) :
    (cliqueOn U).Adj a b ↔ a ≠ b ∧ a ∈ U ∧ b ∈ U := by
  simp only [cliqueOn, SimpleGraph.fromRel_adj]
  tauto

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- On the complete graph on `U`, a perfect matching has the value `|E[U] ∩ M|`. -/
theorem matchingValue_cliqueOn {μ : V → V} (hμ : IsPerfectMatching μ) (U : Finset V) :
    matchingValue (cliqueOn U) μ = insideEdges μ U := by
  have e : {v | (cliqueOn U).Adj v (μ v)} = ↑(U.filter fun v => μ v ∈ U) := by
    ext v
    simp only [Set.mem_ofPred_eq, cliqueOn_adj, Finset.coe_filter]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => hμ.2 v h.symm, h1, h2⟩
  unfold matchingValue insideEdges
  rw [e, Set.ncard_coe_finset]

omit [Fintype V] in
/-- A matching has at most `(|U| - 1) / 2` edges inside a set `U` of odd size. -/
theorem matchingValue_cliqueOn_le {μ : V → V} (hμ : IsMatching μ) {U : Finset V}
    (hU : Odd U.card) : matchingValue (cliqueOn U) μ ≤ ((U.card : ℝ) - 1) / 2 := by
  set S := U.filter (fun v => μ v ∈ U ∧ μ v ≠ v) with hS
  have e : {v | (cliqueOn U).Adj v (μ v)} = ↑S := by
    ext v
    simp only [Set.mem_ofPred_eq, cliqueOn_adj, hS, Finset.coe_filter]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h1, h2, fun h => h0 h.symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun h => h3 h.symm, h1, h2⟩
  have heven : Even S.card := by
    have h := Finset.sum_involution (s := S) (f := fun _ => (1 : ZMod 2)) (fun a _ => μ a)
      (fun _ _ => by decide) (fun a ha _ => (Finset.mem_filter.mp ha).2.2)
      (fun a ha => by
        rw [hS, Finset.mem_filter] at ha ⊢
        exact ⟨ha.2.1, by rw [hμ a]; exact ha.1, by rw [hμ a]; exact fun h => ha.2.2 h.symm⟩)
      (fun a _ => hμ a)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact ZMod.natCast_eq_zero_iff_even.mp h
  have hle : S.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hlt : S.card + 1 ≤ U.card := by
    rcases hle.eq_or_lt with h | h
    · exact absurd (h ▸ heven) (Nat.not_even_iff_odd.mpr hU)
    · exact h
  have h2 : (S.card : ℝ) + 1 ≤ U.card := by exact_mod_cast hlt
  unfold matchingValue
  rw [e, Set.ncard_coe_finset]
  linarith

omit [Fintype V] in
/-- The matching number of the complete graph on a set `U` of odd size is at most
`(|U| - 1) / 2`. -/
theorem matchingNumber_cliqueOn_le {U : Finset V} (hU : Odd U.card) :
    matchingNumber (cliqueOn U) ≤ ((U.card : ℝ) - 1) / 2 := by
  have : Nonempty {μ : V → V // IsMatching μ} := ⟨⟨id, fun _ => rfl⟩⟩
  exact ciSup_le fun μ => matchingValue_cliqueOn_le μ.2 hU

omit [DecidableEq V] in
/-- The value of a matching is at most the matching number. -/
theorem matchingValue_le_matchingNumber (G : SimpleGraph V) (μ : {μ : V → V // IsMatching μ}) :
    matchingValue G μ.1 ≤ matchingNumber G :=
  le_ciSup (Set.finite_range fun μ : {μ : V → V // IsMatching μ} => matchingValue G μ.1).bddAbove μ

omit [DecidableEq V] in
/-- **The matching number is a maximum.** Some matching attains the matching number. -/
theorem exists_matchingValue_eq (G : SimpleGraph V) :
    ∃ μ : V → V, IsMatching μ ∧ matchingValue G μ = matchingNumber G := by
  have : Nonempty {μ : V → V // IsMatching μ} := ⟨⟨id, fun _ => rfl⟩⟩
  obtain ⟨μ, hμ⟩ := exists_eq_ciSup_of_finite
    (f := fun μ : {μ : V → V // IsMatching μ} => matchingValue G μ.1)
  exact ⟨μ.1, μ.2, hμ⟩

/-- **The problem on odd sets is a subproblem.** The matching problem with approximation factor
`1 - ε / n` is at least as hard as the problem on odd sets with the guarantees
`(|U| - 1 + ε) / 2`. -/
theorem fcMatchingOddSets_le_fcMatching {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hV : Even (Fintype.card V)) (hn : 0 < Fintype.card V) :
    fcMatchingOddSets V ε ≤ fcMatching V (1 - ε / Fintype.card V) := by
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hρ : 0 < 1 - ε / (Fintype.card V : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  unfold fcMatchingOddSets fcMatching
  refine (map_reduction (1 : ℝ) 1 one_ne_zero one_ne_zero _ _ _ _ _ _
    (fun U : {U : Finset V // Odd U.card} => cliqueOn U.1)
    (fun μ : {μ : V → V // IsPerfectMatching μ} => (⟨μ.1, μ.2.1⟩ : {μ : V → V // IsMatching μ}))
    (fun _ => 1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2 -
      matchingNumber (cliqueOn U.1) / (1 - ε / (Fintype.card V : ℝ))) ?_).1
  intro U _
  have hUlt : U.1.card < Fintype.card V := by
    rcases (Finset.card_le_univ U.1).eq_or_lt with h | h
    · exact absurd (h ▸ U.2) (Nat.not_odd_iff_even.mpr hV)
    · exact h
  have hu : (U.1.card : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hUlt
  have hu1 : (1 : ℝ) ≤ U.1.card := by exact_mod_cast U.2.pos
  refine ⟨fun μ => by simpa using matchingValue_le_matchingNumber _ μ, zero_le_one, ?_, fun μ => ?_⟩
  · rw [sub_nonneg]
    refine le_trans (div_le_div_of_nonneg_right (matchingNumber_cliqueOn_le U.2) hρ.le) ?_
    rw [div_le_iff₀ hρ]
    have h1 : ε / (Fintype.card V : ℝ) * ((U.1.card : ℝ) - 1 + ε) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · simp only [one_mul]
    rw [matchingValue_cliqueOn μ.2 U.1]
    ring

universe u

/-- **The formulation complexity of the matching problem.** For every `0 ≤ ε < 1` there is a
constant `c > 0` such that, for all sufficiently large vertex sets with an even number `n` of
elements, every LP formulation of the matching problem with approximation factor `1 - ε / n` has
at least `2 ^ (c n) - 1` inequalities. -/
theorem fcMatching_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      Even (Fintype.card V) → n₀ ≤ Fintype.card V →
        ∀ r : ℕ, fcMatching V (1 - ε / Fintype.card V) ≤ r →
          (2 : ℝ) ^ (c * Fintype.card V) ≤ r + 1 := by
  obtain ⟨c, hc, n₀, h⟩ := fcMatchingOddSets_ge.{u} hε0 hε1
  refine ⟨c, hc, n₀ + 1, fun V _ _ hV hn r hr => ?_⟩
  exact h V hV (by omega) r
    ((fcMatchingOddSets_le_fcMatching hε0 hε1 hV (by omega)).trans hr)

/-- **No fully polynomial-size relaxation scheme.** For every bound of the form
`C (n + 1/ε)^d` there are a number `n` of vertices and an `ε` such that every LP formulation of
the matching problem with approximation factor `1 - ε` has more inequalities. -/
theorem fcMatching_not_poly (C d : ℕ) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      ∀ r : ℕ, fcMatching (Fin n) (1 - ε) ≤ r → (C : ℝ) * (n + 1 / ε) ^ d < r := by
  obtain ⟨c, hc, n₀, h⟩ := fcMatching_ge.{0} (ε := 1 / 2) (by norm_num) (by norm_num)
  have hr : (1 : ℝ) < 2 ^ c := Real.one_lt_rpow (by norm_num) hc
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d hr
  have hpos : (0 : ℝ) < 1 / (C * 3 ^ d + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  set n := 2 * (N + n₀ + 1) with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨n, 1 / (2 * n), by positivity, ?_, fun r hr => ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · have e : (1 : ℝ) - 1 / (2 * n) = 1 - 1 / 2 / (Fintype.card (Fin n) : ℝ) := by
      rw [Fintype.card_fin]
      field_simp
    rw [e] at hr
    have hfc := h (Fin n) (by rw [Fintype.card_fin, hn]; exact even_two_mul _)
      (by rw [Fintype.card_fin]; omega) r hr
    rw [Fintype.card_fin, Real.rpow_mul (by norm_num), Real.rpow_natCast] at hfc
    have hNn := hN n (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hNn
    have hnd : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hn1
    have e2 : (C : ℝ) * (n + 1 / (1 / (2 * n))) ^ d = C * 3 ^ d * (n : ℝ) ^ d := by
      rw [one_div_one_div, mul_assoc, ← mul_pow]
      congr 2
      ring
    rw [e2]
    nlinarith

end Lemmata.MatchingSchemes

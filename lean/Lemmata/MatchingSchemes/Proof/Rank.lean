module

public import Lemmata.MatchingSchemes.Proof.Global
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# The nonnegative rank of the slack matrix of the matching problem

The canonical instance is a submatrix of the slack matrix of every sufficiently large vertex set
with an even number of elements: the remaining vertices carry a fixed perfect matching. With a
choice of the size of the blocks and of the parameters of the local case that depends on `ε`
only, this gives the exponential lower bound on the nonnegative rank.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations

/-- A lower bound on an extended natural number, in the form used for the ranks. -/
theorem natCast_lt_of_forall_le {x : ℕ∞} {b : ℝ} (h : ∀ r : ℕ, x ≤ r → b ≤ r) (k : ℕ)
    (hk : (k : ℝ) < b) : (k : ℕ∞) < x := by
  by_contra hx
  push Not at hx
  exact absurd (h k hx) (not_le.mpr hk)

/-- The parameters of the local case: if `y < z`, a factor `((1 + δ) / (1 - δ))²` and a loss
`θ S` fit in between. -/
theorem exists_params {y z S : ℝ} (hy : 0 ≤ y) (hyz : y < z) (hS : 0 < S) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ (1 + δ) ^ 2 * y ≤ (1 - δ) ^ 2 * (z - θ * S) := by
  have hz : 0 < z := lt_of_le_of_lt hy hyz
  have hd0 : 0 < (z - y) / (10 * z) := div_pos (sub_pos.mpr hyz) (by positivity)
  refine ⟨(z - y) / (10 * z), (z - y) / (2 * S), hd0, ?_, div_pos (sub_pos.mpr hyz) (by positivity),
    ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · set d := (z - y) / (10 * z) with hd
    have hd' : z - y = d * (10 * z) := by
      rw [hd]
      field_simp
    have hθ : (z - y) / (2 * S) * S = (z - y) / 2 := by
      field_simp
    rw [hθ]
    have key : (1 - d) ^ 2 * (z - (z - y) / 2) - (1 + d) ^ 2 * y =
        d * (4 * z - 3 * y) + 5 * d ^ 3 * z := by
      linear_combination ((1 + d ^ 2) / 2) * hd'
    have hpos : 0 ≤ d * (4 * z - 3 * y) + 5 * d ^ 3 * z := by
      have h1 : 0 ≤ 4 * z - 3 * y := by linarith
      positivity
    linarith

/-- The number of triples among `n + 3` elements. -/
theorem cast_choose_three (n : ℕ) :
    (((n + 3).choose 3 : ℕ) : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) / 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  have h2 : (n + 3).descFactorial 3 = (n + 1) * ((n + 2) * (n + 3)) := by
    simp [Nat.descFactorial]
  rw [h2] at h
  have h3 : ((n : ℝ) + 1) * (((n : ℝ) + 2) * ((n : ℝ) + 3)) = 6 * ((n + 3).choose 3 : ℕ) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this
    rw [this]
    norm_num [Nat.factorial]
  rw [eq_div_iff (by norm_num)]
  linarith

/-- **The parameters for the matching problem.** If the blocks are large enough for `ε`, the
condition on the parameters of the local case can be met. -/
theorem exists_params_matching {q : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hq1 : 1 ≤ q)
    (hq : 4 < (1 - ε) * ((q : ℝ) + 3)) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧
      (1 + δ) ^ 2 * (((q : ℝ) + 1) * ((q : ℝ) + 2 + ε) + 3 * ε * (q + 3).choose 3) ≤
        (1 - δ) ^ 2 * ((2 + ε - θ) * (q + 3).choose 3) := by
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hε1 : ε < 1 := by
    by_contra h
    push Not at h
    have : (1 - ε) * ((q : ℝ) + 3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  set S : ℝ := (((q + 3).choose 3 : ℕ) : ℝ) with hS
  have hSval : S = ((q : ℝ) + 3) * ((q : ℝ) + 2) * ((q : ℝ) + 1) / 6 := cast_choose_three q
  have hS0 : 0 < S := by
    rw [hSval]
    positivity
  have hy : 0 ≤ ((q : ℝ) + 1) * ((q : ℝ) + 2 + ε) + 3 * ε * S := by positivity
  have hyz : ((q : ℝ) + 1) * ((q : ℝ) + 2 + ε) + 3 * ε * S < (2 + ε) * S := by
    have h1 : 4 * ((q : ℝ) + 2) < (1 - ε) * ((q : ℝ) + 3) * ((q : ℝ) + 2) := by
      have := mul_lt_mul_of_pos_right hq (by linarith : (0 : ℝ) < (q : ℝ) + 2)
      linarith
    have h2 : 0 < (1 - ε) * ((q : ℝ) + 3) * ((q : ℝ) + 2) / 3 - ((q : ℝ) + 2 + ε) := by
      linarith
    have h3 := mul_pos (by linarith : (0 : ℝ) < (q : ℝ) + 1) h2
    rw [hSval]
    nlinarith
  obtain ⟨δ, θ, hδ0, hδ1, hθ, h⟩ := exists_params hy hyz hS0
  refine ⟨δ, θ, hδ0, hδ1, hθ, le_trans h (le_of_eq ?_)⟩
  ring

/-- **The canonical instance is a submatrix.** A vertex set with an even number of elements that
is large enough contains the canonical instance; the remaining vertices are matched among
themselves. -/
theorem nonnegRank_canon_le {V : Type*} [Fintype V] [DecidableEq V] (ε : ℝ) (m q : ℕ)
    (hV : Even (Fintype.card V)) (hcard : 2 * (m * q + 3) ≤ Fintype.card V) :
    nonnegRank (matchingSlack (Pos m q × Bool) ε) ≤ nonnegRank (matchingSlack V ε) := by
  classical
  set l := Fintype.card V - 2 * (m * q + 3) with hl
  have hl2 : Even l := (Nat.even_sub hcard).mpr ⟨fun _ => even_two_mul _, fun _ => hV⟩
  obtain ⟨ν, hν⟩ := exists_isPerfectMatching (V := Fin l) (by simpa using hl2)
  have hc : Fintype.card ((Pos m q × Bool) ⊕ Fin l) = Fintype.card V := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have e : (Pos m q × Bool) ⊕ Fin l ≃ V := Fintype.equivOfCardEq hc
  let f : {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ} →
      {μ : V → V // IsPerfectMatching μ} :=
    fun μ => ⟨conj e (Sum.map μ.1 ν), (μ.2.sumMap hν).conj e⟩
  let g : {S : Finset (Pos m q × Bool) // Odd S.card} → {S : Finset V // Odd S.card} :=
    fun S => ⟨(S.1.map Function.Embedding.inl).map e.toEmbedding, by
      rw [Finset.card_map, Finset.card_map]
      exact S.2⟩
  have hsub : matchingSlack (Pos m q × Bool) ε = (matchingSlack V ε).submatrix f g := by
    funext μ S
    simp only [matchingSlack, Matrix.submatrix_apply, f, g]
    rw [crossing_conj, crossing_sumMap_inl]
  rw [hsub]
  exact (rank_submatrix _ f g).1

universe u

/-- **The nonnegative rank of the slack matrix of the matching problem.** For every
`0 ≤ ε < 1` there is a constant `c > 0` such that, for all sufficiently large vertex sets `V` with
an even number `n` of elements, every nonnegative factorization of `S^{+ε}` has at least
`2 ^ (c n)` terms. -/
theorem nonnegRank_matchingSlack_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      Even (Fintype.card V) → n₀ ≤ Fintype.card V →
        ∀ r : ℕ, nonnegRank (matchingSlack V ε) ≤ r → (2 : ℝ) ^ (c * Fintype.card V) ≤ r := by
  -- the size of the blocks
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / (1 - ε))
  have h1ε : 0 < 1 - ε := by linarith
  set q := 2 * n + 4 with hq
  have hqe : Even q := ⟨n + 2, by omega⟩
  have hq3 : 3 ≤ q := by omega
  have hqε : 4 < (1 - ε) * ((q : ℝ) + 3) := by
    have h1 : 4 < (n : ℝ) * (1 - ε) := (div_lt_iff₀ h1ε).mp hn
    have h2 : (n : ℝ) ≤ (q : ℝ) + 3 := by
      rw [hq]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  obtain ⟨δ, θ, hδ0, hδ1, hθ, hkey⟩ := exists_params_matching hε0 (by omega) hqε
  set c₀ : ℝ := δ ^ 2 * (sideMatchings q).card * θ / (18 * Fintype.card (BMatch q) * (2 + ε)) /
    (Fintype.card (BMatch q) + 2 * (sideMatchings q).card) with hc₀
  have hr0 : 0 < (Fintype.card (BMatch q) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨vertB q⟩)
  have hr₁0 : 0 < ((sideMatchings q).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (sideMatchings_nonempty hqe))
  have hc₀0 : 0 < c₀ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨c₀ / (4 * q * Real.log 2), by positivity, 4 * q + 10, ?_⟩
  intro V _ _ hV hn₀ r hr
  set N := Fintype.card V with hN
  set m := (N - 6) / (2 * q) with hm
  have hmle : m * (2 * q) ≤ N - 6 := Nat.div_mul_le_self _ _
  have hcard : 2 * (m * q + 3) ≤ N := by
    have e : 2 * (m * q + 3) = m * (2 * q) + 6 := by ring
    rw [e]
    omega
  have h3 : N - 6 < m * (2 * q) + 2 * q := Nat.lt_div_mul_add (by omega)
  have h4 : N ≤ m * (4 * q) := by
    have e : m * (4 * q) = 2 * (m * (2 * q)) := by ring
    rw [e]
    omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.zero_mul] at h4
      omega
    · exact h0
  -- a factorization of the canonical instance
  have hcan := (nonnegRank_canon_le ε m q hV hcard).trans hr
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hcan
  have hb := canonical_bound hqe hq3 hε0 hδ0 hδ1 hkey hf
  rw [Fintype.card_fin] at hb
  have h4' : (N : ℝ) ≤ (m : ℝ) * (4 * q) := by exact_mod_cast h4
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hpos : 0 < (m : ℝ) * c₀ := by positivity
  have hrpos : 0 < (r : ℝ) := by
    by_contra h
    push Not at h
    have e : (r : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg r)
    rw [e, Real.log_zero] at hb
    linarith
  have hexp : Real.log 2 * (c₀ / (4 * q * Real.log 2) * N) ≤ Real.log r := by
    have e : Real.log 2 * (c₀ / (4 * q * Real.log 2) * N) = c₀ * (N / (4 * q)) := by
      field_simp
    have h5 : (N : ℝ) / (4 * q) ≤ m := by
      rw [div_le_iff₀ (by positivity)]
      exact h4'
    rw [e]
    calc c₀ * (N / (4 * q)) ≤ c₀ * m := mul_le_mul_of_nonneg_left h5 hc₀0.le
      _ = m * c₀ := mul_comm _ _
      _ ≤ Real.log r := hb
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc Real.exp (Real.log 2 * (c₀ / (4 * q * Real.log 2) * N)) ≤ Real.exp (Real.log r) :=
        Real.exp_le_exp.mpr hexp
    _ = r := Real.exp_log hrpos

end Lemmata.MatchingSchemes

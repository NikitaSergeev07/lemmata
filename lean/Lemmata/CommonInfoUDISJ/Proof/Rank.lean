module

public import Lemmata.CommonInfoUDISJ.Proof.Reindex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# The nonnegative rank of shifted unique disjointness

The common information bounds the logarithm of the nonnegative rank from below. For the shifts of
the unique disjointness matrix this gives the bound `2 ^ (n / (8 ρ))`, and with the factorization
theorem for pairs the same bound for the polyhedra between the correlation polytope and the
dilates of its relaxation.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations
open scoped Pointwise

variable {α : Type*} [DecidableEq α]

variable [Fintype α]

namespace Proof

/-- **Nonnegative rank of shifted unique disjointness.** A nonnegative matrix on the subsets of
an `n`-element set with entries `ρ` on disjoint pairs and `ρ - 1` on pairs with exactly one
common element has nonnegative rank at least `2 ^ (n / (8 ρ))`. -/
theorem nonnegRank_shifted_udisj (M : Matrix (Finset α) (Finset α) ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hM0 : ∀ a b, 0 ≤ M a b) (h0 : ∀ a b, Disjoint a b → M a b = ρ)
    (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = ρ - 1) (r : ℕ) (hr : nonnegRank M ≤ r) :
    (2 : ℝ) ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r := by
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    have hz : nonnegRank M = 0 := le_antisymm (by simpa using hr) zero_le
    have hM : M = 0 := (nonnegRank_small M).1.mp hz
    have h00 := h0 ∅ ∅ (Finset.disjoint_empty_left _)
    rw [hM] at h00
    simp only [Matrix.zero_apply] at h00
    linarith
  set M' : Matrix (Finset α) (Finset α) ℝ := fun a b => ρ⁻¹ * M a b * 1 with hM'
  have hr' : nonnegRank M' ≤ r :=
    (nonnegRank_scale M (fun _ => ρ⁻¹) (fun _ => 1) (fun _ => (inv_pos.mpr hρ).le)
      fun _ => zero_le_one).trans hr
  have hci := commonInfo_udisj M' (1 / ρ)
    (fun a b => mul_nonneg (mul_nonneg (inv_pos.mpr hρ).le (hM0 a b)) zero_le_one)
    (fun a b h => by
      simp only [hM']
      rw [h0 a b h]
      field_simp)
    (fun a b h => by
      simp only [hM']
      rw [h1 a b h]
      field_simp)
  have hlog := commonInfo_le_log_rank M' (udisjCondition α) udisjCondition_nonneg r hr'
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have h2 : (0 : ℝ) < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) := rpow_pos_of_pos two_pos _
  rw [← log_le_log_iff h2 hrpos, log_rpow two_pos]
  have e : (Fintype.card α : ℝ) / (8 * ρ) * log 2 = log 2 * (1 / ρ) * Fintype.card α / 8 := by
    field_simp
  rw [e]
  exact hci.trans hlog

/-- **Between the correlation polytope and the dilates of its relaxation.** For `ρ ≥ 1` every
polyhedron between the correlation polytope of an `n`-element set and the dilate by `ρ` of its
relaxation has extension complexity at least `2 ^ (n / (8 ρ)) - 1`. -/
theorem xcPair_cor_dilate (ρ : ℝ) (hρ : 1 ≤ ρ) (r : ℕ)
    (h : xcPair (corPolytope α) (ρ • corRelaxation α) ≤ r) :
    (2 : ℝ) ^ ((Fintype.card α : ℝ) / (8 * ρ)) ≤ r + 1 := by
  have hρ0 : 0 < ρ := by linarith
  rw [(cor_dilate ρ hρ0).2.2] at h
  have h2 : nonnegRank (fun a b => udisjMatrix α a b + (ρ - 1) : Matrix (Finset α) (Finset α) ℝ) ≤
      ((r + 1 : ℕ) : ℕ∞) :=
    ((lpRank_bounds _).2).trans (by
      push_cast
      exact add_le_add_left h 1)
  have h3 := nonnegRank_shifted_udisj _ ρ hρ0
    (fun a b => add_nonneg (udisjMatrix_nonneg a b) (by linarith))
    (fun a b hab => by rw [udisjMatrix_of_disjoint hab]; ring)
    (fun a b hab => by
      unfold udisjMatrix
      rw [hab]
      simp)
    (r + 1) h2
  exact_mod_cast h3

end Proof

end Lemmata.CommonInfoUDISJ

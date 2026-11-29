module

public import Lemmata.NesterovExactRate.NAGRelativeCycles
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Finite stair walks prove the missing cycle-to-potential implication.
The ascending leg has u edges of length t; the descending leg has t edges
of length u. Their geometric sums force every lower lag bound below every
upper lag bound. No infinite-path or finite-grid completeness assumption. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace NAGRelative

/-- Convert the cyclic Fin convention to any finite closed natural-indexed walk. -/
theorem nonnegative_closed_path (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (ν : ProbabilityMeasure Angle) (hc : ∀ γ : Cycle, 0 ≤ cycleMoment s q γ ν)
    (p : ℕ → ℕ) (N : ℕ) (hN : 0 < N) (hp : p N = p 0) :
    0 ≤ ∑ k ∈ Finset.range N, averageEdge s q ν (p k) (p (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have h := hc ⟨m, fun k ↦ p k.val⟩
  rw [cycleMoment_eq_sum_averageEdge s q hs hq] at h
  rw [← Fin.sum_univ_eq_sum_range]
  convert h using 1
  apply Finset.sum_congr rfl
  intro k hk
  have hv : ((k + 1 : Fin (m + 1)) : ℕ) = (k.val + 1) % (m + 1) := by
    simp [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  dsimp only
  rw [hv]
  by_cases hlt : k.val + 1 < m + 1
  · rw [Nat.mod_eq_of_lt hlt]
  · have he : k.val + 1 = m + 1 := by omega
    rw [he, Nat.mod_self, hp]

/-- The explicit stair walk starts and ends at zero. -/
def stairPath (t u k : ℕ) : ℕ := if k ≤ u then k * t else (u + t - k) * u

theorem stairPath_up (t u k : ℕ) (hk : k ≤ u) : stairPath t u k = k * t := by
  simp [stairPath, hk]

theorem stairPath_down (t u j : ℕ) (hj : j ≤ t) :
    stairPath t u (u + j) = (t - j) * u := by
  by_cases hj0 : j = 0
  · simp [hj0, stairPath, Nat.mul_comm]
  · simp only [stairPath, ite_eq_right (show ¬ u + j ≤ u by omega),
      show u + t - (u + j) = t - j by omega]

theorem stairPath_cost (s q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (t u : ℕ) :
    (∑ k ∈ Finset.range (u + t), averageEdge s q ν (stairPath t u k) (stairPath t u (k+1))) =
      (∑ k ∈ Finset.range u, (q ^ t) ^ k) * averageEdge s q ν 0 t +
      (∑ k ∈ Finset.range t, (q ^ u) ^ k) * averageEdge s q ν u 0 := by
  rw [Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < u := Finset.mem_range.mp hk
    rw [stairPath_up t u k (by omega), stairPath_up t u (k + 1) (by omega)]
    have he : (k + 1) * t = t + k * t := by ring
    rw [he]
    simpa only [zero_add, pow_mul, Nat.mul_comm] using averageEdge_shift s q hq ν 0 t (k*t)
  · rw [← Finset.sum_range_reflect (fun k ↦ (q ^ u) ^ k) t, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < t := Finset.mem_range.mp hk
    rw [stairPath_down t u k (by omega), show u + k + 1 = u + (k + 1) by omega,
      stairPath_down t u (k + 1) (by omega)]
    have he : t - k = 1 + (t - 1 - k) := by omega
    have he' : t - (k + 1) = t - 1 - k := by omega
    rw [he, he', Nat.add_mul, one_mul]
    simpa only [zero_add, pow_mul, Nat.mul_comm] using
      averageEdge_shift s q hq ν u 0 ((t - 1 - k) * u)

/-- Every lower lag bound is below every upper lag bound, from one finite walk. -/
theorem cycle_lower_le_upper (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (hc : ∀ γ : Cycle, 0 ≤ cycleMoment s q γ ν)
    (t u : ℕ) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    -averageEdge s q ν u 0 / (1 - q ^ u) ≤ averageEdge s q ν 0 t / (1 - q ^ t) := by
  have hp : stairPath t u (u + t) = stairPath t u 0 := by
    simp [stairPath, show ¬ u + t ≤ u by omega]
  have h := nonnegative_closed_path s q hs hq ν hc (stairPath t u) (u+t) (by omega) hp
  rw [stairPath_cost s q hq.le ν t u] at h
  have hdt := lag_denominator_pos q hq.le hq1 t ht
  have hdu := lag_denominator_pos q hq.le hq1 u hu
  have hN := lag_denominator_pos q hq.le hq1 (t*u) (by nlinarith)
  have htgeom : (∑ k ∈ Finset.range u, (q ^ t) ^ k) = (1 - q ^ (t*u)) / (1 - q ^ t) := by
    apply (eq_div_iff (ne_of_gt hdt)).mpr
    simpa only [pow_mul] using geom_sum_mul_neg (q ^ t) u
  have hugeom : (∑ k ∈ Finset.range t, (q ^ u) ^ k) = (1 - q ^ (t*u)) / (1 - q ^ u) := by
    apply (eq_div_iff (ne_of_gt hdu)).mpr
    simpa only [← pow_mul, Nat.mul_comm] using geom_sum_mul_neg (q ^ u) t
  rw [htgeom, hugeom] at h
  have hh : 0 ≤ (1 - q ^ (t*u)) *
      (averageEdge s q ν 0 t / (1 - q ^ t) + averageEdge s q ν u 0 / (1 - q ^ u)) := by
    convert h using 1
    ring
  have hh' := nonneg_of_mul_nonneg_right hh hN
  rw [neg_div]
  linarith

/-- Exact all-cycle/all-lag equivalence for the frozen probability and edge definitions. -/
theorem all_cycles_iff_all_lags (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) :
    (∀ n : ℕ, ∀ v : Fin (n+1) → ℕ,
      0 ≤ ∫ θ, cycleCost s q n v θ ∂(ν : Measure Angle)) ↔
      ∃ φ : ℝ, allLags s q ν φ := by
  constructor
  · intro hc
    have hc' : ∀ γ : Cycle, 0 ≤ cycleMoment s q γ ν := fun γ ↦ hc γ.1 γ.2
    let A : Set ℝ := {a | ∃ u : ℕ, 1 ≤ u ∧ a = -averageEdge s q ν u 0 / (1-q^u)}
    have hne : A.Nonempty := ⟨-averageEdge s q ν 1 0 / (1-q^1), 1, le_rfl, rfl⟩
    have hbound : ∀ t : ℕ, 1 ≤ t → ∀ a ∈ A, a ≤ averageEdge s q ν 0 t / (1-q^t) := by
      intro t ht a ha
      obtain ⟨u, hu, rfl⟩ := ha
      exact cycle_lower_le_upper s q hs hq hq1 ν hc' t u ht hu
    have hb : BddAbove A := ⟨_, hbound 1 le_rfl⟩
    refine ⟨sSup A, ?_⟩
    intro t ht
    exact ⟨le_csSup hb ⟨t, ht, rfl⟩, csSup_le hne (hbound t ht)⟩
  · rintro ⟨φ, hφ⟩ n v
    exact allLags_nonnegative_cycles s q hs hq hq1 ν φ hφ ⟨n, v⟩

/-- The prior probability/separation proof now has its actual all-lag infeasibility input. -/
theorem infeasible_has_finite_strict_separator (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hq1 : q < 1) (hbad : ¬ Feasible s q) :
    ∃ N : ℕ, ∃ len : Fin N → ℕ, ∃ v : (j : Fin N) → Fin (len j + 1) → ℕ,
      ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ θ : Angle, (∑ j : Fin N, w j * cycleCost s q (len j) (v j) θ) ≤ -ε := by
  have hc : ¬ ∃ ν : ProbabilityMeasure Angle, ∀ γ : Cycle, 0 ≤ cycleMoment s q γ ν := by
    rintro ⟨ν, hν⟩
    obtain ⟨φ, hφ⟩ := (all_cycles_iff_all_lags s q hs hq hq1 ν).mp (fun n v ↦ hν ⟨n,v⟩)
    exact hbad ⟨hq, hq1, ν, φ, hφ⟩
  obtain ⟨t, w, ε, hw, hε, hsep⟩ := cycle_infeasible_has_finite_separator s q hs hq hq1 hc
  let e := Fintype.equivFin t
  refine ⟨Fintype.card t, (fun j ↦ (e.symm j).val.1), (fun j ↦ (e.symm j).val.2),
    (fun j ↦ w (e.symm j)), (fun j ↦ hw _), ε, hε, ?_⟩
  intro θ
  convert hsep θ using 1
  exact Fintype.sum_equiv e.symm _ _ (fun j ↦ rfl)

end NAGRelative

end

end Lemmata.NesterovExactRate

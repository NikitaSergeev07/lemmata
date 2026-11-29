module

public import Lemmata.NesterovExactRate.NAGRelativeScaledSupply

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Causal realization of every signed crossing window by the frozen FIR rows.
Finite hard supplies are proved. This does NOT yet supply the full multiplier
contract: Fourier identification, summability and the soft IQC remain open. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper

theorem cycle_vertex_le_radius (γ : Cycle) (j : Fin (γ.1+1)) : γ.2 j ≤ radius γ :=
  Finset.le_sup (f := γ.2) (Finset.mem_univ j)

/-- Natural subtraction is safe only after the proved maximum-vertex bound. -/
theorem delay_at_cycle_vertex {d : ℕ} (γ : Cycle) (u : Seq d) (k : ℕ)
    (j : Fin (γ.1+1)) (i : Fin d) :
    delay u (radius γ-γ.2 j) k i = realZero u ((k : ℤ)-radius γ+γ.2 j) i := by
  have hj := cycle_vertex_le_radius γ j
  by_cases hk : radius γ-γ.2 j ≤ k
  · have ht : 0 ≤ (k : ℤ)-radius γ+γ.2 j := by omega
    have hn : ((k : ℤ)-radius γ+γ.2 j).toNat = k-(radius γ-γ.2 j) := by omega
    simp only [delay, realZero, hk, ht, ite_true, hn]
  · have ht : ¬0 ≤ (k : ℤ)-radius γ+γ.2 j := by omega
    simp only [delay, realZero, hk, ht, ite_false]

theorem fir_supply_eq_local (s q : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d) (k : ℕ) :
    firSupply s q γ u w k = localSupply s q γ u w ((k : ℤ)-radius γ) := by
  simp only [firSupply, firRows, localSupply, delay_at_cycle_vertex]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem delay_prefix_eq {d : ℕ} (u v : Seq d) (l k : ℕ)
    (h : ∀ n ≤ k, u n = v n) : delay u l k = delay v l k := by
  funext i
  unfold delay
  split
  · exact congrArg (fun w : SignalAnalysis.Vector d ↦ w i) (h _ (Nat.sub_le _ _))
  · rfl

theorem fir_rows_prefix_eq (q : ℝ) {d : ℕ} (γ : Cycle) (u w u' w' : Seq d) (k : ℕ)
    (h : ∀ n ≤ k, u n = u' n ∧ w n = w' n) :
    firRows q γ u w k = firRows q γ u' w' k := by
  apply Prod.ext
  · funext j i
    dsimp only [firRows]
    rw [delay_prefix_eq u u' _ k (fun n hn ↦ (h n hn).1)]
  · funext j i
    dsimp only [firRows]
    rw [delay_prefix_eq w w' _ k (fun n hn ↦ (h n hn).2)]

/-- Every finite hard-supply prefix is nonnegative, including early crossing
windows and N=0. Nonnegative separator weights suffice; no separation is needed. -/
theorem actual_finite_hard_supply (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (S : SeparatorData) (hS : ∀ γ, 0 ≤ S.weight γ) (a : Instance (s^2))
    (tau : ℝ) (hτ : tau ∈ Set.Icc (0 : ℝ) 1) (u : Seq a.d) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range N, weightedSupply s q S u
      (SignalAnalysis.scaled tau (centeredScaledGradient a q) u) k := by
  apply Finset.sum_nonneg
  intro k _
  apply Finset.sum_nonneg
  intro γ _
  apply mul_nonneg (hS γ)
  rw [fir_supply_eq_local]
  exact actual_scaled_local_supply_nonneg s q hs hq a u γ.val _ tau hτ

end NAGRelative

end

end Lemmata.NesterovExactRate

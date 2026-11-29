module

public import Lemmata.NesterovExactRate.NAGRelativeMultiplier
public import Lemmata.NesterovExactRate.NAGRelativeFocusedFourierExistence

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Absolute summability of the actual finite-delay supplies for L2 signals.
The zero extension and causal delay agree at every signed index. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem delay_l2 {d : ℕ} (u : Seq d) (hu : InL2 u) (l : ℕ) : InL2 (delay u l) := by
  apply (summable_nat_add_iff l).mp
  simpa only [InL2, delay, Nat.le_add_left, ite_true, Nat.add_sub_cancel_right] using hu

theorem delay_zero_extend {d : ℕ} (u : Seq d) (l : ℕ) (t : ℤ) (i : Fin d) :
    SourceFourier.zeroExtend (delay u l) t i = SourceFourier.zeroExtend u (t-l) i := by
  by_cases ht : 0 ≤ t
  · by_cases hl : l ≤ t.toNat
    · have ht' : 0 ≤ t-(l : ℤ) := by omega
      have hn : (t-(l : ℤ)).toNat = t.toNat-l := by omega
      simp only [SourceFourier.zeroExtend, ht, ht', ite_true, delay, hl, hn]
    · have ht' : ¬0 ≤ t-(l : ℤ) := by omega
      simp only [SourceFourier.zeroExtend, ht, ite_true, delay, hl, ht', ite_false,
        Complex.ofReal_zero]
  · have ht' : ¬0 ≤ t-(l : ℤ) := by omega
    simp only [SourceFourier.zeroExtend, ht, ht', ite_false]

theorem delay_product_summable {d : ℕ} (u w : Seq d) (hu : InL2 u) (hw : InL2 w)
    (l m : ℕ) (i : Fin d) :
    Summable (fun n ↦ |delay u l n i*delay w m n i|) := by
  have ha := SourceFourier.coord_summable (delay_l2 u hu l) i
  have hb := SourceFourier.coord_summable (delay_l2 w hw m) i
  apply ((ha.add hb).div_const 2).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
  intro n
  rw [abs_mul]
  nlinarith only [sq_nonneg (|delay u l n i|-|delay w m n i|),
    sq_abs (delay u l n i), sq_abs (delay w m n i)]

theorem fir_supply_summable_abs (s q : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d)
    (hu : InL2 u) (hw : InL2 w) : Summable (fun k ↦ |firSupply s q γ u w k|) := by
  apply Summable.abs
  apply summable_sum
  intro j _
  apply summable_sum
  intro i _
  let l := radius γ-γ.2 j
  let m := radius γ-γ.2 (j+1)
  let A := Real.sqrt q^γ.2 j
  let B := Real.sqrt q^γ.2 (j+1)
  have h1 := (delay_product_summable u w hu hw l l i).of_abs.mul_left (A^2)
  have h2 := (delay_product_summable u w hu hw l m i).of_abs.mul_left (A*B)
  have h3 := (delay_product_summable w w hw hw l l i).of_abs.mul_left (c s*A^2)
  have h4 := (delay_product_summable w w hw hw l m i).of_abs.mul_left (c s*A*B)
  convert (h1.sub h2).sub h3 |>.add h4 using 1
  funext k
  dsimp only [firRows, l, m, A, B]
  ring

theorem weighted_supply_summable_abs (s q : ℝ) (S : SeparatorData) {d : ℕ}
    (u w : Seq d) (hu : InL2 u) (hw : InL2 w) :
    Summable (fun k ↦ |weightedSupply s q S u w k|) := by
  apply Summable.abs
  apply summable_sum
  intro γ _
  exact (fir_supply_summable_abs s q γ.val u w hu hw).of_abs.mul_left (S.weight γ)

end NAGRelative

end

end Lemmata.NesterovExactRate

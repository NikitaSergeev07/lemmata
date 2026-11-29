module

public import Lemmata.NesterovExactRate.NAGRelativeSpliceInterpolation

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Identify the frozen splice as the actual NAG trajectory of every interpolant
of its full countable data. Initialization, query indexing, and the objective's
actual gradient are all kept explicit. -/
noncomputable section
namespace NAGRelative
open FocusedLower

theorem spliceX_zero (s q B : ℝ) (A : Atoms) :
    spliceX s q B A 0 = join 1 (spliceScale s B • prefixX s q A) := by
  simp [spliceX, bufferU, bufferState]

theorem spliceX_succ (s q B : ℝ) (A : Atoms) (n : ℕ) :
    spliceX s q B A (n+1) =
      join (bufferU s (n+1)) (spliceScale s B • tailX s q A (n+1)) := by
  simp only [spliceX, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
    Nat.cast_add, Nat.cast_one]

theorem splice_query_zero (s q φ B : ℝ) (A : Atoms) :
    (spliceSamples s q φ B A 1).y = spliceX s q B A 0 := by
  rw [spliceX_zero]
  rfl

theorem splice_query_succ (s q φ B : ℝ) (hs : 1 < s) (hq : 0 < q)
    (A : Atoms) (n : ℕ) :
    (spliceSamples s q φ B A (n+2)).y = spliceX s q B A (n+1) +
      momentum s • (spliceX s q B A (n+1)-spliceX s q B A n) := by
  cases n with
  | zero =>
    rw [spliceX_succ, spliceX_zero, join_sub, join_smul, join_add]
    change join (bufferY s 1) (spliceScale s B • (tailSample s q φ A 1).y) = _
    congr 1
    · rw [bufferY_succ, (buffer_initial_values s).2.1]
      ring
    · rw [(prefix_dynamics_identities s q φ hs A).2]
      norm_num only [Nat.cast_zero, zero_add]
      module
  | succ n =>
    rw [spliceX_succ, spliceX_succ, join_sub, join_smul, join_add]
    change join (bufferY s (n+2))
      (spliceScale s B • (tailSample s q φ A ((n : ℤ)+2)).y) = _
    congr 1
    · rw [bufferY_succ]
      ring
    · have ht := tail_query_identity s q φ hs hq A ((n : ℤ)+2)
      have hi : (n : ℤ)+2-1 = (n : ℤ)+1 := by omega
      rw [hi] at ht
      rw [ht]
      norm_num only [Nat.cast_add, Nat.cast_one, add_assoc]
      module

theorem buffer_sample_step (s v : ℝ) (hs : 1 < s) :
    v-(1/s^2)*(bufferCurvature s*v) = bufferA s*v := by
  have hn : s ≠ 0 := by linarith
  unfold bufferCurvature
  field_simp
  ring

/-- Every update uses the sample at physical time n, whose list index is n+1. -/
theorem splice_data_step (s q φ B : ℝ) (hs : 1 < s) (A : Atoms) (n : ℕ) :
    spliceX s q B A (n+1) = (spliceSamples s q φ B A (n+1)).y -
      (1/s^2) • (spliceSamples s q φ B A (n+1)).g := by
  cases n with
  | zero =>
    rw [spliceX_succ]
    change _ = join 1 (spliceScale s B • (prefixSample s q A).y) -
      (1/s^2) • join (bufferCurvature s*1) (spliceScale s B • (prefixSample s q A).g)
    rw [join_smul, join_sub, buffer_sample_step s 1 hs,
      (buffer_initial_values s).2.2.2.1, mul_one]
    congr 1
    norm_num only [Nat.cast_zero, zero_add]
    rw [← (prefix_dynamics_identities s q φ hs A).1]
    module
  | succ n =>
    rw [spliceX_succ]
    change _ = join (bufferY s (n+1))
        (spliceScale s B • (tailSample s q φ A ((n : ℤ)+1)).y) -
      (1/s^2) • join (bufferCurvature s*bufferY s (n+1))
        (spliceScale s B • (tailSample s q φ A ((n : ℤ)+1)).g)
    rw [join_smul, join_sub, buffer_sample_step s _ hs, bufferU_succ]
    congr 1
    have ht := tail_gradient_step s q φ hs A ((n : ℤ)+1)
    simp only [Nat.cast_add, Nat.cast_one]
    rw [ht]
    module

/-- The state identity is proved against the actual interpolant, not a supplied
trajectory or oracle. It is universal over every matching full-data objective. -/
theorem splice_state_identity (s q φ B : ℝ) (hs : 1 < s) (hq : 0 < q) (A : Atoms)
    (F : Space (modeDimension A+1) → ℝ) (hF : Interpolates s (spliceSamples s q φ B A) F)
    (hX : spliceX s q B A 0 ≠ 0) (n : ℕ) :
    state (spliceInstance s q φ B A F hF hX) (n+1) =
      (spliceX s q B A n, spliceX s q B A (n+1)) := by
  dsimp only [spliceInstance]
  induction n with
  | zero =>
    rw [state, state]
    simp only [sub_self, smul_zero, add_zero]
    apply Prod.ext
    · rfl
    · have hd := splice_data_step s q φ B hs A 0
      rw [← (hF.2 1).2, splice_query_zero] at hd
      exact hd.symm
  | succ n ih =>
    rw [state, ih]
    simp only [beta_sq_eq_momentum s (by linarith : 0 ≤ s)]
    apply Prod.ext
    · rfl
    · dsimp only
      rw [← splice_query_succ s q φ B hs hq A n, (hF.2 (n+2)).2]
      exact (splice_data_step s q φ B hs A (n+1)).symm

/-- Exact saved D06 actual-trajectory contract. The full-data interpolant and
nonzero initialization are inputs already produced by the preceding contract. -/
theorem splice_is_actual_trajectory : FocusedLower.SpliceIsActualTrajectory := by
  intro s q φ hs hgap _hq1 _ν _hν A _hA B _hB F hF hX
  have hq : 0 < q := (sq_nonneg (1-1/s)).trans_lt hgap
  dsimp only [spliceInstance]
  constructor
  · intro n
    cases n with
    | zero => rfl
    | succ n => exact congrArg Prod.snd (splice_state_identity s q φ B hs hq A F hF hX n)
  · intro n
    cases n with
    | zero =>
      simp only [state, sub_self, smul_zero, add_zero]
      exact (splice_query_zero s q φ B A).symm
    | succ n =>
      have hi := splice_state_identity s q φ B hs hq A F hF hX n
      dsimp only [spliceInstance] at hi
      rw [hi, beta_sq_eq_momentum s (by linarith)]
      exact (splice_query_succ s q φ B hs hq A n).symm

end NAGRelative

end

end Lemmata.NesterovExactRate

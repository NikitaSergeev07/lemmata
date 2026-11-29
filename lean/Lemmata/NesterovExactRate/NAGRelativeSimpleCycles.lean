module

public import Lemmata.NesterovExactRate.NAGRelativeWalkDecomposition
public import Lemmata.NesterovExactRate.NAGRelativeAnalyticBounds

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Every frozen cycle cost is a finite sum of nonnegative-index shifts of simple
cycles anchored at zero. The decomposition is independent of s, q, and angle.
Only the explicit q^shift coefficients depend on q; they are positive for q>0. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedLower

/-- Subtract the least vertex; this preserves injectivity and exposes the exact shift. -/
theorem simple_cycle_anchor (n : ℕ) (v : Fin (n+1) → ℕ) (hn : 1 ≤ n)
    (hv : Function.Injective v) :
    ∃ m : ℕ, ∃ γ : Cycle, SimpleAtZero γ ∧
      ∀ s q : ℝ, 0 ≤ q → ∀ θ : Angle,
        cycleCost s q n v θ = q^m * cycleCost s q γ.1 γ.2 θ := by
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let m := v i
  have hm (k : Fin (n+1)) : m ≤ v k := hmin k (Finset.mem_univ _)
  let γ : Cycle := ⟨n, fun k ↦ v k - m⟩
  refine ⟨m, γ, ⟨hn, ?_, i, by simp [γ, m]⟩, ?_⟩
  · intro k j h
    apply hv
    have hk := hm k
    have hj := hm j
    change v k - m = v j - m at h
    omega
  · intro s q hq θ
    change (∑ k : Fin (n+1), edge s q (v k) (v (k+1)) θ) =
      q^m * ∑ k : Fin (n+1), edge s q (v k-m) (v (k+1)-m) θ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simpa only [Nat.sub_add_cancel (hm k), Nat.sub_add_cancel (hm (k+1))] using
      edge_shift s q hq (v k-m) (v (k+1)-m) m θ

/-- Convert one simple nontrivial list to the frozen Fin cycle representation. -/
theorem simple_list_anchor (l : List ℕ) (hl : 2 ≤ l.length) (hd : l.Nodup) :
    ∃ m : ℕ, ∃ γ : Cycle, SimpleAtZero γ ∧
      ∀ s q : ℝ, 0 ≤ q → ∀ θ : Angle,
        closedListSum (fun i j ↦ edge s q i j θ) l =
          q^m * cycleCost s q γ.1 γ.2 θ := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    obtain ⟨m, γ, hγ, he⟩ := simple_cycle_anchor l.length (a :: l).get
      (by simpa using hl) (List.nodup_iff_injective_get.mp hd)
    refine ⟨m, γ, hγ, ?_⟩
    intro s q hq θ
    have hc := closedListSum_ofFn (fun i j ↦ edge s q i j θ) l.length (a :: l).get
    rw [List.ofFn_get] at hc
    exact hc.trans (he s q hq θ)

theorem simple_lists_anchor (C : List (List ℕ))
    (hC : ∀ c ∈ C, 2 ≤ c.length ∧ c.Nodup) :
    ∃ D : List (ℕ × Cycle), (∀ d ∈ D, SimpleAtZero d.2) ∧
      ∀ s q : ℝ, 0 ≤ q → ∀ θ : Angle,
        (C.map (closedListSum (fun i j ↦ edge s q i j θ))).sum =
          (D.map (fun d ↦ q^d.1 * cycleCost s q d.2.1 d.2.2 θ)).sum := by
  induction C with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons c C ih =>
    obtain ⟨m, γ, hγ, he⟩ := simple_list_anchor c (hC c (by simp)).1 (hC c (by simp)).2
    obtain ⟨D, hD, hsum⟩ := ih (fun l hl ↦ hC l (List.mem_cons_of_mem _ hl))
    refine ⟨(m, γ) :: D, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hγ
      · exact hD d hd
    · intro s q hq θ
      simp only [List.map_cons, List.sum_cons]
      rw [he s q hq θ, hsum s q hq θ]

/-- Actual pointwise finite decomposition, simultaneous in all parameters/angles.
The list can be empty for a walk consisting only of self-loops. -/
theorem cycle_shifted_simple_decomposition (γ : Cycle) :
    ∃ D : List (ℕ × Cycle), (∀ d ∈ D, SimpleAtZero d.2) ∧
      ∀ s q : ℝ, 0 ≤ q → ∀ θ : Angle,
        cycleCost s q γ.1 γ.2 θ =
          (D.map (fun d ↦ q^d.1 * cycleCost s q d.2.1 d.2.2 θ)).sum := by
  obtain ⟨C, hC, he⟩ := closedList_decomposition (List.ofFn γ.2)
  obtain ⟨D, hD, hsum⟩ := simple_lists_anchor C hC
  refine ⟨D, hD, ?_⟩
  intro s q hq θ
  rw [← hsum s q hq θ, ← he _ (fun a ↦ by simp [edge])]
  simpa only [cycleCost] using
    (closedListSum_ofFn (fun i j ↦ edge s q i j θ) γ.1 γ.2).symm

end NAGRelative

end

end Lemmata.NesterovExactRate

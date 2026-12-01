module

public import Lemmata.FWPivoting.Run
public import Lemmata.FrankWolfe.Polytope.ActiveSet

@[expose] public section

/-!
# States and updates as weighted active sets

The weights of the update of the underlying algorithm, positive exactly on `T` and lifting to `ỹ`,
are a weighted active set of `y` in the sense of the core: the lifted sum has rows `1, …, n` equal
to `∑ β_s s` and row `n+2` equal to `∑ β_s`. The initial basis has a single vertex column, the lift
of `x₀`, and Theorem 4.2 keeps every new active set inside the support of the update together with
the previous active set; so along a run whose updates use points of `V`, the active sets stay in
`V`, and every state is a weighted active set over `V`.
-/

namespace Lemmata.FWPivoting

open Matrix Lemmata.FrankWolfe

variable {n : ℕ}

/-- The initial basis has the single active point `x₀`. -/
theorem activeSet_initBasis (x0 : Fin n → ℝ) : activeSet (initBasis x0) = {x0} := by
  classical
  have hrowA : ∀ c : Fin (n + 2), initBasis x0 (rowA n) c = if (c : ℕ) = 0 then 0 else 1 := by
    intro c
    by_cases hc : (c : ℕ) = 0
    · simp [initBasis, hc, ext_rowA]
    · simp [initBasis, hc, rowA]
  have hcol0 : dec (column (initBasis x0) 0) = x0 := by
    funext j
    simp [dec, column, initBasis, ext]
  ext s
  rw [mem_activeSet, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [hrowA] at hi
    have hi0 : (i : ℕ) = 0 := by
      by_contra h0
      simp only [h0, ↓reduceIte] at hi
      exact one_ne_zero hi
    rw [show i = 0 from Fin.ext hi0, hcol0]
  · rintro rfl
    exact ⟨0, by rw [hrowA]; simp, hcol0⟩

namespace Proof

theorem update_weighted : UpdateWeighted := by
  classical
  intro n β T y V hTV
  constructor
  · rintro ⟨hβ0, hβT, hy⟩
    obtain ⟨h1, h2⟩ := sum_smul_ext_eq (p := fun s => s) hy
    refine ⟨⟨hTV, hβ0, fun s hs => ?_, h1, h2.symm⟩, fun s hs => (hβT s).2 hs⟩
    exact le_antisymm (not_lt.1 fun hp => hs ((hβT s).1 hp)) (hβ0 s)
  · rintro ⟨hw, hpos⟩
    refine ⟨IsWeightedState.nonneg hw, fun s => ⟨fun hp => ?_, hpos s⟩, ?_⟩
    · by_contra hs
      rw [IsWeightedState.supp hw s hs] at hp
      exact lt_irrefl 0 hp
    · funext i
      have h := sum_smul_ext_apply T β (fun s => s) i
      rw [h, ← IsWeightedState.rep hw, IsWeightedState.sum hw]
      rfl

theorem pm_weighted_states : PMWeightedStates := by
  intro n x β T M lam V hrun hx0 hTV
  have hP := pm_properties n x β T M lam hrun
  have hsub : ∀ t, activeSet (M t) ⊆ V := by
    intro t
    induction t with
    | zero =>
      rw [hrun.1, activeSet_initBasis]
      exact Finset.singleton_subset_iff.2 hx0
    | succ t ih => exact (hP t).2.2.trans (Finset.union_subset (hTV t) ih)
  intro t
  obtain ⟨hpos, hw⟩ := state_representation n (M t) (lam t) (x t) (hP t).1
  exact ⟨hw V (hsub t), hpos, (hP t).2.1⟩

end Proof

end Lemmata.FWPivoting

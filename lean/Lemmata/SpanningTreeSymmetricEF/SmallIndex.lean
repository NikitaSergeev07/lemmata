module

public import Lemmata.SpanningTreeSymmetricEF.Assumptions
public import Lemmata.SmallIndex.Main

@[expose] public section

/-!
# The small-index criterion holds

The criterion that the lower bounds for symmetric linear programs take as a hypothesis is the
case `k = 3` of the theorem on subgroups of small index in the symmetric group, which is proved
in the entry `Lemmata.SmallIndex` for `4k ≤ n` and `n ≥ 10`.
-/

namespace Lemmata.SpanningTreeSymmetricEF

/-- For `n ≥ 13`, a subgroup of `S_n` of index less than `C(n, 3)` contains all even
permutations that fix pointwise some set with at most two points. -/
theorem smallIndexK3Criterion : SmallIndexK3Criterion where
  exists_alternating_pointwise_stabilizer := by
    intro n hn G hG
    obtain ⟨W, hW, -, hmem⟩ := SmallIndex.small_index_symmetric G 3
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; exact hG)
    exact ⟨W, by omega, fun g hg => hmem g hg.1 hg.2⟩

end Lemmata.SpanningTreeSymmetricEF

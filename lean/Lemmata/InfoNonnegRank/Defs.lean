module

public import Lemmata.CommonInfoUDISJ.Main

@[expose] public section

/-!
# Information-theoretic approximations of the nonnegative rank: definitions

The condition that the row set and the column set are disjoint.
-/

namespace Lemmata.InfoNonnegRank

/-- The **condition of disjointness**: the event that the row set `a` and the column set `b`
are disjoint. It has one value, with weight one at the disjoint pairs and zero elsewhere. -/
def disjointCondition (α : Type*) [DecidableEq α] : Unit → Matrix (Finset α) (Finset α) ℝ :=
  fun _ a b => if Disjoint a b then 1 else 0

end Lemmata.InfoNonnegRank

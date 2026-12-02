module

public import Lemmata.InfoNonnegRank.Defs

@[expose] public section

/-!
# The entropy mass, under the name of this entry

The entropy mass of a nonnegative vector is defined in the entry `extended-formulations-core`,
where the formula for the information of a seed is proved. Here it gets the name under which
this entry states its results.
-/

namespace Lemmata.InfoNonnegRank

/-- The **entropy mass** of a nonnegative vector: the entropy of the normalized vector times the
total mass, `∑ -x i log (x i) + (∑ x i) log (∑ x i)`. It is defined in the entry
`extended-formulations-core`. -/
noncomputable abbrev entropyMass {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ExtendedFormulations.entropyMass x

end Lemmata.InfoNonnegRank

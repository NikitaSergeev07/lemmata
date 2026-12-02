module

public import Lemmata.MatchingSymmetricSDP.Statement
public import Lemmata.MatchingSymmetricSDP.Proof.SumOfSquares

@[expose] public section

/-!
# The matching problem has no small symmetric SDP

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
/-- Perfect matchings with the same edges inside a small set are conjugate by an even permutation
that fixes the set pointwise. -/
theorem even_permutation : EvenPermutation := fun W _ _ h₁ h₂ hW h =>
  exists_even_perm_of_agreeOn W h₁ h₂ hW h

/-- The functions of a small invariant set of functions on the perfect matchings are juntas. -/
theorem matching_juntas : MatchingJuntas := fun k H hn hk hfin hcard hinv =>
  isJunta_of_invariant k H hn hk hfin hcard hinv

/-- A small symmetric SDP formulation of the matching problem gives sums of squares of juntas. -/
theorem symmetric_sdp_juntas : SymmetricSDPJuntas := fun ε k L P p w ρ hn hk hd hsdp U hU =>
  sumOfSquares_juntas ε k L P p w ρ hn hk hd hsdp U hU
-- DOCS_END_MAIN

end Lemmata.MatchingSymmetricSDP

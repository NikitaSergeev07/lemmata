module

public import Lemmata.MatchingSymmetricSDP.Statement
public import Lemmata.MatchingSymmetricSDP.Proof.SumOfSquares
public import Lemmata.MatchingSymmetricSDP.Proof.DerivationTheorem

@[expose] public section

/-!
# The matching problem has no small symmetric SDP

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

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

/-- Derivations from the matching constraints vanish at the perfect matchings. -/
theorem derivations_vanish : DerivationsVanish := fun _ _ _ _ hμ hF =>
  eval_of_mem_derivations hμ hF

/-- Derivations can be weakened, multiplied by polynomials and moved by permutations. -/
theorem derivation_rules : DerivationRules := fun S _ _ _ _ hF =>
  ⟨fun h => derivations_mono S h hF, fun hq => mul_mem_derivations hF hq,
    fun _ hσ => permPoly_mem_derivations hσ hF⟩

/-- Multiplying by the variable of a new edge raises the degree of a derivation by one. -/
theorem degree_increase : DegreeIncrease := fun _ _ _ _ _ ha hb hab hF =>
  mul_edgeVar_mem_derivations ha hb hab hF

/-- The symmetrization of a polynomial is congruent to a constant. -/
theorem symmetrization_constant : SymmetrizationConstant := fun S d _ hG hd =>
  symm_sub_const_mem S d hG hd

/-- A polynomial that vanishes on the perfect matchings of a clique has a derivation of degree
`2 deg F - 1`. -/
theorem derivation_theorem_clique : DerivationTheoremClique := fun S F hS hF hvan =>
  mem_derivations_of_eval_eq_zero F.totalDegree S hS F hF le_rfl hvan

/-- A polynomial that vanishes on the perfect matchings of the complete graph has a derivation of
degree `2 deg F - 1`. -/
theorem derivation_theorem : DerivationTheorem := fun {V} _ _ F hV hvan => by
  refine mem_derivations_of_eval_eq_zero F.totalDegree Finset.univ
    (by rwa [Finset.card_univ]) F ?_ le_rfl fun μ hμ => hvan μ ⟨hμ.1, fun v =>
      (hμ.2.1 v (Finset.mem_univ v)).2⟩
  have h : edgesIn (Finset.univ : Finset V) = (Set.univ : Set (Edge V)) :=
    Set.eq_univ_of_forall fun e x _ => Finset.mem_univ x
  rw [h, MvPolynomial.supported_univ]
  exact Algebra.mem_top
-- DOCS_END_MAIN

end Lemmata.MatchingSymmetricSDP

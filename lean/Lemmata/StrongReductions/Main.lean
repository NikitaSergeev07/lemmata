module

public import Lemmata.StrongReductions.Statement
public import Lemmata.StrongReductions.Proof.Reduction
public import Lemmata.StrongReductions.Proof.Regular

public section

namespace Lemmata.StrongReductions

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem fcFrac_spec : FcFracSpec := fun τ hτ valn vald C Sd r => by
  rw [Proof.fcFracLP_eq hτ, Proof.fcFracSDP_eq hτ]
  exact ⟨Proof.lpRank_fractionalSlack_le_iff hτ valn vald C Sd r,
    Proof.sdpRank_fractionalSlack_le_iff hτ valn vald C Sd r⟩

theorem fractional_factorization : FractionalFactorization := fun _ hτ valn vald C Sd =>
  ⟨Proof.fcFracLP_eq hτ valn vald C Sd, Proof.fcFracSDP_eq hτ valn vald C Sd⟩

theorem fractional_reduction : FractionalReduction :=
  fun _ _ hτ₁ hτ₂ valn₁ vald₁ C₁ Sd₁ valn₂ vald₂ C₂ Sd₂ inst sol Nn₁ Nd₁ Nn₂ Nd₂ h =>
    Proof.fractional_reduction hτ₁ hτ₂ valn₁ vald₁ C₁ Sd₁ valn₂ vald₂ C₂ Sd₂ inst sol Nn₁ Nd₁
      Nn₂ Nd₂ h

theorem fractional_unit : FractionalUnit := fun τ hτ val C Sd => by
  rw [Proof.fcFracLP_eq hτ, Proof.fcFracSDP_eq hτ, (problem_factorization τ hτ val C Sd).1,
    (problem_factorization τ hτ val C Sd).2]
  exact ⟨Proof.lpRank_fractionalSlack_one τ val C Sd, Proof.sdpRank_fractionalSlack_one τ val C Sd⟩

theorem cycleMatchingGraph_regular : CycleMatchingGraphRegular := fun _ hm a =>
  Proof.ncard_neighborSet_cycleMatchingGraph hm a

theorem matching_reduction : MatchingToThreeRegular := fun m ε => Proof.fcMatchingOddSets_le m ε

theorem matching_threeRegular : MatchingThreeRegular := fun ε hε0 hε1 =>
  Proof.matching_threeRegular ε hε0 hε1

theorem matching_easy_guarantee : MatchingEasyGuarantee := fun G =>
  Proof.fcMatchingGraph_zero_le G
-- DOCS_END_MAIN

end Lemmata.StrongReductions

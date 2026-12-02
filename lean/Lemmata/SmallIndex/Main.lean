module

public import Lemmata.SmallIndex.Statement
public import Lemmata.SmallIndex.Proof.Main

public section

namespace Lemmata.SmallIndex

-- DOCS_BEGIN_MAIN
theorem commutator_threeCycle : CommutatorThreeCycle := fun _ _ _ h hx hy =>
  Proof.isThreeCycle_commutator h hx hy

theorem minimal_base : MinimalBase := fun _ _ _ hno hdisj hD hmin =>
  Proof.isBase_compl_of_minimal hno hdisj hD hmin

theorem bochert_relative : BochertRelative := fun _ _ hW hno =>
  ⟨Proof.card_mul_factorial_le hW hno, Proof.choose_mul_factorial_le_index hW hno⟩

theorem bochert_bound : BochertBound := fun _ hno =>
  Proof.factorial_le_index_of_no_threeCycle hno

theorem bochert_primitive : BochertPrimitive := fun _ hG hA =>
  Proof.factorial_le_index_of_isPreprimitive hG hA

theorem linked_equivalence : LinkedEquivalence := fun _ =>
  ⟨Proof.linked_refl, fun _ _ => Proof.linked_symm, fun _ _ _ => Proof.linked_trans,
    fun _ hg _ _ => Proof.linked_apply_iff hg⟩

theorem threeCycle_of_linked : ThreeCycleOfLinked := fun _ _ ht h =>
  Proof.mem_of_isThreeCycle_of_linked ht h

theorem even_of_threeCycles : EvenOfThreeCycles := fun _ _ h3 _ hg hfix =>
  Proof.mem_of_even_of_threeCycles h3 hg hfix

theorem alternating_of_linked : AlternatingOfLinked := fun _ W h _ hg hfix =>
  Proof.mem_of_even_of_threeCycles (W := W)
    (fun _ ht htfix => Proof.mem_of_isThreeCycle_of_linked ht fun x y hx hy =>
      h x y (fun hxW => hx (htfix x hxW)) (fun hyW => hy (htfix y hyW))) hg hfix

theorem card_le_of_blocks : BlockCount := fun _ _ b r s hW hpres hs hr =>
  Proof.card_le_of_blocks b r s hW hpres hs hr

theorem wreath_bound : WreathBound := fun _ _ hr hs => Proof.factorial_pow_mul_factorial_le hr hs

theorem invariant_set_index : InvariantSetIndex := fun _ _ hn hU =>
  Proof.choose_card_le_relIndex hn hU

theorem large_orbit : LargeOrbit := fun _ _ hn hk hidx => Proof.exists_large_orbit hn hk hidx

theorem binomial_bounds : BinomialBounds := fun _ _ hd hk h9 =>
  ⟨Proof.four_mul_choose_le_middle hd hk h9, Proof.two_mul_choose_le_factorial hd hk h9⟩

theorem small_index : SmallIndexSubgroups := fun _ _ hn hk hidx => Proof.small_index hn hk hidx

theorem small_index_symmetric : SmallIndexSymmetric := fun _ _ hn hk hidx =>
  Proof.small_index_symmetric hn hk hidx

theorem small_index_alternating : SmallIndexAlternating := fun H _ hn hk hidx =>
  Proof.small_index_alternating H hn hk hidx
-- DOCS_END_MAIN

end Lemmata.SmallIndex

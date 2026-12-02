module

public import Lemmata.VertexCoverLP.Proof.Host

@[expose] public section

/-!
# From one-free-bit constraint satisfaction to vertex cover and independent set

The reductions of the main theorem of the paper: a linear program that approximates vertex cover
on the host graph within a factor close to `2`, or independent set within a large constant factor,
gives a linear program of the same size for the one-free-bit constraint satisfaction problem with
completeness close to `1` and soundness close to `0`.
-/

namespace Lemmata.VertexCoverLP

open Finset Lemmata.ExtendedFormulations

variable {n k : ℕ}

/-- The value of an assignment in terms of the incompatible configurations. -/
theorem cspValue_eq_cover (C : Finset (OneFreeBit n k)) (hC : C.Nonempty) (x : Fin n → Bool) :
    cspValue C x = 2 - 1 / (C.card : ℝ) * ((coverOf x ∩ cloud C).card : ℝ) := by
  have hm : (0 : ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr hC)
  have h : ((coverOf x ∩ cloud C).card : ℝ) + (Set.ncard {P | P ∈ C ∧ Satisfies x P} : ℝ) =
      2 * C.card := by exact_mod_cast card_coverOf_inter_cloud x C
  unfold cspValue
  field_simp
  linarith

/-- The value of an assignment in terms of the compatible configurations. -/
theorem cspValue_eq_indep (C : Finset (OneFreeBit n k)) (x : Fin n → Bool) :
    cspValue C x = 1 / (C.card : ℝ) * ((indepOf x ∩ cloud C).card : ℝ) := by
  rw [card_indepOf_inter_cloud]
  unfold cspValue
  ring

/-- **From constraint satisfaction to vertex cover.** A linear program for vertex cover on the
host graph with approximation factor `(2 - s) / (2 - c)` gives a linear program of the same size
for the one-free-bit constraint satisfaction problem with completeness `c` and soundness `s`. -/
theorem fcOneFreeBit_le_fcVertexCover (n k : ℕ) {c s : ℝ} (hc : c < 2) (hs : s < 2) :
    fcOneFreeBit n k c s ≤ fcVertexCover (hostGraph n k) ((2 - s) / (2 - c)) := by
  refine (reduction_to_min
    (fun (C : {C : Finset (OneFreeBit n k) // C.Nonempty}) (x : Fin n → Bool) => cspValue C.1 x)
    (fun (W : Finset (HostVertex n k))
      (U : {U : Finset (HostVertex n k) // IsVertexCover (hostGraph n k) U}) =>
        ((U.1 ∩ W).card : ℝ))
    (vertexCoverOpt (hostGraph n k)) (fun C => cloud C.1)
    (fun x => ⟨coverOf x, isVertexCover_coverOf x⟩) 2 (fun C => 1 / (C.1.card : ℝ)) c s hc hs
    (fun C => by positivity) (fun W U => vertexCoverOpt_le _ W U)
    (fun C x => cspValue_eq_cover C.1 C.2 x) fun C hsound => ?_).1
  have hm : (0 : ℝ) < C.1.card := Nat.cast_pos.mpr (card_pos.mpr C.2)
  have : Nonempty {U : Finset (HostVertex n k) // IsVertexCover (hostGraph n k) U} :=
    ⟨⟨univ, fun a _ _ => Or.inl (mem_univ a)⟩⟩
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm]
  refine le_ciInf fun U => ?_
  obtain ⟨x, hx⟩ := exists_coverOf_subset U.2
  have h1 : ((coverOf x ∩ cloud C.1).card : ℝ) ≤ ((U.1 ∩ cloud C.1).card : ℝ) := by
    exact_mod_cast card_le_card (inter_subset_inter_right hx)
  have h2 := cspValue_eq_cover C.1 C.2 x
  have h3 := hsound x
  rw [h2] at h3
  have h4 : 1 / (C.1.card : ℝ) * ((coverOf x ∩ cloud C.1).card : ℝ) =
      ((coverOf x ∩ cloud C.1).card : ℝ) / C.1.card := by ring
  rw [h4] at h3
  have h5 : 2 - s ≤ ((coverOf x ∩ cloud C.1).card : ℝ) / C.1.card := by linarith
  rw [le_div_iff₀ hm] at h5
  linarith

/-- **From constraint satisfaction to independent set.** A linear program for independent set on
the host graph with approximation factor `c / s` gives a linear program of the same size for the
one-free-bit constraint satisfaction problem with completeness `c` and soundness `s`. -/
theorem fcOneFreeBit_le_fcIndependentSet (n k : ℕ) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    fcOneFreeBit n k c s ≤ fcIndependentSet (hostGraph n k) (c / s) := by
  have h := (reduction_to_max
    (fun (C : {C : Finset (OneFreeBit n k) // C.Nonempty}) (x : Fin n → Bool) => cspValue C.1 x)
    (fun (W : Finset (HostVertex n k))
      (I : {I : Finset (HostVertex n k) // IsIndependentSet (hostGraph n k) I}) =>
        ((I.1 ∩ W).card : ℝ))
    (independentSetOpt (hostGraph n k)) (fun C => cloud C.1)
    (fun x => ⟨indepOf x, isIndependentSet_indepOf x⟩) 0 (fun C => 1 / (C.1.card : ℝ))
    c s (by linarith) (by linarith) (fun C => by positivity)
    (fun W I => le_independentSetOpt _ W I)
    (fun C x => by rw [sub_zero]; exact cspValue_eq_indep C.1 x) (fun C hsound => by
      have hm : (0 : ℝ) < C.1.card := Nat.cast_pos.mpr (card_pos.mpr C.2)
      have : Nonempty {I : Finset (HostVertex n k) // IsIndependentSet (hostGraph n k) I} :=
        ⟨⟨∅, fun a ha => absurd ha (notMem_empty a)⟩⟩
      rw [zero_add, one_div, ← div_eq_inv_mul, div_le_iff₀ hm]
      refine ciSup_le fun I => ?_
      obtain ⟨x, hx⟩ := exists_subset_indepOf I.2
      have h1 : ((I.1 ∩ cloud C.1).card : ℝ) ≤ ((indepOf x ∩ cloud C.1).card : ℝ) := by
        exact_mod_cast card_le_card (inter_subset_inter_right hx)
      have h3 := hsound x
      rw [cspValue_eq_indep, one_div, ← div_eq_inv_mul, div_le_iff₀ hm] at h3
      linarith)).1
  simp only [zero_add] at h
  exact h

/-- **Vertex cover within `2 - 3 ε`.** -/
theorem fcOneFreeBit_le_fcVertexCover_eps (n k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 2 / 3) :
    fcOneFreeBit n k (1 - ε) ε ≤ fcVertexCover (hostGraph n k) (2 - 3 * ε) := by
  have h := fcOneFreeBit_le_fcVertexCover n k (c := 1 - ε) (s := ε) (by linarith) (by linarith)
  have e : (2 - ε) / (2 - (1 - ε)) = (2 - ε) / (1 + ε) := by ring_nf
  rw [e] at h
  refine h.trans (fcVertexCover_anti _ (by linarith) ?_)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Independent set within `1 / (2 ε)`.** -/
theorem fcOneFreeBit_le_fcIndependentSet_eps (n k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    fcOneFreeBit n k (1 - ε) ε ≤ fcIndependentSet (hostGraph n k) (1 / (2 * ε)) := by
  refine (fcOneFreeBit_le_fcIndependentSet n k (c := 1 - ε) (s := ε) (by linarith) hε0).trans
    (fcIndependentSet_anti _ ?_)
  rw [div_le_div_iff₀ (by positivity) hε0]
  nlinarith

end Lemmata.VertexCoverLP

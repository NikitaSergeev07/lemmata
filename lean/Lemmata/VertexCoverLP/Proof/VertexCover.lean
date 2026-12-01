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

section Optimum

variable {V : Type*} [DecidableEq V]

theorem vertexCoverOpt_nonneg (G : SimpleGraph V) (W : Finset V) : 0 ≤ vertexCoverOpt G W :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

theorem independentSetOpt_nonneg (G : SimpleGraph V) (W : Finset V) :
    0 ≤ independentSetOpt G W :=
  Real.iSup_nonneg fun _ => Nat.cast_nonneg _

/-- The optimum is at most the cost of every vertex cover. -/
theorem vertexCoverOpt_le (G : SimpleGraph V) (W : Finset V)
    (U : {U : Finset V // IsVertexCover G U}) : vertexCoverOpt G W ≤ ((U.1 ∩ W).card : ℝ) :=
  ciInf_le ⟨0, by
    rintro _ ⟨U, rfl⟩
    exact Nat.cast_nonneg _⟩ U

/-- The value of every independent set is at most the optimum. -/
theorem le_independentSetOpt (G : SimpleGraph V) (W : Finset V)
    (I : {I : Finset V // IsIndependentSet G I}) :
    ((I.1 ∩ W).card : ℝ) ≤ independentSetOpt G W :=
  le_ciSup (f := fun I : {I : Finset V // IsIndependentSet G I} => ((I.1 ∩ W).card : ℝ))
    ⟨W.card, by
      rintro _ ⟨I, rfl⟩
      change ((I.1 ∩ W).card : ℝ) ≤ W.card
      exact_mod_cast card_le_card inter_subset_right⟩ I

/-- Some vertex cover attains the optimum. -/
theorem exists_vertexCover_eq [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    ∃ U : Finset V, IsVertexCover G U ∧ ((U ∩ W).card : ℝ) = vertexCoverOpt G W := by
  have : Nonempty {U : Finset V // IsVertexCover G U} :=
    ⟨⟨univ, fun a _ _ => Or.inl (mem_univ a)⟩⟩
  obtain ⟨U, hU⟩ := exists_eq_ciInf_of_finite
    (f := fun U : {U : Finset V // IsVertexCover G U} => ((U.1 ∩ W).card : ℝ))
  exact ⟨U.1, U.2, hU⟩

/-- Some independent set attains the optimum. -/
theorem exists_independentSet_eq [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    ∃ I : Finset V, IsIndependentSet G I ∧ ((I ∩ W).card : ℝ) = independentSetOpt G W := by
  have : Nonempty {I : Finset V // IsIndependentSet G I} :=
    ⟨⟨∅, fun a ha => absurd ha (notMem_empty a)⟩⟩
  obtain ⟨I, hI⟩ := exists_eq_ciSup_of_finite
    (f := fun I : {I : Finset V // IsIndependentSet G I} => ((I.1 ∩ W).card : ℝ))
  exact ⟨I.1, I.2, hI⟩

/-- **Larger factors are easier, for vertex cover.** -/
theorem fcVertexCover_anti (G : SimpleGraph V) {ρ ρ' : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ρ') :
    fcVertexCover G ρ' ≤ fcVertexCover G ρ := by
  unfold fcVertexCover
  refine (guarantee_monotone (-1 : ℝ) (by norm_num) _ _ _ _ _ (fun W => ?_) fun W => le_rfl).1
  have h1 : vertexCoverOpt G W / ρ' ≤ vertexCoverOpt G W / ρ :=
    div_le_div_of_nonneg_left (vertexCoverOpt_nonneg G W) hρ h
  linarith

/-- **Larger factors are easier, for independent set.** -/
theorem fcIndependentSet_anti (G : SimpleGraph V) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    fcIndependentSet G ρ' ≤ fcIndependentSet G ρ := by
  unfold fcIndependentSet
  refine (guarantee_monotone (1 : ℝ) one_ne_zero _ _ _ _ _ (fun W => ?_) fun W => le_rfl).1
  have h1 := mul_le_mul_of_nonneg_right h (independentSetOpt_nonneg G W)
  linarith

end Optimum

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
  refine fc_reduction_max_min
    (fun (C : {C : Finset (OneFreeBit n k) // C.Nonempty}) (x : Fin n → Bool) => cspValue C.1 x)
    (fun (W : Finset (HostVertex n k))
      (U : {U : Finset (HostVertex n k) // IsVertexCover (hostGraph n k) U}) =>
        ((U.1 ∩ W).card : ℝ))
    (vertexCoverOpt (hostGraph n k)) (fun C => cloud C.1)
    (fun x => ⟨coverOf x, isVertexCover_coverOf x⟩) 2 (fun C => 1 / (C.1.card : ℝ)) hc hs
    (fun C => by positivity) (fun W U => vertexCoverOpt_le _ W U)
    (fun C x => cspValue_eq_cover C.1 C.2 x) fun C hsound => ?_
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
  have h := fc_reduction_max_max
    (fun (C : {C : Finset (OneFreeBit n k) // C.Nonempty}) (x : Fin n → Bool) => cspValue C.1 x)
    (fun (W : Finset (HostVertex n k))
      (I : {I : Finset (HostVertex n k) // IsIndependentSet (hostGraph n k) I}) =>
        ((I.1 ∩ W).card : ℝ))
    (independentSetOpt (hostGraph n k)) (fun C => cloud C.1)
    (fun x => ⟨indepOf x, isIndependentSet_indepOf x⟩) 0 (fun C => 1 / (C.1.card : ℝ))
    (c := c) (s := s) (by linarith) (by linarith) (fun C => by positivity)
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
      linarith)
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

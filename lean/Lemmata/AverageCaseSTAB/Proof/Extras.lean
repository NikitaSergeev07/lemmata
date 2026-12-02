module

public import Lemmata.AverageCaseSTAB.Proof.Rank

@[expose] public section

/-!
# The size of the gadget, its stability number, and graphs with few stable sets

The gadget of `K_t` has `t + (ℓ + 1) t (t - 1)` vertices and, for even `ℓ` and `t ≥ 1`, the
stability number `1 + (ℓ + 1) C(t, 2)`. The formulation complexity of the stable set problem of
a graph is at most the number of its stable sets.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {t q : ℕ}

/-- The number of ordered pairs of different vertices. -/
theorem card_ordPair (t : ℕ) : Fintype.card (OrdPair t) = t * (t - 1) := by
  have h := card_ordPair_filter (Finset.univ : Finset (Fin t))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h, ← Finset.card_univ]
  congr 1
  ext p
  simp

namespace Proof

/-- **The size of the gadget.** -/
theorem gadget_card (t ℓ : ℕ) :
    Fintype.card (GadgetVertex t ℓ) = t + (ℓ + 1) * (t * (t - 1)) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_ordPair]
  ring

/-- **The stability number of the gadget**, doubled. -/
theorem gadget_stability (t ℓ : ℕ) (hℓ : Even ℓ) (ht : 1 ≤ t) :
    2 * independentSetOpt (gadget t ℓ) Finset.univ =
      2 + ((ℓ : ℝ) + 1) * ((t * (t - 1) : ℕ) : ℝ) := by
  obtain ⟨q, rfl⟩ := even_iff_two_dvd.mp hℓ
  have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h := two_mul_opt_inst (SimpleGraph.Embedding.refl (G := gadget t (2 * q))) Finset.univ hne
  have e : instImg (SimpleGraph.Embedding.refl (G := gadget t (2 * q))) Finset.univ =
      Finset.univ := by
    ext v
    simp only [instImg, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨v, ?_, rfl⟩
    rcases v with i | y
    · exact Finset.mem_univ i
    · exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [e, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  ring

/-- **Few stable sets.** The formulation complexity of the stable set problem of a finite graph
is at most the number of its stable sets. -/
theorem fcIndependentSet_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    fcIndependentSet G 1 ≤ Nat.card {I : Finset V // IsIndependentSet G I} := by
  classical
  have : Fintype {I : Finset V // IsIndependentSet G I} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  unfold fcIndependentSet
  rw [(problem_factorization 1 one_ne_zero _ _ _).1]
  refine (Lemmata.ExtendedFormulations.Proof.lpRank_le_nonnegRank _).trans ?_
  exact Lemmata.ExtendedFormulations.Proof.nonnegRank_le_card_cols _ fun W I => by
    simp only [problemSlack, one_mul]
    exact sub_nonneg.mpr (le_independentSetOpt G W.1 I)

end Proof

end Lemmata.AverageCaseSTAB

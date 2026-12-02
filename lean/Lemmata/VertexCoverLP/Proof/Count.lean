module

public import Lemmata.VertexCoverLP.Proof.Host
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# The size of the host graph

There are `C(n, k) * C(2^k, 2)` one-free-bit predicates of arity `k` on `n` variables, and the
host graph has two vertices for each of them. For a fixed arity this is polynomial in `n`.
-/

namespace Lemmata.VertexCoverLP

open Finset Lemmata.ExtendedFormulations

variable {n k : ℕ}

/-- The assignments that are `false` outside a set `S` correspond to the subsets of `S`. -/
theorem card_filter_false_outside (S : Finset (Fin n)) :
    (univ.filter fun α : Fin n → Bool => ∀ i, i ∉ S → α i = false).card = 2 ^ S.card := by
  rw [← card_powerset]
  refine card_bij (fun α _ => univ.filter fun i => α i = true) (fun α hα => ?_)
    (fun α _ β _ h => ?_) (fun T hT => ?_)
  · rw [mem_powerset]
    intro i hi
    by_contra hiS
    have h1 := (mem_filter.mp hα).2 i hiS
    have h2 := (mem_filter.mp hi).2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · funext i
    have h1 : i ∈ (univ.filter fun i => α i = true) ↔ i ∈ univ.filter fun i => β i = true := by
      rw [h]
    simp only [mem_filter, mem_univ, true_and] at h1
    cases hα : α i <;> cases hβ : β i <;> simp_all
  · refine ⟨fun i => decide (i ∈ T), mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, ?_⟩
    · exact decide_eq_false fun h => hi (mem_powerset.mp hT h)
    · ext i
      simp

/-- The number of one-free-bit predicates. -/
theorem card_oneFreeBit (n k : ℕ) :
    Fintype.card (OneFreeBit n k) = n.choose k * (2 ^ k).choose 2 := by
  rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := Prod.fst)
    (s := univ.filter fun p : Finset (Fin n) × Finset (Fin n → Bool) =>
      p.1.card = k ∧ p.2.card = 2 ∧ ∀ α ∈ p.2, ∀ i, i ∉ p.1 → α i = false)
    (t := powersetCard k univ)
    (fun p hp => mem_coe.mpr (mem_powersetCard.mpr
      ⟨subset_univ _, (mem_filter.mp (mem_coe.mp hp)).2.1⟩))]
  have hfib : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      ((univ.filter fun p : Finset (Fin n) × Finset (Fin n → Bool) =>
        p.1.card = k ∧ p.2.card = 2 ∧ ∀ α ∈ p.2, ∀ i, i ∉ p.1 → α i = false).filter
          fun p => p.1 = S).card = (2 ^ k).choose 2 := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.mp hS).2
    rw [← hSk, ← card_filter_false_outside S, ← card_powersetCard]
    refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun A hA => ?_)
    · rw [mem_filter, mem_filter] at hp
      obtain ⟨⟨_, _, h2, h3⟩, rfl⟩ := hp
      exact mem_powersetCard.mpr ⟨fun α hα => mem_filter.mpr ⟨mem_univ _, h3 α hα⟩, h2⟩
    · rw [mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
    · rw [mem_powersetCard] at hA
      refine ⟨(S, A), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, hA.2, fun α hα => ?_⟩,
        rfl⟩, rfl⟩
      exact (mem_filter.mp (hA.1 hα)).2
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **The size of the host graph.** -/
theorem card_hostVertex (n k : ℕ) :
    Fintype.card (HostVertex n k) = 2 * (n.choose k * (2 ^ k).choose 2) := by
  have h := card_cloud (univ : Finset (OneFreeBit n k))
  have e : cloud (univ : Finset (OneFreeBit n k)) = univ := by
    ext v
    simp [cloud]
  rw [e, card_univ, card_univ] at h
  rw [h, card_oneFreeBit]

end Lemmata.VertexCoverLP

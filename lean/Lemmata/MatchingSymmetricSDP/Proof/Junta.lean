module

public import Lemmata.MatchingSymmetricSDP.Proof.EvenPermutation
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Symmetric functions on matchings are juntas

A function in a small invariant set of functions on the perfect matchings has a stabilizer of
small index in the alternating group. By the theorem on subgroups of small index the stabilizer
contains all even permutations that fix a small set `W` pointwise, and by the lemma on even
permutations these act transitively on the perfect matchings with given edges inside `W`. So the
function depends only on the edges inside `W`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv MulAction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 3.3.** Every function of an invariant set of fewer than `C(n, k)` functions on
the perfect matchings of the complete graph on `n ≥ 10` vertices, where `4k ≤ n`, depends only
on the edges inside a set of fewer than `k` vertices. -/
theorem isJunta_of_invariant (k : ℕ) (H : Set ({μ : V → V // IsPerfectMatching μ} → ℝ))
    (hn : 10 ≤ Fintype.card V) (hk : 4 * k ≤ Fintype.card V) (hfin : H.Finite)
    (hcard : H.ncard < (Fintype.card V).choose k)
    (hinv : ∀ g : alternatingGroup V, ∀ h ∈ H, (fun M => h (g⁻¹ • M)) ∈ H) :
    ∀ h ∈ H, IsJunta k h := by
  intro h hh
  let _ : MulAction (alternatingGroup V) ({μ : V → V // IsPerfectMatching μ} → ℝ) := arrowAction
  set S := stabilizer (alternatingGroup V) h with hS
  have hidx : S.index < (Fintype.card V).choose k := by
    have h1 : S.index = (orbit (alternatingGroup V) h).ncard := index_stabilizer _ h
    have h2 : orbit (alternatingGroup V) h ⊆ H := by
      rintro _ ⟨g, rfl⟩
      exact hinv g h hh
    rw [h1]
    exact (Set.ncard_le_ncard h2 hfin).trans_lt hcard
  obtain ⟨W, hW, -, hmem⟩ := SmallIndex.small_index_alternating S k hn hk hidx
  refine ⟨W, hW, fun M₁ M₂ hagree => ?_⟩
  obtain ⟨σ, hσ, hσW, hσM⟩ := exists_even_perm_of_agreeOn W M₁.2 M₂.2 (by omega) hagree
  have hg : (⟨σ, hσ⟩ : alternatingGroup V) ∈ S := hmem ⟨σ, hσ⟩ fun x hx => hσW x hx
  have e : (⟨σ, hσ⟩ : alternatingGroup V) • M₁ = M₂ := Subtype.ext (funext fun x => hσM x)
  have h3 : h ((⟨σ, hσ⟩ : alternatingGroup V)⁻¹ • M₂) = h M₂ :=
    congrFun (mem_stabilizer_iff.mp hg) M₂
  rw [← e, inv_smul_smul] at h3
  rw [h3, e]

end Lemmata.MatchingSymmetricSDP

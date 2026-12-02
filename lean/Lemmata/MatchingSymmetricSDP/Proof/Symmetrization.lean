module

public import Lemmata.MatchingSymmetricSDP.Proof.Derivations

@[expose] public section

/-!
# Symmetrized polynomials are constant

The sum of the images of a polynomial of degree `d` under all permutations of a clique is
congruent to a constant, by a derivation of degree `d` (Lemma 3.7 of the paper). It suffices to
treat a product of variables. If two of its edges meet, the product reduces to a product of
smaller degree or to zero. Otherwise let `{u, v}` be one of its edges and `m'` the product of the
others; the transpositions of `v` with the vertices `w` that are not on an edge of `m'` map the
product to `m' x_{uw}`, and the sum of these is congruent to `m'` by the degree constraint
at `u`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

/-- The symmetrization does not change when the polynomial is moved by a transposition of two
vertices of `S`. -/
theorem symm_swap (S : Finset V) {v w : V} (hv : v ∈ S) (hw : w ∈ S)
    (F : MvPolynomial (Edge V) ℝ) : symm S (permPoly (swap v w) F) = symm S F := by
  have h := symm_permPoly S (swap ⟨v, hv⟩ ⟨w, hw⟩) F
  rwa [Perm.ofSubtype_swap_eq] at h

/-- The symmetrization of a product of variables of edges of `S` is congruent to a constant. -/
theorem symm_mono_sub_const (S : Finset V) :
    ∀ (j : ℕ) (m : Multiset (Edge V)), Multiset.card m = j → (∀ e ∈ m, e ∈ edgesIn S) →
      ∃ c : ℝ, symm S (mono m) - C c ∈ derivations S j := by
  intro j
  induction j with
  | zero =>
    intro m hm _
    rw [Multiset.card_eq_zero] at hm
    refine ⟨(Fintype.card (Perm {v // v ∈ S}) : ℝ), ?_⟩
    rw [hm, mono_zero, symm_apply]
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, map_natCast,
      sub_self]
    exact Submodule.zero_mem _
  | succ j ih =>
    intro m hm hS
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card m)
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Multiset.card_cons] at hm
    have hm' : Multiset.card m' = j := by omega
    have hS' : ∀ e' ∈ m', e' ∈ edgesIn S := fun e' he' => hS e' (Multiset.mem_cons_of_mem he')
    obtain ⟨c', hc'⟩ := ih m' hm' hS'
    have hc'' : symm S (mono m') - C c' ∈ derivations S (j + 1) :=
      derivations_mono S (Nat.le_succ j) hc'
    obtain ⟨u, v, huv, rfl⟩ := Edge.exists_eq e
    have huS : u ∈ S := hS _ (Multiset.mem_cons_self _ _) u (Sym2.mem_mk_left u v)
    have hvS : v ∈ S := hS _ (Multiset.mem_cons_self _ _) v (Sym2.mem_mk_right u v)
    rw [mono_cons, X_eq_edgeVar huv]
    by_cases hshare : ∃ e' ∈ m', ∃ x, x ∈ s(u, v) ∧ x ∈ e'.1
    · obtain ⟨e', he', x, hxe, hxe'⟩ := hshare
      obtain ⟨m'', rfl⟩ := Multiset.exists_cons_of_mem he'
      rw [Multiset.card_cons] at hm'
      have hdeg : (mono m'').totalDegree + 2 ≤ j + 1 := by
        have := totalDegree_mono_le m''
        omega
      by_cases hee : e' = ⟨s(u, v), by simpa using huv⟩
      · -- the same edge twice
        refine ⟨c', ?_⟩
        have e1 : edgeVar u v * mono (e' ::ₘ m'') - mono (e' ::ₘ m'') =
            mono m'' * (edgeVar u v ^ 2 - edgeVar u v) := by
          rw [mono_cons, hee, X_eq_edgeVar huv]
          ring
        have h1 : edgeVar u v * mono (e' ::ₘ m'') - mono (e' ::ₘ m'') ∈ derivations S (j + 1) := by
          rw [e1]
          exact mul_sq_sub_mem huS hvS hdeg
        have h2 := symm_mem_derivations h1
        rw [map_sub] at h2
        have e2 : symm S (edgeVar u v * mono (e' ::ₘ m'')) - C c' =
            (symm S (edgeVar u v * mono (e' ::ₘ m'')) - symm S (mono (e' ::ₘ m''))) +
              (symm S (mono (e' ::ₘ m'')) - C c') := by ring
        rw [e2]
        exact Submodule.add_mem _ h2 hc''
      · -- two different edges with a common end
        refine ⟨0, ?_⟩
        obtain ⟨y₁, hy₁⟩ := Sym2.mem_iff_exists.mp hxe
        obtain ⟨y₂, hy₂⟩ := Sym2.mem_iff_exists.mp hxe'
        have hy : y₁ ≠ y₂ := by
          intro hh
          apply hee
          refine Subtype.ext ?_
          change e'.1 = s(u, v)
          rw [hy₂, hy₁, hh]
        have hxS : x ∈ S := by
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact huS
          · exact hvS
        have hy₁S : y₁ ∈ S := by
          have : y₁ ∈ s(u, v) := by rw [hy₁]; exact Sym2.mem_mk_right x y₁
          rcases Sym2.mem_iff.mp this with rfl | rfl
          · exact huS
          · exact hvS
        have hy₂S : y₂ ∈ S :=
          hS' e' (Multiset.mem_cons_self _ _) y₂ (by rw [hy₂]; exact Sym2.mem_mk_right x y₂)
        have e1 : edgeVar u v * mono (e' ::ₘ m'') =
            mono m'' * (edgeVar x y₁ * edgeVar x y₂) := by
          rw [mono_cons, X_eq_edgeVar_of_eq hy₂, ← X_eq_edgeVar huv,
            X_eq_edgeVar_of_eq (e := ⟨s(u, v), by simpa using huv⟩) hy₁]
          ring
        have h1 : edgeVar u v * mono (e' ::ₘ m'') ∈ derivations S (j + 1) := by
          rw [e1]
          exact mul_edgeVar_mul_edgeVar_mem hxS hy₁S hy₂S hy hdeg
        rw [map_zero, sub_zero]
        exact symm_mem_derivations h1
    · -- no other edge meets `{u, v}`
      push Not at hshare
      classical
      let T : Finset V := m'.toFinset.biUnion fun e' => e'.1.toFinset
      have hT : ∀ x, x ∈ T ↔ ∃ e' ∈ m', x ∈ e'.1 := by
        intro x
        simp only [T, Finset.mem_biUnion, Multiset.mem_toFinset, Sym2.mem_toFinset]
      have huT : u ∉ T := fun h => by
        obtain ⟨e', he', hx⟩ := (hT u).mp h
        exact hshare e' he' u (Sym2.mem_mk_left u v) hx
      have hvT : v ∉ T := fun h => by
        obtain ⟨e', he', hx⟩ := (hT v).mp h
        exact hshare e' he' v (Sym2.mem_mk_right u v) hx
      set R : Finset V := S \ insert u T with hR
      have hvR : v ∈ R := by
        rw [hR, Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨hvS, Ne.symm huv, hvT⟩
      have hRmem : ∀ w ∈ R, w ∈ S ∧ w ≠ u ∧ w ∉ T := by
        intro w hw
        rw [hR, Finset.mem_sdiff, Finset.mem_insert, not_or] at hw
        exact ⟨hw.1, hw.2.1, hw.2.2⟩
      -- the transposition of `v` and `w` moves the product to `x_{uw} m'`
      have hswap : ∀ w ∈ R, permPoly (swap v w) (edgeVar u v * mono m') =
          edgeVar u w * mono m' := by
        intro w hw
        obtain ⟨-, hwu, hwT⟩ := hRmem w hw
        rw [map_mul, permPoly_edgeVar, swap_apply_of_ne_of_ne huv (Ne.symm hwu), swap_apply_left,
          permPoly_mono_of_fixed]
        intro e' he' x hx
        have hxT : x ∈ T := (hT x).mpr ⟨e', he', hx⟩
        exact swap_apply_of_ne_of_ne (fun h => hvT (h ▸ hxT)) (fun h => hwT (h ▸ hxT))
      -- the sum over `R` is congruent to `m'`
      have hsum : ∑ w ∈ R, edgeVar u w * mono m' - mono m' ∈ derivations S (j + 1) := by
        have hdeg' : (mono m').totalDegree + 1 ≤ j + 1 := by
          have := totalDegree_mono_le m'
          omega
        have h1 : mono m' * (∑ w ∈ S, edgeVar w u - 1) ∈ derivations S (j + 1) :=
          mul_sum_sub_one_mem huS hdeg'
        have h2 : ∀ w ∈ S \ R, mono m' * edgeVar u w ∈ derivations S (j + 1) := by
          intro w hw
          rw [Finset.mem_sdiff, hR, Finset.mem_sdiff, not_and, not_not, Finset.mem_insert] at hw
          rcases hw.2 hw.1 with rfl | hwT
          · rw [edgeVar_self, mul_zero]
            exact Submodule.zero_mem _
          · obtain ⟨e', he', hwe'⟩ := (hT w).mp hwT
            obtain ⟨m'', rfl⟩ := Multiset.exists_cons_of_mem he'
            obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hwe'
            have hyT : y ∈ T := (hT y).mpr ⟨e', he', by rw [hy]; exact Sym2.mem_mk_right w y⟩
            have hyS : y ∈ S := hS' e' he' y (by rw [hy]; exact Sym2.mem_mk_right w y)
            have e1 : mono (e' ::ₘ m'') * edgeVar u w =
                mono m'' * (edgeVar w y * edgeVar w u) := by
              rw [mono_cons, X_eq_edgeVar_of_eq hy, edgeVar_comm u w]
              ring
            rw [e1]
            refine mul_edgeVar_mul_edgeVar_mem hw.1 hyS huS (fun h => huT (h ▸ hyT)) ?_
            rw [Multiset.card_cons] at hm'
            have := totalDegree_mono_le m''
            omega
        have e3 : ∑ w ∈ R, edgeVar u w * mono m' - mono m' =
            mono m' * (∑ w ∈ S, edgeVar w u - 1) - ∑ w ∈ S \ R, mono m' * edgeVar u w := by
          have hsplit : ∑ w ∈ S, edgeVar w u =
              ∑ w ∈ S \ R, edgeVar u w + ∑ w ∈ R, edgeVar u w := by
            rw [Finset.sum_sdiff (Finset.sdiff_subset : R ⊆ S)]
            exact Finset.sum_congr rfl fun w _ => edgeVar_comm w u
          rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        rw [e3]
        exact Submodule.sub_mem _ h1 (Submodule.sum_mem _ h2)
      have hsymm := symm_mem_derivations hsum
      rw [map_sub, map_sum] at hsymm
      have hterm : ∀ w ∈ R, symm S (edgeVar u w * mono m') =
          symm S (edgeVar u v * mono m') := by
        intro w hw
        rw [← hswap w hw, symm_swap S hvS (hRmem w hw).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const] at hsymm
      have hcard : (R.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨v, hvR⟩).ne'
      refine ⟨c' / R.card, ?_⟩
      have hadd := Submodule.add_mem _ hsymm hc''
      have e4 : symm S (edgeVar u v * mono m') - C (c' / R.card) =
          (R.card : ℝ)⁻¹ • (R.card • symm S (edgeVar u v * mono m') - symm S (mono m') +
            (symm S (mono m') - C c')) := by
        rw [sub_add_sub_cancel, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hcard, one_smul, smul_eq_C_mul, ← C_mul, inv_mul_eq_div]
      rw [e4]
      exact Submodule.smul_mem _ _ hadd

/-- **Lemma 3.7.** The symmetrization of a polynomial of degree at most `d` in the variables of
the clique `S` is congruent to a constant, by a derivation of degree `d`. -/
theorem symm_sub_const_mem (S : Finset V) (d : ℕ) {G : MvPolynomial (Edge V) ℝ}
    (hG : G ∈ supported ℝ (edgesIn S)) (hd : G.totalDegree ≤ d) :
    ∃ c : ℝ, symm S G - C c ∈ derivations S d := by
  let A : Submodule ℝ (MvPolynomial (Edge V) ℝ) :=
    { carrier := {G | ∃ c : ℝ, symm S G - C c ∈ derivations S d}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro F G ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        refine ⟨c₁ + c₂, ?_⟩
        have e : symm S (F + G) - C (c₁ + c₂) = (symm S F - C c₁) + (symm S G - C c₂) := by
          rw [map_add, map_add]
          ring
        rw [e]
        exact Submodule.add_mem _ h₁ h₂
      smul_mem' := by
        rintro a F ⟨c, h⟩
        refine ⟨a * c, ?_⟩
        have e : symm S (a • F) - C (a * c) = a • (symm S F - C c) := by
          rw [map_smul, smul_sub, C_mul, smul_eq_C_mul (a := a) (p := C c)]
        rw [e]
        exact Submodule.smul_mem _ a h }
  refine mem_of_mono_mem A (edgesIn S) d (fun m hm hS => ?_) hG hd
  obtain ⟨c, hc⟩ := symm_mono_sub_const S _ m rfl hS
  exact ⟨c, derivations_mono S hm hc⟩

end Lemmata.MatchingSymmetricSDP

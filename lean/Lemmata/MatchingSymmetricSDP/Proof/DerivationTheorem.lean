module

public import Lemmata.MatchingSymmetricSDP.Proof.Reduction
public import Lemmata.MatchingSymmetricSDP.Proof.Symmetrization

@[expose] public section

/-!
# Low-degree derivations in the ideal of the perfect matchings

A polynomial of degree `d` that vanishes on the perfect matchings of a clique has a derivation
of degree `2 d - 1` from the matching constraints (Theorem 3.9 of the paper). By induction on
`d`: the difference of the polynomial and its image under a transposition is reduced to
polynomials of degree `d - 1` on smaller cliques, so the polynomial is congruent to all its
images under permutations, hence to its symmetrization, which is congruent to a constant; and
the constant is zero.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

/-- The value of the combination at a matching with the edges `{a, b}` and `{u, w}`. -/
theorem eval_comb_addEdge₂ {S : Finset V} {a u b w : V} (ha : a ∈ S) (hu : u ∈ S)
    (hau : a ≠ u) (hb : b ∈ S \ {a, u}) (hw : w ∈ (S \ {a, u}).erase b) {ν : V → V}
    (hν : IsPerfectMatchingOn (((S \ {a, u}).erase b).erase w) ν)
    {R : V → V → MvPolynomial (Edge V) ℝ} {R₀ : MvPolynomial (Edge V) ℝ}
    (hR : R b w ∈ supported ℝ (edgesIn (((S \ {a, u}).erase b).erase w))) :
    eval (edgeIndicator (addEdge a b (addEdge u w ν))) (comb S a u R R₀) =
      eval (edgeIndicator ν) (R b w) := by
  obtain ⟨hbS, hba, hbu⟩ := mem_sdiff_pair hb
  obtain ⟨hwb, hwS, hwa, hwu⟩ := mem_erase_sdiff_pair hw
  have hμ := isPerfectMatchingOn_addEdge₂ ha hu hau hb hw hν
  have hxa : ∀ b', eval (edgeIndicator (addEdge a b (addEdge u w ν))) (edgeVar a b') =
      if b = b' then 1 else 0 := fun b' => by
    rw [eval_edgeVar_of_mem hμ ha, addEdge_left]
  have hxu : ∀ w', eval (edgeIndicator (addEdge a b (addEdge u w ν))) (edgeVar u w') =
      if w = w' then 1 else 0 := fun w' => by
    rw [eval_edgeVar_of_mem hμ hu, addEdge₂_apply_right hau hb]
  rw [comb, map_add, map_sum, map_mul, hxa u, ite_eq_right hbu, mul_zero, add_zero]
  rw [Finset.sum_eq_single b]
  · rw [map_sum, Finset.sum_eq_single w]
    · rw [map_mul, map_mul, hxa b, hxu w, ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one]
      have h1 : R b w ∈ supported ℝ (edgesIn (insert u (insert w
          (((S \ {a, u}).erase b).erase w)))) :=
        supported_mono (edgesIn_mono fun x hx =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hR
      rw [eval_addEdge (S := insert u (insert w (((S \ {a, u}).erase b).erase w)))
        (by simp [hau, Ne.symm hwa]) (by simp [hbu, Ne.symm hwb]) _ h1,
        eval_addEdge (S := ((S \ {a, u}).erase b).erase w) (by simp) (by simp) _ hR]
    · intro w' _ hw'
      rw [map_mul, map_mul, hxu w', ite_eq_right (Ne.symm hw'), mul_zero, mul_zero]
    · intro h
      exact absurd hw h
  · intro b' _ hb'
    rw [map_sum]
    refine Finset.sum_eq_zero fun w' _ => ?_
    rw [map_mul, map_mul, hxa b', ite_eq_right (Ne.symm hb'), zero_mul, mul_zero]
  · intro h
    exact absurd hb h

/-- The value of the combination at a matching with the edge `{a, u}`. -/
theorem eval_comb_addEdge {S : Finset V} {a u : V} (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u)
    {ν : V → V} (hν : IsPerfectMatchingOn (S \ {a, u}) ν)
    (R : V → V → MvPolynomial (Edge V) ℝ) {R₀ : MvPolynomial (Edge V) ℝ}
    (hR₀ : R₀ ∈ supported ℝ (edgesIn (S \ {a, u}))) :
    eval (edgeIndicator (addEdge a u ν)) (comb S a u R R₀) = eval (edgeIndicator ν) R₀ := by
  have hμ0 := hν.addEdge (a := a) (b := u) (by simp) (by simp) hau
  rw [insert_pair_sdiff ha hu] at hμ0
  have hxa : ∀ b', eval (edgeIndicator (addEdge a u ν)) (edgeVar a b') =
      if u = b' then 1 else 0 := fun b' => by
    rw [eval_edgeVar_of_mem hμ0 ha, addEdge_left]
  rw [comb, map_add, map_mul, hxa u, ite_eq_left rfl, mul_one,
    eval_addEdge (S := S \ {a, u}) (by simp) (by simp) _ hR₀, map_sum]
  rw [Finset.sum_eq_zero, zero_add]
  intro b' hb'
  rw [map_sum]
  refine Finset.sum_eq_zero fun w' _ => ?_
  rw [map_mul, map_mul, hxa b', ite_eq_right (Ne.symm (mem_sdiff_pair hb').2.2), zero_mul, mul_zero]

/-- **From a reduced polynomial to a derivation.** If the theorem holds in degree `d` for all
cliques, a reduced polynomial that vanishes on the perfect matchings of the clique `S` has a
derivation of degree `2 (d + 1) - 1`. -/
theorem mem_derivations_of_reduced {d : ℕ} (hd : 1 ≤ d)
    (hT : ∀ S : Finset V, Even S.card → ∀ F ∈ supported ℝ (edgesIn S), F.totalDegree ≤ d →
      (∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) F = 0) →
        F ∈ derivations S (2 * d - 1))
    {S : Finset V} (hS : Even S.card) {a u : V} (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u)
    {G : MvPolynomial (Edge V) ℝ} (hG : G ∈ reduced S a u d)
    (hvan : ∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) G = 0) :
    G ∈ derivations S (2 * (d + 1) - 1) := by
  obtain ⟨R, R₀, hR, hR₀, hd₀, hcong⟩ := mem_reduced.mp hG
  have hcomb0 : ∀ μ, IsPerfectMatchingOn S μ →
      eval (edgeIndicator μ) (comb S a u R R₀) = 0 := by
    intro μ hμ
    have h1 := eval_of_mem_derivations hμ hcong
    rw [map_sub, hvan μ hμ, zero_sub, neg_eq_zero] at h1
    exact h1
  have hcomb : comb S a u R R₀ ∈ derivations S (2 * (d + 1) - 1) := by
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun b hb => Submodule.sum_mem _ fun w hw =>
      ?_) ?_
    · obtain ⟨hbS, hba, hbu⟩ := mem_sdiff_pair hb
      obtain ⟨hwb, hwS, hwa, hwu⟩ := mem_erase_sdiff_pair hw
      have hc := card_four ha hu hau hb hw
      have heven : Even (((S \ {a, u}).erase b).erase w).card := by
        obtain ⟨r, hr⟩ := hS
        exact ⟨r - 2, by omega⟩
      have h1 := hT _ heven (R b w) (hR b w).1 (hR b w).2 fun ν hν => by
        rw [← eval_comb_addEdge₂ ha hu hau hb hw hν (hR b w).1 (R₀ := R₀)]
        exact hcomb0 _ (isPerfectMatchingOn_addEdge₂ ha hu hau hb hw hν)
      have h2 := mul_edgeVar_mem_derivations (a := u) (b := w) (by simp) (by simp)
        (Ne.symm hwu) h1
      have h3 := mul_edgeVar_mem_derivations (a := a) (b := b) (by simp [hau, Ne.symm hwa])
        (by simp [hbu, Ne.symm hwb]) (Ne.symm hba) h2
      rw [insert_four_eq ha hu hb hw] at h3
      have e : R b w * (edgeVar a b * edgeVar u w) = R b w * edgeVar u w * edgeVar a b := by ring
      rw [e]
      exact derivations_mono S (by omega) h3
    · have hc := card_sdiff_pair ha hu hau
      have heven : Even (S \ {a, u}).card := by
        obtain ⟨r, hr⟩ := hS
        exact ⟨r - 1, by omega⟩
      have h1 := hT _ heven R₀ hR₀ hd₀ fun ν hν => by
        rw [← eval_comb_addEdge ha hu hau hν R hR₀]
        have hμ := hν.addEdge (a := a) (b := u) (by simp) (by simp) hau
        rw [insert_pair_sdiff ha hu] at hμ
        exact hcomb0 _ hμ
      have h2 := mul_edgeVar_mem_derivations (a := a) (b := u) (by simp) (by simp) hau h1
      rw [insert_pair_sdiff ha hu] at h2
      exact derivations_mono S (by omega) h2
  have e : G = (G - comb S a u R R₀) + comb S a u R R₀ := by ring
  rw [e]
  exact Submodule.add_mem _ (derivations_mono S (by omega) hcong) hcomb

omit [DecidableEq V] in
theorem permPoly_one (F : MvPolynomial (Edge V) ℝ) : permPoly (1 : Perm V) F = F := by
  have h : edgeMap (1 : Perm V).toEmbedding = id := by
    funext e
    refine Subtype.ext ?_
    change e.1.map id = e.1
    rw [Sym2.map_id]
    rfl
  rw [permPoly, h, rename_id]
  rfl

/-- **From transpositions to a derivation.** If `F - τ F` has a derivation of degree `D ≥ d` for
all polynomials `F` of degree at most `d` that vanish on the perfect matchings of the clique `S`
and all transpositions `τ` of vertices of `S`, then every such `F` has a derivation of degree
`D`. -/
theorem mem_derivations_of_swap {S : Finset V} (hS : Even S.card) {d D : ℕ} (hdD : d ≤ D)
    (hclaim : ∀ F ∈ supported ℝ (edgesIn S), F.totalDegree ≤ d →
      (∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) F = 0) →
      ∀ a ∈ S, ∀ u ∈ S, a ≠ u → F - permPoly (swap a u) F ∈ derivations S D)
    {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ supported ℝ (edgesIn S)) (hdeg : F.totalDegree ≤ d)
    (hvan : ∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) F = 0) :
    F ∈ derivations S D := by
  have hall : ∀ σ : Perm {v // v ∈ S}, ∀ F ∈ supported ℝ (edgesIn S), F.totalDegree ≤ d →
      (∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) F = 0) →
      F - permPoly (Perm.ofSubtype σ) F ∈ derivations S D := by
    intro σ
    induction σ using Perm.swap_induction_on with
    | one =>
      intro F _ _ _
      rw [map_one, permPoly_one, sub_self]
      exact Submodule.zero_mem _
    | swap_mul f x y hxy ih =>
      intro F hF hdeg hvan
      have hf := ih F hF hdeg hvan
      have hF'S : permPoly (Perm.ofSubtype f) F ∈ supported ℝ (edgesIn S) :=
        permPoly_mem_supported (fun v hv => ofSubtype_mem f hv) hF
      have hF'd : (permPoly (Perm.ofSubtype f) F).totalDegree ≤ d :=
        (totalDegree_permPoly_le _ F).trans hdeg
      have hF'v : ∀ μ, IsPerfectMatchingOn S μ →
          eval (edgeIndicator μ) (permPoly (Perm.ofSubtype f) F) = 0 := fun μ hμ => by
        rw [eval_permPoly]
        refine hvan _ (hμ.conj (fun v hv => ofSubtype_mem f hv) fun v hv => ?_)
        rw [← Perm.inv_def, ← map_inv]
        exact ofSubtype_mem f⁻¹ hv
      have h2 := hclaim _ hF'S hF'd hF'v x.1 x.2 y.1 y.2 fun h => hxy (Subtype.ext h)
      have e : F - permPoly (Perm.ofSubtype (swap x y * f)) F =
          (F - permPoly (Perm.ofSubtype f) F) + (permPoly (Perm.ofSubtype f) F -
            permPoly (swap x.1 y.1) (permPoly (Perm.ofSubtype f) F)) := by
        rw [map_mul, Perm.ofSubtype_swap_eq, permPoly_mul]
        ring
      rw [e]
      exact Submodule.add_mem _ hf h2
  have hsum : Fintype.card (Perm {v // v ∈ S}) • F - symm S F ∈ derivations S D := by
    rw [symm_apply, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun σ _ => hall σ F hF hdeg hvan
  obtain ⟨c, hc⟩ := symm_sub_const_mem S d hF hdeg
  have hNc : Fintype.card (Perm {v // v ∈ S}) • F - C c ∈ derivations S D := by
    have h := Submodule.add_mem _ hsum (derivations_mono S hdD hc)
    rwa [sub_add_sub_cancel] at h
  obtain ⟨μ, hμ⟩ := exists_isPerfectMatchingOn _ S rfl hS
  have h0 := eval_of_mem_derivations hμ hNc
  rw [map_sub, map_nsmul, hvan μ hμ, smul_zero, zero_sub, eval_C, neg_eq_zero] at h0
  rw [h0, map_zero, sub_zero] at hNc
  have hN : (Fintype.card (Perm {v // v ∈ S}) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have e : F = (Fintype.card (Perm {v // v ∈ S}) : ℝ)⁻¹ •
      (Fintype.card (Perm {v // v ∈ S}) • F) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ hNc

/-- **Theorem 3.9.** A polynomial of degree at most `d` in the variables of a clique with an even
number of vertices that vanishes on the perfect matchings of the clique has a derivation of
degree `2 d - 1` from the matching constraints. -/
theorem mem_derivations_of_eval_eq_zero :
    ∀ (d : ℕ) (S : Finset V), Even S.card → ∀ F ∈ supported ℝ (edgesIn S), F.totalDegree ≤ d →
      (∀ μ, IsPerfectMatchingOn S μ → eval (edgeIndicator μ) F = 0) →
        F ∈ derivations S (2 * d - 1) := by
  intro d
  induction d with
  | zero =>
    intro S hS F _ hdeg hvan
    have h0 : F.totalDegree = 0 := Nat.le_zero.mp hdeg
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    obtain ⟨μ, hμ⟩ := exists_isPerfectMatchingOn _ S rfl hS
    have h1 := hvan μ hμ
    rw [h0, eval_C] at h1
    rw [h0, h1, map_zero]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro S hS F hF hdeg hvan
    refine mem_derivations_of_swap hS (d := d + 1) (by omega)
      (fun F hF hdeg hvan a ha u hu hau => ?_) hF hdeg hvan
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact sub_swap_mem_one hS ha hu hau hF hdeg hvan
    · exact mem_derivations_of_reduced hd ih hS ha hu hau
        (sub_swap_mem_reduced ha hu hau hF hdeg) fun μ hμ => by
          rw [map_sub, hvan μ hμ, eval_permPoly_swap ha hu hvan hμ, sub_zero]

/-- **Theorem 3.9**, for the complete graph on all vertices. -/
theorem mem_derivations_univ_of_eval_eq_zero [Fintype V] (hV : Even (Fintype.card V))
    (F : MvPolynomial (Edge V) ℝ)
    (hvan : ∀ μ : V → V, IsPerfectMatching μ → eval (edgeIndicator μ) F = 0) :
    F ∈ derivations Finset.univ (2 * F.totalDegree - 1) := by
  refine mem_derivations_of_eval_eq_zero F.totalDegree Finset.univ
    (by rwa [Finset.card_univ]) F ?_ le_rfl fun μ hμ => hvan μ ⟨hμ.1, fun v =>
      (hμ.2.1 v (Finset.mem_univ v)).2⟩
  have h : edgesIn (Finset.univ : Finset V) = (Set.univ : Set (Edge V)) :=
    Set.eq_univ_of_forall fun e x _ => Finset.mem_univ x
  rw [h, supported_univ]
  exact Algebra.mem_top

end Lemmata.MatchingSymmetricSDP

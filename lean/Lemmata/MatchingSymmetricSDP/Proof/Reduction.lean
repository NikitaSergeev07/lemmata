module

public import Lemmata.MatchingSymmetricSDP.Proof.Transposition

@[expose] public section

/-!
# Reduction to smaller cliques

A polynomial all of whose monomials contain an edge at `a` or at `u` is congruent to a
combination `∑ R_{bw} x_{ab} x_{uw} + R₀ x_{au}`: an edge at `a` is completed by an edge at `u`
with the degree constraint at `u`, and the coefficient is contracted along the two edges. The
coefficients are polynomials of smaller degree on the cliques without the four, or the two,
vertices. If the polynomial vanishes on the perfect matchings of the clique, each coefficient
vanishes on the perfect matchings of its clique.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

/-- The combination `∑ R_{bw} x_{ab} x_{uw} + R₀ x_{au}`, over the pairs of different vertices
`b`, `w` of `S` other than `a` and `u`. -/
noncomputable def comb (S : Finset V) (a u : V) (R : V → V → MvPolynomial (Edge V) ℝ)
    (R₀ : MvPolynomial (Edge V) ℝ) : MvPolynomial (Edge V) ℝ :=
  ∑ b ∈ S \ {a, u}, ∑ w ∈ (S \ {a, u}).erase b, R b w * (edgeVar a b * edgeVar u w) +
    R₀ * edgeVar a u

theorem comb_add (S : Finset V) (a u : V) (R R' : V → V → MvPolynomial (Edge V) ℝ)
    (R₀ R₀' : MvPolynomial (Edge V) ℝ) :
    comb S a u (R + R') (R₀ + R₀') = comb S a u R R₀ + comb S a u R' R₀' := by
  simp only [comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem comb_smul (S : Finset V) (a u : V) (c : ℝ) (R : V → V → MvPolynomial (Edge V) ℝ)
    (R₀ : MvPolynomial (Edge V) ℝ) :
    comb S a u (c • R) (c • R₀) = c • comb S a u R R₀ := by
  simp only [comb, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum, smul_add]

/-- The polynomials that are congruent, in degree `d + 2`, to a combination
`∑ R_{bw} x_{ab} x_{uw} + R₀ x_{au}` with coefficients of degree at most `d` on the smaller
cliques. -/
noncomputable def reduced (S : Finset V) (a u : V) (d : ℕ) :
    Submodule ℝ (MvPolynomial (Edge V) ℝ) where
  carrier := {G | ∃ (R : V → V → MvPolynomial (Edge V) ℝ) (R₀ : MvPolynomial (Edge V) ℝ),
    (∀ b w, R b w ∈ supported ℝ (edgesIn (((S \ {a, u}).erase b).erase w)) ∧
      (R b w).totalDegree ≤ d) ∧
    R₀ ∈ supported ℝ (edgesIn (S \ {a, u})) ∧ R₀.totalDegree ≤ d ∧
    G - comb S a u R R₀ ∈ derivations S (d + 2)}
  zero_mem' := by
    refine ⟨0, 0, fun b w => ⟨Subalgebra.zero_mem _, ?_⟩, Subalgebra.zero_mem _, ?_, ?_⟩
    · rw [Pi.zero_apply, Pi.zero_apply, totalDegree_zero]
      exact Nat.zero_le d
    · rw [totalDegree_zero]
      exact Nat.zero_le d
    · have e : comb S a u 0 0 = 0 := by simp [comb]
      rw [e, sub_zero]
      exact Submodule.zero_mem _
  add_mem' := by
    rintro G G' ⟨R, R₀, hR, hR₀, hd₀, h⟩ ⟨R', R₀', hR', hR₀', hd₀', h'⟩
    refine ⟨R + R', R₀ + R₀', fun b w => ⟨Subalgebra.add_mem _ (hR b w).1 (hR' b w).1, ?_⟩,
      Subalgebra.add_mem _ hR₀ hR₀', ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (hR b w).2 (hR' b w).2)
    · exact (totalDegree_add _ _).trans (max_le hd₀ hd₀')
    · have e : G + G' - comb S a u (R + R') (R₀ + R₀') =
          (G - comb S a u R R₀) + (G' - comb S a u R' R₀') := by
        rw [comb_add]
        ring
      rw [e]
      exact Submodule.add_mem _ h h'
  smul_mem' := by
    rintro c G ⟨R, R₀, hR, hR₀, hd₀, h⟩
    refine ⟨c • R, c • R₀, fun b w => ⟨Subalgebra.smul_mem _ (hR b w).1 c, ?_⟩,
      Subalgebra.smul_mem _ hR₀ c, ?_, ?_⟩
    · exact (totalDegree_smul_le _ _).trans (hR b w).2
    · exact (totalDegree_smul_le _ _).trans hd₀
    · have e : c • G - comb S a u (c • R) (c • R₀) = c • (G - comb S a u R R₀) := by
        rw [comb_smul, smul_sub]
      rw [e]
      exact Submodule.smul_mem _ c h

theorem mem_reduced {S : Finset V} {a u : V} {d : ℕ} {G : MvPolynomial (Edge V) ℝ} :
    G ∈ reduced S a u d ↔
      ∃ (R : V → V → MvPolynomial (Edge V) ℝ) (R₀ : MvPolynomial (Edge V) ℝ),
        (∀ b w, R b w ∈ supported ℝ (edgesIn (((S \ {a, u}).erase b).erase w)) ∧
          (R b w).totalDegree ≤ d) ∧
        R₀ ∈ supported ℝ (edgesIn (S \ {a, u})) ∧ R₀.totalDegree ≤ d ∧
        G - comb S a u R R₀ ∈ derivations S (d + 2) :=
  Iff.rfl

/-- The roles of `a` and `u` can be exchanged. -/
theorem reduced_symm {S : Finset V} {a u : V} {d : ℕ} {G : MvPolynomial (Edge V) ℝ}
    (h : G ∈ reduced S u a d) : G ∈ reduced S a u d := by
  obtain ⟨R, R₀, hR, hR₀, hd₀, hG⟩ := mem_reduced.mp h
  have hpair : (S \ {u, a}) = S \ {a, u} := by rw [Finset.pair_comm]
  refine mem_reduced.mpr ⟨fun b w => R w b, R₀, fun b w => ⟨?_, (hR w b).2⟩, ?_, hd₀, ?_⟩
  · have h1 := (hR w b).1
    rwa [hpair, Finset.erase_right_comm] at h1
  · rwa [hpair] at hR₀
  · have e : comb S a u (fun b w => R w b) R₀ = comb S u a R R₀ := by
      simp only [comb, hpair, edgeVar_comm u a]
      congr 1
      rw [Finset.sum_comm' (s' := fun w => (S \ {a, u}).erase w) (t' := S \ {a, u})]
      · exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun b _ => by ring
      · intro b w
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hb, hwb, hw⟩
          exact ⟨⟨Ne.symm hwb, hb⟩, hw⟩
        · rintro ⟨⟨hbw, hb⟩, hw⟩
          exact ⟨hb, Ne.symm hbw, hw⟩
    rw [e]
    exact hG

omit [DecidableEq V] in
theorem edgesIn_mono {S T : Finset V} (h : S ⊆ T) : edgesIn S ⊆ edgesIn T :=
  fun _ he x hx => h (he x hx)

theorem sdiff_pair_sdiff_pair (S : Finset V) (a b u w : V) :
    (S \ {a, b}) \ {u, w} = ((S \ {a, u}).erase b).erase w := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  tauto

/-- A polynomial times the variable of the edge `{a, u}` is reduced. -/
theorem edgeVar_mul_mem_reduced_both {S : Finset V} {a u : V} {d : ℕ} (ha : a ∈ S) (hu : u ∈ S)
    {L : MvPolynomial (Edge V) ℝ} (hL : L ∈ supported ℝ (edgesIn S)) (hd : L.totalDegree ≤ d) :
    edgeVar a u * L ∈ reduced S a u d := by
  refine mem_reduced.mpr ⟨0, restr a u L, fun b w => ⟨Subalgebra.zero_mem _, ?_⟩,
    restr_mem_supported a u hL, (totalDegree_restr_le a u L).trans hd, ?_⟩
  · rw [Pi.zero_apply, Pi.zero_apply, totalDegree_zero]
    exact Nat.zero_le d
  · have e : edgeVar a u * L - comb S a u 0 (restr a u L) =
        L * edgeVar a u - restr a u L * edgeVar a u := by
      simp only [comb, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      ring
    rw [e]
    exact derivations_mono S (by omega) (mul_sub_restr_mem ha hu hL hd)

/-- A polynomial times the variable of an edge `{a, b}` with `b ≠ u` is reduced. -/
theorem edgeVar_mul_mem_reduced_left {S : Finset V} {a u b : V} {d : ℕ} (ha : a ∈ S)
    (hu : u ∈ S) (hau : a ≠ u) (hb : b ∈ S \ {a, u}) {L : MvPolynomial (Edge V) ℝ}
    (hL : L ∈ supported ℝ (edgesIn S)) (hd : L.totalDegree ≤ d) :
    edgeVar a b * L ∈ reduced S a u d := by
  obtain ⟨hbS, hba, hbu⟩ := mem_sdiff_pair hb
  let R : V → V → MvPolynomial (Edge V) ℝ :=
    fun b' w => if b' = b then restr u w (restr a b L) else 0
  refine mem_reduced.mpr ⟨R, 0, fun b' w => ?_, Subalgebra.zero_mem _, ?_, ?_⟩
  · change (if b' = b then restr u w (restr a b L) else 0) ∈ _ ∧
      (if b' = b then restr u w (restr a b L) else 0).totalDegree ≤ d
    split_ifs with h
    · refine ⟨?_, (totalDegree_restr_le u w _).trans ((totalDegree_restr_le a b L).trans hd)⟩
      rw [h, ← sdiff_pair_sdiff_pair]
      exact restr_mem_supported u w (restr_mem_supported a b hL)
    · refine ⟨Subalgebra.zero_mem _, ?_⟩
      rw [totalDegree_zero]
      exact Nat.zero_le d
  · rw [totalDegree_zero]
    exact Nat.zero_le d
  · have hcomb : comb S a u R 0 = ∑ w ∈ (S \ {a, u}).erase b,
        restr u w (restr a b L) * (edgeVar a b * edgeVar u w) := by
      simp only [comb, zero_mul, add_zero]
      rw [Finset.sum_eq_single b]
      · exact Finset.sum_congr rfl fun w _ => by simp only [R, ↓reduceIte]
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun w _ => by simp only [R, hb', ↓reduceIte, zero_mul]
      · intro h
        exact absurd hb h
    rw [hcomb]
    have hx1 := totalDegree_edgeVar_le a b
    have hα : (L * edgeVar a b) * (∑ w ∈ S, edgeVar w u - 1) ∈ derivations S (d + 2) :=
      mul_sum_sub_one_mem hu (by
        have := totalDegree_mul L (edgeVar a b)
        omega)
    have hsum : ∑ w ∈ S, edgeVar w u =
        edgeVar a u + (edgeVar b u + ∑ w ∈ (S \ {a, u}).erase b, edgeVar u w) := by
      conv_lhs => rw [← insert_pair_sdiff ha hu]
      rw [Finset.sum_insert (by simp [hau]), Finset.sum_insert (by simp), edgeVar_self, zero_add,
        ← Finset.add_sum_erase _ _ hb]
      congr 2
      exact Finset.sum_congr rfl fun w _ => edgeVar_comm w u
    have hγ : L * (edgeVar a b * edgeVar a u) ∈ derivations S (d + 2) :=
      mul_edgeVar_mul_edgeVar_mem ha hbS hu hbu (by omega)
    have hδ : L * (edgeVar b a * edgeVar b u) ∈ derivations S (d + 2) :=
      mul_edgeVar_mul_edgeVar_mem hbS ha hu hau (by omega)
    have hε : ∀ w ∈ (S \ {a, u}).erase b, L * edgeVar a b * edgeVar u w -
        restr u w (restr a b L) * (edgeVar a b * edgeVar u w) ∈ derivations S (d + 2) := by
      intro w hw
      obtain ⟨hwb, hwS, hwa, hwu⟩ := mem_erase_sdiff_pair hw
      have h1 := mul_mem_derivations' (mul_sub_restr_mem ha hbS hL hd)
        (totalDegree_edgeVar_le u w)
      have h2 := mul_mem_derivations' (mul_sub_restr_mem (S := S) hu hwS (L := restr a b L)
        (d := d) (supported_mono (edgesIn_mono Finset.sdiff_subset) (restr_mem_supported a b hL))
        ((totalDegree_restr_le a b L).trans hd)) (totalDegree_edgeVar_le a b)
      have e : L * edgeVar a b * edgeVar u w -
          restr u w (restr a b L) * (edgeVar a b * edgeVar u w) =
          (L * edgeVar a b - restr a b L * edgeVar a b) * edgeVar u w +
            (restr a b L * edgeVar u w - restr u w (restr a b L) * edgeVar u w) *
              edgeVar a b := by ring
      rw [e]
      exact Submodule.add_mem _ h1 h2
    have e : edgeVar a b * L - ∑ w ∈ (S \ {a, u}).erase b,
          restr u w (restr a b L) * (edgeVar a b * edgeVar u w) =
        L * (edgeVar a b * edgeVar a u) + L * (edgeVar b a * edgeVar b u) +
          ∑ w ∈ (S \ {a, u}).erase b, (L * edgeVar a b * edgeVar u w -
            restr u w (restr a b L) * (edgeVar a b * edgeVar u w)) -
          (L * edgeVar a b) * (∑ w ∈ S, edgeVar w u - 1) := by
      rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, edgeVar_comm b a]
      ring
    rw [e]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ hγ hδ) (Submodule.sum_mem _ hε)) hα

/-- A product of at most `d + 1` variables of the clique, one of them at `a` or at `u`, is
reduced. -/
theorem mono_mem_reduced {S : Finset V} {a u : V} {d : ℕ} (ha : a ∈ S) (hu : u ∈ S)
    (hau : a ≠ u) {m : Multiset (Edge V)} (hm : Multiset.card m ≤ d + 1)
    (hS : ∀ e ∈ m, e ∈ edgesIn S) (htouch : ∃ e ∈ m, a ∈ e.1 ∨ u ∈ e.1) :
    mono m ∈ reduced S a u d := by
  obtain ⟨e, he, hor⟩ := htouch
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem he
  rw [Multiset.card_cons] at hm
  have hL : mono m' ∈ supported ℝ (edgesIn S) := by
    rw [mono]
    refine Subalgebra.multiset_prod_mem _ fun p hp => ?_
    obtain ⟨e', he', rfl⟩ := Multiset.mem_map.mp hp
    exact X_mem_supported.mpr (hS e' (Multiset.mem_cons_of_mem he'))
  have hd : (mono m').totalDegree ≤ d := (totalDegree_mono_le m').trans (by omega)
  have heS := hS e (Multiset.mem_cons_self e m')
  rw [mono_cons]
  by_cases ha' : a ∈ e.1
  · obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp ha'
    have hyS : y ∈ S := heS y (by rw [hy]; exact Sym2.mem_mk_right a y)
    have hya : y ≠ a := fun h => e.2 (by rw [hy, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    rw [X_eq_edgeVar_of_eq hy]
    by_cases hyu : y = u
    · rw [hyu]
      exact edgeVar_mul_mem_reduced_both ha hu hL hd
    · refine edgeVar_mul_mem_reduced_left ha hu hau ?_ hL hd
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hyS, hya, hyu⟩
  · have hu' : u ∈ e.1 := hor.resolve_left ha'
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hu'
    have hyS : y ∈ S := heS y (by rw [hy]; exact Sym2.mem_mk_right u y)
    have hyu : y ≠ u := fun h => e.2 (by rw [hy, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hya : y ≠ a := fun h => ha' (by rw [hy, h]; exact Sym2.mem_mk_right u a)
    rw [X_eq_edgeVar_of_eq hy]
    refine reduced_symm (edgeVar_mul_mem_reduced_left hu ha (Ne.symm hau) ?_ hL hd)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hyS, hyu, hya⟩

/-- For a polynomial `F` of degree at most `d + 1` in the variables of the clique, the
difference `F - τ F` for the transposition `τ` of `a` and `u` is reduced. -/
theorem sub_swap_mem_reduced {S : Finset V} {a u : V} {d : ℕ} (ha : a ∈ S) (hu : u ∈ S)
    (hau : a ≠ u) {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ supported ℝ (edgesIn S))
    (hd : F.totalDegree ≤ d + 1) : F - permPoly (swap a u) F ∈ reduced S a u d := by
  obtain ⟨Φ, happ⟩ : ∃ Φ : MvPolynomial (Edge V) ℝ →ₗ[ℝ] MvPolynomial (Edge V) ℝ,
      ∀ G, Φ G = G - permPoly (swap a u) G :=
    ⟨LinearMap.id - (permPoly (swap a u)).toLinearMap, fun G => by
      rw [LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]⟩
  have h := mem_of_mono_mem ((reduced S a u d).comap Φ) (edgesIn S) (d + 1)
    (fun m hm hS => ?_) hF hd
  · rwa [Submodule.mem_comap, happ] at h
  rw [Submodule.mem_comap, happ]
  by_cases htouch : ∃ e ∈ m, a ∈ e.1 ∨ u ∈ e.1
  · refine Submodule.sub_mem _ (mono_mem_reduced ha hu hau hm hS htouch) ?_
    rw [permPoly_mono]
    refine mono_mem_reduced ha hu hau (by rwa [Multiset.card_map]) (fun e' he' => ?_) ?_
    · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp he'
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      exact swap_mem ha hu (hS e he y hy)
    · obtain ⟨e, he, hor⟩ := htouch
      refine ⟨edgeMap (swap a u).toEmbedding e, Multiset.mem_map_of_mem _ he, ?_⟩
      rcases hor with h | h
      · exact Or.inr (Sym2.mem_map.mpr ⟨a, h, swap_apply_left a u⟩)
      · exact Or.inl (Sym2.mem_map.mpr ⟨u, h, swap_apply_right a u⟩)
  · push Not at htouch
    rw [permPoly_mono_of_fixed, sub_self]
    · exact Submodule.zero_mem _
    · intro e he x hx
      exact swap_apply_of_ne_of_ne (fun h => (htouch e he).1 (h ▸ hx))
        (fun h => (htouch e he).2 (h ▸ hx))

end Lemmata.MatchingSymmetricSDP

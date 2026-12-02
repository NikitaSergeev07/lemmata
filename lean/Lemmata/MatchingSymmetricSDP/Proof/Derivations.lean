module

public import Lemmata.MatchingSymmetricSDP.Proof.Polynomials
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

/-!
# Derivations: the calculus

Monomials are products of variables over a multiset of edges, and a statement that is linear in
the polynomial can be checked on these products. Multiplying a derivation for a clique by the
variable of an edge disjoint from the clique gives a derivation for the larger clique
(Lemma 3.8 of the paper). The permutations of the vertices act on the polynomials, and the
permutations of a clique preserve its derivations.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

/-- The product of the variables of a multiset of edges. -/
noncomputable def mono (m : Multiset (Edge V)) : MvPolynomial (Edge V) ℝ := (m.map X).prod

omit [DecidableEq V] in
theorem mono_zero : mono (0 : Multiset (Edge V)) = 1 := by
  simp [mono]

omit [DecidableEq V] in
theorem mono_cons (e : Edge V) (m : Multiset (Edge V)) : mono (e ::ₘ m) = X e * mono m := by
  simp [mono]

omit [DecidableEq V] in
theorem totalDegree_mono_le (m : Multiset (Edge V)) : (mono m).totalDegree ≤ Multiset.card m := by
  refine (totalDegree_multiset_prod _).trans ?_
  rw [Multiset.map_map]
  have h : (m.map (totalDegree ∘ (X : Edge V → MvPolynomial (Edge V) ℝ))) = m.map fun _ => 1 :=
    Multiset.map_congr rfl fun e _ => totalDegree_X e
  rw [h, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

omit [DecidableEq V] in
/-- A monomial is a constant times the product of the variables of a multiset of edges. -/
theorem monomial_eq_mono (s : Edge V →₀ ℕ) (a : ℝ) :
    monomial s a = a • mono (Finsupp.toMultiset s) := by
  rw [monomial_eq, mono, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    smul_eq_C_mul]

omit [DecidableEq V] in
/-- **Checking on monomials.** A subspace of polynomials that contains the products of the
variables of all multisets of at most `d` edges from a set `T` contains every polynomial of
degree at most `d` in the variables of `T`. -/
theorem mem_of_mono_mem (A : Submodule ℝ (MvPolynomial (Edge V) ℝ)) (T : Set (Edge V)) (d : ℕ)
    (h : ∀ m : Multiset (Edge V), Multiset.card m ≤ d → (∀ e ∈ m, e ∈ T) → mono m ∈ A)
    {G : MvPolynomial (Edge V) ℝ} (hG : G ∈ supported ℝ T) (hd : G.totalDegree ≤ d) : G ∈ A := by
  rw [as_sum G]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [monomial_eq_mono]
  refine Submodule.smul_mem _ _ (h _ ?_ fun e he => ?_)
  · rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hs).trans hd
  · rw [Finsupp.mem_toMultiset] at he
    exact (mem_supported.mp hG) ((mem_vars_iff_mem_support e).mpr ⟨s, hs, he⟩)

/-! ### The variable of an edge inside `S` -/

omit [DecidableEq V] in
/-- An edge has two different ends. -/
theorem Edge.exists_eq (e : Edge V) : ∃ u v : V, ∃ h : u ≠ v, e = ⟨s(u, v), by simpa using h⟩ := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, by simpa using he, rfl⟩

theorem X_eq_edgeVar {u v : V} (h : u ≠ v) :
    (X ⟨s(u, v), by simpa using h⟩ : MvPolynomial (Edge V) ℝ) = edgeVar u v :=
  (edgeVar_of_ne h).symm

/-- The variable of an edge whose ends are `x` and `y`. -/
theorem X_eq_edgeVar_of_eq {e : Edge V} {x y : V} (h : e.1 = s(x, y)) :
    (X e : MvPolynomial (Edge V) ℝ) = edgeVar x y := by
  have hxy : x ≠ y := fun hh => e.2 (by rw [h, hh]; exact Sym2.mk_isDiag_iff.mpr rfl)
  rw [edgeVar_of_ne hxy]
  congr 1
  exact Subtype.ext h

/-! ### Lemma 3.8: a new edge -/

/-- **Lemma 3.8.** A derivation of degree `d` for the clique `S`, multiplied by the variable of
an edge `{a, b}` outside `S`, is a derivation of degree `d + 1` for the clique `S ∪ {a, b}`. -/
theorem mul_edgeVar_mem_derivations {S : Finset V} {d : ℕ} {a b : V} (ha : a ∉ S) (hb : b ∉ S)
    (hab : a ≠ b) {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ derivations S d) :
    F * edgeVar a b ∈ derivations (insert a (insert b S)) (d + 1) := by
  have hsub : ∀ {x}, x ∈ S → x ∈ insert a (insert b S) := fun hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have haS : a ∈ insert a (insert b S) := Finset.mem_insert_self _ _
  have hbS : b ∈ insert a (insert b S) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hx1 := totalDegree_edgeVar_le a b
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q, p, hp, hq, rfl⟩ | ⟨q, p, hp, hq, rfl⟩
    · have hp' : p ∈ quadConstraints (insert a (insert b S)) := by
        rcases hp with ⟨u, hu, v, hv, w, hw, hvw, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
        · exact Or.inl ⟨u, hsub hu, v, hsub hv, w, hsub hw, hvw, rfl⟩
        · exact Or.inr ⟨u, hsub hu, v, hsub hv, rfl⟩
      rw [mul_right_comm]
      refine mul_quad_mem hp' ?_
      have := totalDegree_mul q (edgeVar a b)
      omega
    · obtain ⟨v, hv, rfl⟩ := hp
      have hva : v ≠ a := fun e => ha (e ▸ hv)
      have hvb : v ≠ b := fun e => hb (e ▸ hv)
      have hsum : ∑ u ∈ insert a (insert b S), edgeVar u v =
          edgeVar a v + (edgeVar b v + ∑ u ∈ S, edgeVar u v) := by
        rw [Finset.sum_insert (by
          rw [Finset.mem_insert, not_or]
          exact ⟨hab, ha⟩), Finset.sum_insert hb]
      have e : q * (∑ u ∈ S, edgeVar u v - 1) * edgeVar a b =
          q * edgeVar a b * (∑ u ∈ insert a (insert b S), edgeVar u v - 1) -
            q * (edgeVar a v * edgeVar a b) - q * (edgeVar b v * edgeVar b a) := by
        rw [hsum, edgeVar_comm b a]
        ring
      rw [e]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · refine mul_sum_sub_one_mem (hsub hv) ?_
        have := totalDegree_mul q (edgeVar a b)
        omega
      · exact mul_edgeVar_mul_edgeVar_mem haS (hsub hv) hbS hvb (by omega)
      · exact mul_edgeVar_mul_edgeVar_mem hbS (hsub hv) haS hva (by omega)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hf

/-! ### The action of the permutations -/

theorem permPoly_edgeVar (σ : Perm V) (u v : V) :
    permPoly σ (edgeVar u v) = edgeVar (σ u) (σ v) := by
  by_cases h : u = v
  · rw [h, edgeVar_self, edgeVar_self, map_zero]
  · have h' : σ u ≠ σ v := fun e => h (σ.injective e)
    rw [edgeVar_of_ne h, edgeVar_of_ne h', permPoly, rename_X]
    rfl

omit [DecidableEq V] in
theorem permPoly_X (σ : Perm V) (e : Edge V) :
    permPoly σ (X e) = X (edgeMap σ.toEmbedding e) := by
  rw [permPoly, rename_X]

omit [DecidableEq V] in
/-- A permutation that fixes the ends of all edges of a multiset fixes the product of their
variables. -/
theorem permPoly_mono_of_fixed (σ : Perm V) (m : Multiset (Edge V))
    (h : ∀ e ∈ m, ∀ x ∈ e.1, σ x = x) : permPoly σ (mono m) = mono m := by
  rw [mono, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun e he => ?_
  rw [Function.comp_apply, permPoly_X]
  congr 1
  refine Subtype.ext ?_
  change e.1.map σ = e.1
  rw [Sym2.map_congr (g := id) fun x hx => h e he x hx, Sym2.map_id]
  rfl

omit [DecidableEq V] in
theorem permPoly_mul (σ τ : Perm V) (F : MvPolynomial (Edge V) ℝ) :
    permPoly (σ * τ) F = permPoly σ (permPoly τ F) := by
  rw [permPoly, permPoly, permPoly, rename_rename]
  congr 2
  funext e
  refine Subtype.ext ?_
  change e.1.map (σ * τ) = (e.1.map τ).map σ
  rw [Sym2.map_map]
  rfl

omit [DecidableEq V] in
theorem totalDegree_permPoly_le (σ : Perm V) (F : MvPolynomial (Edge V) ℝ) :
    (permPoly σ F).totalDegree ≤ F.totalDegree :=
  totalDegree_rename_le _ _

omit [DecidableEq V] in
/-- A permutation that maps `S` into itself permutes the sum over `S`. -/
theorem sum_perm_of_mapsTo {S : Finset V} {σ : Perm V} (hσ : ∀ v ∈ S, σ v ∈ S)
    {M : Type*} [AddCommMonoid M] (g : V → M) : ∑ u ∈ S, g (σ u) = ∑ u ∈ S, g u := by
  have hS : S.map σ.toEmbedding = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_map])
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    exact hσ u hu
  conv_rhs => rw [← hS, Finset.sum_map]
  rfl

/-- A permutation that maps the clique `S` into itself preserves its derivations. -/
theorem permPoly_mem_derivations {S : Finset V} {d : ℕ} {σ : Perm V} (hσ : ∀ v ∈ S, σ v ∈ S)
    {F : MvPolynomial (Edge V) ℝ} (hF : F ∈ derivations S d) :
    permPoly σ F ∈ derivations S d := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨q, p, hp, hq, rfl⟩ | ⟨q, p, hp, hq, rfl⟩
    · rw [map_mul]
      refine mul_quad_mem ?_ ((Nat.add_le_add_right (totalDegree_permPoly_le σ q) 2).trans hq)
      rcases hp with ⟨u, hu, v, hv, w, hw, hvw, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
      · refine Or.inl ⟨σ u, hσ u hu, σ v, hσ v hv, σ w, hσ w hw, fun e => hvw (σ.injective e), ?_⟩
        rw [map_mul, permPoly_edgeVar, permPoly_edgeVar]
      · refine Or.inr ⟨σ u, hσ u hu, σ v, hσ v hv, ?_⟩
        rw [map_sub, map_pow, permPoly_edgeVar]
    · rw [map_mul]
      refine mul_lin_mem ?_ ((Nat.add_le_add_right (totalDegree_permPoly_le σ q) 1).trans hq)
      obtain ⟨v, hv, rfl⟩ := hp
      refine ⟨σ v, hσ v hv, ?_⟩
      rw [map_sub, map_sum, map_one]
      congr 1
      rw [← sum_perm_of_mapsTo hσ fun u => edgeVar u (σ v)]
      exact Finset.sum_congr rfl fun u _ => permPoly_edgeVar σ u v
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

/-! ### Symmetrization -/

theorem symm_apply (S : Finset V) (F : MvPolynomial (Edge V) ℝ) :
    symm S F = ∑ σ : Perm {v // v ∈ S}, permPoly (Perm.ofSubtype σ) F := by
  simp [symm]

theorem ofSubtype_mem {S : Finset V} (σ : Perm {v // v ∈ S}) {v : V} (hv : v ∈ S) :
    Perm.ofSubtype σ v ∈ S := by
  rw [Perm.ofSubtype_apply_of_mem σ hv]
  exact (σ ⟨v, hv⟩).2

/-- The symmetrization does not change when the polynomial is moved by a permutation of `S`. -/
theorem symm_permPoly (S : Finset V) (τ : Perm {v // v ∈ S}) (F : MvPolynomial (Edge V) ℝ) :
    symm S (permPoly (Perm.ofSubtype τ) F) = symm S F := by
  rw [symm_apply, symm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, map_mul, permPoly_mul]

theorem symm_mem_derivations {S : Finset V} {d : ℕ} {F : MvPolynomial (Edge V) ℝ}
    (hF : F ∈ derivations S d) : symm S F ∈ derivations S d := by
  rw [symm_apply]
  exact Submodule.sum_mem _ fun σ _ => permPoly_mem_derivations (fun v hv => ofSubtype_mem σ hv) hF

end Lemmata.MatchingSymmetricSDP

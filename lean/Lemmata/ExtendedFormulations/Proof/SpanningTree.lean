module

public import Lemmata.ExtendedFormulations.Defs.SpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sym
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Incidence vectors of graphs and the spanning tree polytope

The incidence vector of a relabelled graph is the image of the incidence vector under the action
on the edge space, so the spanning tree polytope is invariant under the action. A forest has at
most `|U| - 1` edges inside a nonempty finite set `U` of vertices, because the forest induced on
`U` is contained in a spanning tree of the complete graph on `U`. So the points of the spanning
tree polytope satisfy the subtour inequalities.
-/

namespace Lemmata.ExtendedFormulations

open SimpleGraph

variable {V : Type*}

/-! ### Incidence vectors -/

theorem graphIncidence_of_mem {G : SimpleGraph V} {e : Sym2 V} (h : e ∈ G.edgeSet) :
    graphIncidence G e = 1 := by
  unfold graphIncidence
  simp [h]

theorem graphIncidence_of_notMem {G : SimpleGraph V} {e : Sym2 V} (h : e ∉ G.edgeSet) :
    graphIncidence G e = 0 := by
  unfold graphIncidence
  simp [h]

theorem graphIncidence_nonneg (G : SimpleGraph V) (e : Sym2 V) : 0 ≤ graphIncidence G e := by
  by_cases h : e ∈ G.edgeSet
  · rw [graphIncidence_of_mem h]
    exact zero_le_one
  · rw [graphIncidence_of_notMem h]

theorem graphIncidence_le_one (G : SimpleGraph V) (e : Sym2 V) : graphIncidence G e ≤ 1 := by
  by_cases h : e ∈ G.edgeSet
  · rw [graphIncidence_of_mem h]
  · rw [graphIncidence_of_notMem h]
    exact zero_le_one

/-- The incidence vector vanishes at the pairs `{a, a}`. -/
theorem graphIncidence_diag (G : SimpleGraph V) (a : V) : graphIncidence G s(a, a) = 0 :=
  graphIncidence_of_notMem fun h => G.irrefl ((mem_edgeSet G).mp h)

/-- The incidence vector of the pullback of a graph along a map of the vertices. -/
theorem graphIncidence_comap_apply {W : Type*} (f : W → V) (G : SimpleGraph V) (e : Sym2 W) :
    graphIncidence (G.comap f) e = graphIncidence G (e.map f) := by
  induction e using Sym2.inductionOn with
  | _ a b => rfl

/-! ### The action on the edge space -/

theorem edgeAction_apply (g : Equiv.Perm V) (x : Sym2 V → ℝ) (e : Sym2 V) :
    edgeAction V g x e = x (e.map g.symm) := rfl

/-- The incidence vector of a graph relabelled by a permutation `g`, as a pullback along
`g⁻¹`. -/
theorem graphIncidence_comap (g : Equiv.Perm V) (G : SimpleGraph V) :
    graphIncidence (G.comap ⇑g.symm) = edgeAction V g (graphIncidence G) := by
  funext e
  induction e using Sym2.inductionOn with
  | _ a b => rfl

/-- The incidence vector of a graph relabelled by a permutation `g`. -/
theorem graphIncidence_map (g : Equiv.Perm V) (G : SimpleGraph V) :
    graphIncidence (G.map g.toEmbedding) = edgeAction V g (graphIncidence G) := by
  rw [← graphIncidence_comap, ← SimpleGraph.comap_symm]
  rfl

/-- The pullback of a tree along a bijection is a tree. -/
theorem isTree_comap {W : Type*} {G : SimpleGraph V} (hG : G.IsTree) (f : W ≃ V) :
    (G.comap ⇑f).IsTree :=
  (SimpleGraph.Iso.comap f G).isTree_iff.mpr hG

/-- The incidence vector of a spanning tree lies in the spanning tree polytope. -/
theorem graphIncidence_mem_spanningTreePolytope {T : SimpleGraph V} (hT : T.IsTree) :
    graphIncidence T ∈ spanningTreePolytope V :=
  subset_convexHull ℝ _ ⟨T, hT, rfl⟩

/-- The spanning tree polytope is invariant under the action on the edge space. -/
theorem edgeAction_mem_spanningTreePolytope (g : Equiv.Perm V) {x : Sym2 V → ℝ}
    (hx : x ∈ spanningTreePolytope V) : edgeAction V g x ∈ spanningTreePolytope V := by
  have hconv : Convex ℝ ((edgeAction V g : (Sym2 V → ℝ) →ᵃ[ℝ] (Sym2 V → ℝ)) ⁻¹'
      spanningTreePolytope V) :=
    (convex_convexHull ℝ _).affine_preimage _
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨T, hT, rfl⟩
  change edgeAction V g (graphIncidence T) ∈ spanningTreePolytope V
  rw [← graphIncidence_comap]
  exact graphIncidence_mem_spanningTreePolytope (isTree_comap hT g.symm)

/-! ### Forests -/

section Forest

/-- A forest on a nonempty finite set of vertices has fewer edges than vertices. -/
theorem acyclic_card_le [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    letI := Classical.decRel G.Adj
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨T, hGT, _, hT⟩ :=
    (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hG
  have hh := Finset.card_le_card (edgeFinset_mono hGT)
  have ht := hT.card_edgeFinset
  omega

/-- The sum of the entries of the incidence vector over the pairs inside a set, as a number of
edges. -/
theorem sum_graphIncidence_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) :
    letI := Classical.decRel G.Adj
    ∑ e ∈ U.sym2, graphIncidence G e = ((G.edgeFinset ∩ U.sym2).card : ℝ) := by
  classical
  simp only [graphIncidence]
  rw [← Finset.sum_filter]
  have hf : U.sym2.filter (fun e => e ∈ G.edgeSet) = G.edgeFinset ∩ U.sym2 := by
    ext e
    simp [and_comm]
  rw [hf]
  simp

/-- The sum of the entries of the incidence vector of a forest on a nonempty finite set of
vertices. -/
theorem sum_graphIncidence_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : ∑ e, graphIncidence G e ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  have h := sum_graphIncidence_sym2 G Finset.univ
  rw [Finset.sym2_univ] at h
  rw [h, Finset.inter_univ]
  have h1 : ((G.edgeFinset.card : ℕ) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast acyclic_card_le hG
  linarith

/-- **Forests.** A forest has at most `|U| - 1` edges inside a nonempty finite set `U` of
vertices. -/
theorem sum_graphIncidence_sym2_le {G : SimpleGraph V} (hG : G.IsAcyclic) (U : Finset V)
    (hU : U.Nonempty) : ∑ e ∈ U.sym2, graphIncidence G e ≤ (U.card : ℝ) - 1 := by
  classical
  have : Nonempty U := hU.to_subtype
  have h1 := sum_graphIncidence_le (hG.of_comap (Function.Embedding.subtype (· ∈ U)))
  rw [Fintype.card_coe] at h1
  refine le_trans (le_of_eq ?_) h1
  have h2 : U.sym2 = (Finset.univ : Finset (Sym2 U)).map
      (Function.Embedding.subtype (· ∈ U)).sym2Map := by
    rw [← Finset.sym2_univ, ← Finset.sym2_map, Finset.univ_eq_attach, Finset.attach_map_val]
  rw [h2, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (graphIncidence_comap_apply _ G e).symm

/-- A forest has at most `|U| - 1` edges inside a nonempty set `U` of vertices, as a statement
on numbers of edges. -/
theorem acyclic_subset_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (U : Finset V) (hU : U.Nonempty) :
    letI := Classical.decRel G.Adj
    (G.edgeFinset ∩ U.sym2).card + 1 ≤ U.card := by
  classical
  have h := sum_graphIncidence_sym2_le hG U hU
  rw [sum_graphIncidence_sym2] at h
  have h1 : (((G.edgeFinset ∩ U.sym2).card + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h1

/-- The incidence vector of a spanning tree has sum `|V| - 1`. -/
theorem sum_graphIncidence [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    ∑ e, graphIncidence G e = (Fintype.card V : ℝ) - 1 := by
  classical
  have h := sum_graphIncidence_sym2 G Finset.univ
  rw [Finset.sym2_univ] at h
  rw [h, Finset.inter_univ]
  have h1 := hG.card_edgeFinset
  have h2 : ((G.edgeFinset.card : ℕ) : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast h1
  linarith

end Forest

/-! ### Valid inequalities of the spanning tree polytope -/

/-- **The subtour inequalities are valid.** A point of the spanning tree polytope is
nonnegative, vanishes at the pairs `{a, a}`, has sum at most `|U| - 1` over the pairs inside
every nonempty set `U`, and has sum `|V| - 1`. -/
theorem spanningTreePolytope_valid [Fintype V] {x : Sym2 V → ℝ}
    (hx : x ∈ spanningTreePolytope V) :
    (∀ e, 0 ≤ x e) ∧ (∀ a, x s(a, a) = 0) ∧
      (∀ U : Finset V, U.Nonempty → ∑ e ∈ U.sym2, x e ≤ (U.card : ℝ) - 1) ∧
      ∑ e, x e = (Fintype.card V : ℝ) - 1 := by
  have hconv : Convex ℝ {x : Sym2 V → ℝ | (∀ e, 0 ≤ x e) ∧ (∀ a, x s(a, a) = 0) ∧
      (∀ U : Finset V, U.Nonempty → ∑ e ∈ U.sym2, x e ≤ (U.card : ℝ) - 1) ∧
      ∑ e, x e = (Fintype.card V : ℝ) - 1} := by
    intro x hx y hy a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine ⟨fun e => ?_, fun v => ?_, fun U hU => ?_, ?_⟩
    · have h1 := hx.1 e
      have h2 := hy.1 e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx.2.1 v, hy.2.1 v]
      ring
    · have h1 := hx.2.2.1 U hU
      have h2 := hy.2.2.1 U hU
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2.2, hy.2.2.2]
      ring
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨graphIncidence_nonneg T, graphIncidence_diag T,
    fun U hU => sum_graphIncidence_sym2_le hT.isAcyclic U hU, sum_graphIncidence hT⟩

end Lemmata.ExtendedFormulations

module

public import Lemmata.XCLowerBounds.Proof.Correlation
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# Stable set polytopes

The graph `H_n` has two vertices for every `i` in `Fin n`, one for each value of a bit `b i`, and
four vertices for every pair `i < j`, one for each value of the two bits `(b i, b j)`. Two
vertices are adjacent when they describe the same bits differently. The stable sets with one
vertex for every `i` and one for every pair are the consistent descriptions of a 0/1 vector `b`,
and they form a face of the stable set polytope. Reading off `b i` and `b i ∧ b j` projects this
face onto the correlation polytope.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

section General

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The characteristic vector of a finite set of vertices. -/
def charVector (S : Finset V) : V → ℝ := fun v => if v ∈ S then 1 else 0

theorem charVector_apply (S : Finset V) (v : V) : charVector S v = if v ∈ S then 1 else 0 := rfl

theorem charVector_of_mem {S : Finset V} {v : V} (h : v ∈ S) : charVector S v = 1 := by
  simp [charVector, h]

theorem charVector_of_notMem {S : Finset V} {v : V} (h : v ∉ S) : charVector S v = 0 := by
  simp [charVector, h]

theorem charVector_nonneg (S : Finset V) (v : V) : 0 ≤ charVector S v := by
  unfold charVector
  split_ifs <;> norm_num

/-- The stable set polytope as the convex hull of a family of points. -/
theorem stabPolytope_eq (G : SimpleGraph V) :
    stabPolytope G = convexHull ℝ (Set.range
      fun S : {S : Finset V // G.IsIndepSet (S : Set V)} => charVector S.1) := by
  unfold stabPolytope
  congr 1
  ext x
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, hS⟩, rfl⟩
  · rintro ⟨⟨S, hS⟩, rfl⟩
    exact ⟨S, hS, rfl⟩

/-- The stable set polytope of an induced subgraph is the image of the stable set polytope under
the restriction to the vertices of the subgraph. -/
theorem funLeft_image_stabPolytope {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    (LinearMap.funLeft ℝ ℝ f) '' stabPolytope H = stabPolytope G := by
  unfold stabPolytope
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    refine ⟨T.preimage f f.injective.injOn, ?_, ?_⟩
    · intro u hu v hv huv hadj
      have hu' : f u ∈ (T : Set W) := by simpa using hu
      have hv' : f v ∈ (T : Set W) := by simpa using hv
      exact hT hu' hv' (f.injective.ne huv) (f.map_adj_iff.mpr hadj)
    · funext v
      simp [LinearMap.funLeft_apply]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨_, ⟨S.map f.toEmbedding, ?_, rfl⟩, ?_⟩
    · intro a ha b hb hab hadj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact hS (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (fun h => hab (by rw [h]))
        (f.map_adj_iff.mp hadj)
    · funext v
      simp [LinearMap.funLeft_apply]

/-- The sum of a characteristic vector over a finite family of vertices counts the members of
the family in the set. -/
theorem sum_charVector_family {ι : Type*} [Fintype ι] (S : Finset V) (φ : ι → V) :
    ∑ k, charVector S (φ k) = ((Finset.univ.filter fun k => φ k ∈ S).card : ℝ) := by
  simp [charVector, Finset.sum_boole]

/-- A stable set contains at most one vertex of a family of pairwise adjacent vertices. -/
theorem sum_charVector_clique_le {ι : Type*} [Fintype ι] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (φ : ι → V) (hφ : ∀ k l, k ≠ l → G.Adj (φ k) (φ l)) :
    ∑ k, charVector S (φ k) ≤ 1 := by
  rw [sum_charVector_family]
  have h : (Finset.univ.filter fun k => φ k ∈ S).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k hk l hl => ?_
    by_contra hkl
    have hadj := hφ k l hkl
    exact hS (Finset.mem_coe.mpr (Finset.mem_filter.mp hk).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hl).2) hadj.ne hadj
  exact_mod_cast h

/-- If the characteristic vector of `S` sums to one over a family, the family meets `S`. -/
theorem exists_mem_of_sum_charVector {ι : Type*} [Fintype ι] (S : Finset V) (φ : ι → V)
    (h : ∑ k, charVector S (φ k) = 1) : ∃ k, φ k ∈ S := by
  rw [sum_charVector_family] at h
  have h1 : (Finset.univ.filter fun k => φ k ∈ S).card = 1 := by exact_mod_cast h
  have h2 : 0 < (Finset.univ.filter fun k => φ k ∈ S).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp h2
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

end General

/-! ### The graph `H_n` -/

/-- The pairs `i < j` of elements of `Fin n`: the edges of the complete graph. -/
abbrev OrdPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The vertices of the graph `H_n`: a pair `(i, s)` stands for `b i = s`, and a triple
`(p, s, s')` for a pair `p = (i, j)` with `i < j` stands for `b i = s` and `b j = s'`. -/
abbrev StabVertex (n : ℕ) := (Fin n × Bool) ⊕ (OrdPair n × Bool × Bool)

/-- Two vertices of `H_n` are in conflict: they are different descriptions of the same bit or
pair of bits, or a description of a bit and a description of a pair that disagree on this
bit. -/
def stabConflict (n : ℕ) : StabVertex n → StabVertex n → Prop
  | Sum.inl a, Sum.inl a' => a.1 = a'.1 ∧ a.2 ≠ a'.2
  | Sum.inr e, Sum.inr e' => e.1 = e'.1 ∧ e.2 ≠ e'.2
  | Sum.inl a, Sum.inr e => (a.1 = e.1.1.1 ∧ a.2 ≠ e.2.1) ∨ (a.1 = e.1.1.2 ∧ a.2 ≠ e.2.2)
  | Sum.inr e, Sum.inl a => (a.1 = e.1.1.1 ∧ a.2 ≠ e.2.1) ∨ (a.1 = e.1.1.2 ∧ a.2 ≠ e.2.2)

/-- The graph `H_n` of the paper, with `2 n + 4 (n choose 2)` vertices. -/
def stabGadget (n : ℕ) : SimpleGraph (StabVertex n) where
  Adj := stabConflict n
  symm := ⟨by
    rintro (a | e) (a' | e') h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨by
    rintro (a | e) h
    · exact h.2 rfl
    · exact h.2 rfl⟩

/-- The number of pairs `i < j`. -/
theorem card_ordPair (n : ℕ) : 2 * Fintype.card (OrdPair n) + n = n * n := by
  classical
  have h1 : Fintype.card (OrdPair n) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩
  have h3 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have e : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image fun i : Fin n => (i, i) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨p.1, Prod.ext rfl h⟩
      · rintro ⟨i, rfl⟩
        rfl
    rw [e, Finset.card_image_of_injective _ (fun i j h => (Prod.ext_iff.mp h).1),
      Finset.card_univ, Fintype.card_fin]
  have h4 : (Finset.univ : Finset (Fin n × Fin n)).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card +
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      rcases hp with hp | hp
      · exact absurd hq hp.ne
      · exact absurd hq.symm hp.ne
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact absurd hq (not_lt.mpr hp.le)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, h2, h3, ← h1] at h4
  omega

/-- The graph `H_n` has `2 n ^ 2` vertices. -/
theorem card_stabVertex (n : ℕ) : Fintype.card (StabVertex n) = 2 * n ^ 2 := by
  have h := card_ordPair n
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, sq]
  omega

/-! ### The face and its projection -/

section Gadget

variable {n : ℕ}

/-- The linear part of the function that defines the face: the sum of all coordinates. -/
def stabFaceLin (n : ℕ) : (StabVertex n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, ∑ s : Bool, LinearMap.proj (Sum.inl (i, s)) +
    ∑ p : OrdPair n, ∑ c : Bool × Bool, LinearMap.proj (Sum.inr (p, c))

/-- The affine function that defines the face `F`: the sum, over the cliques of the vertices
`i` and of the pairs `p`, of one minus the sum of the coordinates of the clique. -/
def stabFace (n : ℕ) : (StabVertex n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (StabVertex n → ℝ) ((n : ℝ) + Fintype.card (OrdPair n)) -
    (stabFaceLin n).toAffineMap

theorem stabFace_apply (x : StabVertex n → ℝ) :
    stabFace n x = ∑ i : Fin n, (1 - ∑ s : Bool, x (Sum.inl (i, s))) +
      ∑ p : OrdPair n, (1 - ∑ c : Bool × Bool, x (Sum.inr (p, c))) := by
  simp only [stabFace, stabFaceLin, AffineMap.coe_sub, AffineMap.coe_const, Pi.sub_apply,
    Function.const_apply, LinearMap.coe_toAffineMap, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The cliques of the vertices `i`. -/
theorem stabGadget_adj_inl (i : Fin n) (s s' : Bool) (h : s ≠ s') :
    (stabGadget n).Adj (Sum.inl (i, s)) (Sum.inl (i, s')) :=
  ⟨rfl, h⟩

/-- The cliques of the pairs `p`. -/
theorem stabGadget_adj_inr (p : OrdPair n) (c c' : Bool × Bool) (h : c ≠ c') :
    (stabGadget n).Adj (Sum.inr (p, c)) (Sum.inr (p, c')) :=
  ⟨rfl, fun h' => h h'⟩

/-- The terms of the function `stabFace` are nonnegative at a stable set. -/
theorem stabFace_terms_nonneg {S : Finset (StabVertex n)}
    (hS : (stabGadget n).IsIndepSet (S : Set (StabVertex n))) :
    (∀ i : Fin n, 0 ≤ 1 - ∑ s : Bool, charVector S (Sum.inl (i, s))) ∧
      ∀ p : OrdPair n, 0 ≤ 1 - ∑ c : Bool × Bool, charVector S (Sum.inr (p, c)) :=
  ⟨fun i => sub_nonneg.mpr (sum_charVector_clique_le hS (fun s : Bool => Sum.inl (i, s))
      fun s s' h => stabGadget_adj_inl i s s' h),
    fun p => sub_nonneg.mpr (sum_charVector_clique_le hS
      (fun c : Bool × Bool => Sum.inr (p, c)) fun c c' h => stabGadget_adj_inr p c c' h)⟩

/-- The function `stabFace` is nonnegative on the stable set polytope. -/
theorem stabFace_nonneg : ∀ x ∈ stabPolytope (stabGadget n), 0 ≤ stabFace n x := by
  have hconv : Convex ℝ ((stabFace n) ⁻¹' Set.Ici 0) := (convex_Ici 0).affine_preimage _
  intro x hx
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨S, hS, rfl⟩
  change 0 ≤ stabFace n (charVector S)
  rw [stabFace_apply]
  exact add_nonneg (Finset.sum_nonneg fun i _ => (stabFace_terms_nonneg hS).1 i)
    (Finset.sum_nonneg fun p _ => (stabFace_terms_nonneg hS).2 p)

/-- The vertex of `H_n` whose coordinate is the entry `(i, j)` of the projection: the vertex
`b i = 1` on the diagonal, and the vertex `b i = b j = 1` of the pair otherwise. -/
def pairVertex (i j : Fin n) : StabVertex n :=
  if h : i < j then Sum.inr (⟨(i, j), h⟩, true, true)
  else if h' : j < i then Sum.inr (⟨(j, i), h'⟩, true, true)
  else Sum.inl (i, true)

/-- **The projection** `π` from the space of the stable set polytope of `H_n` to the space of the
correlation polytope. -/
def stabProj (n : ℕ) : (StabVertex n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun x := fun i j => x (pairVertex i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stabProj_apply (x : StabVertex n → ℝ) (i j : Fin n) :
    stabProj n x i j = x (pairVertex i j) := rfl

/-- **From a stable set of the face to a vertex.** A stable set on which `stabFace` vanishes is
projected to the matrix `b bᵀ`, where `b i = 1` when the set contains the vertex `b i = 1`. -/
theorem stabProj_charVector {S : Finset (StabVertex n)}
    (hS : (stabGadget n).IsIndepSet (S : Set (StabVertex n)))
    (h0 : stabFace n (charVector S) = 0) :
    stabProj n (charVector S) =
      corPoint (Finset.univ.filter fun i : Fin n => Sum.inl (i, true) ∈ S) := by
  rw [stabFace_apply] at h0
  obtain ⟨hn1, hn2⟩ := stabFace_terms_nonneg hS
  have h1 := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ => hn1 i)
    (Finset.sum_nonneg fun p _ => hn2 p)).mp h0
  have hi0 : ∀ i : Fin n, ∑ s : Bool, charVector S (Sum.inl (i, s)) = 1 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn1 i).mp h1.1 i (Finset.mem_univ i)
    linarith
  have hp0 : ∀ p : OrdPair n, ∑ c : Bool × Bool, charVector S (Sum.inr (p, c)) = 1 := fun p => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hn2 p).mp h1.2 p (Finset.mem_univ p)
    linarith
  set β : Fin n → Bool := fun i => decide (Sum.inl (i, true) ∈ S) with hβ
  -- the set contains the vertex `b i = β i`
  have hi : ∀ i : Fin n, Sum.inl (i, β i) ∈ S := by
    intro i
    by_cases ht : Sum.inl (i, true) ∈ S
    · have : β i = true := by simp [hβ, ht]
      rw [this]
      exact ht
    · have hb : β i = false := by simp [hβ, ht]
      obtain ⟨s, hs⟩ := exists_mem_of_sum_charVector S (fun s : Bool => Sum.inl (i, s)) (hi0 i)
      rw [hb]
      cases s with
      | false => exact hs
      | true => exact absurd hs ht
  -- a vertex of a pair in the set agrees with `β`
  have hp : ∀ (p : OrdPair n) (c : Bool × Bool), Sum.inr (p, c) ∈ S →
      c = (β p.1.1, β p.1.2) := by
    intro p c hc
    have ha1 : ¬(stabGadget n).Adj (Sum.inl (p.1.1, β p.1.1)) (Sum.inr (p, c)) :=
      hS (Finset.mem_coe.mpr (hi p.1.1)) (Finset.mem_coe.mpr hc) Sum.inl_ne_inr
    have ha2 : ¬(stabGadget n).Adj (Sum.inl (p.1.2, β p.1.2)) (Sum.inr (p, c)) :=
      hS (Finset.mem_coe.mpr (hi p.1.2)) (Finset.mem_coe.mpr hc) Sum.inl_ne_inr
    have e1 : β p.1.1 = c.1 := by
      by_contra hne
      exact ha1 (Or.inl ⟨rfl, hne⟩)
    have e2 : β p.1.2 = c.2 := by
      by_contra hne
      exact ha2 (Or.inr ⟨rfl, hne⟩)
    exact Prod.ext e1.symm e2.symm
  have hpair : ∀ p : OrdPair n, Sum.inr (p, true, true) ∈ S ↔ β p.1.1 = true ∧ β p.1.2 = true := by
    intro p
    constructor
    · intro h
      have := hp p (true, true) h
      exact ⟨(Prod.ext_iff.mp this).1.symm, (Prod.ext_iff.mp this).2.symm⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨c, hc⟩ := exists_mem_of_sum_charVector S (fun c : Bool × Bool => Sum.inr (p, c))
        (hp0 p)
      have := hp p c hc
      rw [h1, h2] at this
      rw [← this]
      exact hc
  have hβt : ∀ i : Fin n, β i = true ↔ Sum.inl (i, true) ∈ S := fun i => by simp [hβ]
  ext i j
  rw [stabProj_apply, corPoint]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold pairVertex
  by_cases hij : i < j
  · simp only [hij, ↓reduceDIte]
    rw [charVector_apply]
    simp only [hpair ⟨(i, j), hij⟩, hβt]
  · by_cases hji : j < i
    · simp only [hij, hji, ↓reduceDIte]
      rw [charVector_apply]
      simp only [hpair ⟨(j, i), hji⟩, hβt, and_comm]
    · have e : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
      subst e
      simp only [hij, ↓reduceDIte, and_self]
      rw [charVector_apply]

/-- The stable set of `H_n` that describes the 0/1 vector `β`. -/
def stabSet (β : Fin n → Bool) : Finset (StabVertex n) :=
  (Finset.univ.image fun i : Fin n => (Sum.inl (i, β i) : StabVertex n)) ∪
    Finset.univ.image fun p : OrdPair n => (Sum.inr (p, β p.1.1, β p.1.2) : StabVertex n)

theorem inl_mem_stabSet (β : Fin n → Bool) (i : Fin n) (s : Bool) :
    (Sum.inl (i, s) : StabVertex n) ∈ stabSet β ↔ s = β i := by
  simp only [stabSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, exists_false, or_false]
  constructor
  · rintro ⟨i', rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨i, rfl, rfl⟩

theorem inr_mem_stabSet (β : Fin n → Bool) (p : OrdPair n) (c : Bool × Bool) :
    (Sum.inr (p, c) : StabVertex n) ∈ stabSet β ↔ c = (β p.1.1, β p.1.2) := by
  simp only [stabSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    reduceCtorEq, exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨p', rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨p, rfl, rfl⟩

/-- The set of a 0/1 vector is stable. -/
theorem stabSet_isIndepSet (β : Fin n → Bool) :
    (stabGadget n).IsIndepSet (stabSet β : Set (StabVertex n)) := by
  intro v hv w hw _ hadj
  rw [Finset.mem_coe] at hv hw
  rcases v with ⟨i, s⟩ | ⟨p, c⟩ <;> rcases w with ⟨i', s'⟩ | ⟨p', c'⟩
  · rw [inl_mem_stabSet] at hv hw
    obtain ⟨h1, h2⟩ := hadj
    change i = i' at h1
    change s ≠ s' at h2
    subst h1
    exact h2 (hv.trans hw.symm)
  · rw [inl_mem_stabSet] at hv
    rw [inr_mem_stabSet] at hw
    subst hv hw
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change i = p'.1.1 at h1
      exact h2 (by rw [h1])
    · change i = p'.1.2 at h1
      exact h2 (by rw [h1])
  · rw [inr_mem_stabSet] at hv
    rw [inl_mem_stabSet] at hw
    subst hv hw
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change i' = p.1.1 at h1
      exact h2 (by rw [h1])
    · change i' = p.1.2 at h1
      exact h2 (by rw [h1])
  · rw [inr_mem_stabSet] at hv hw
    obtain ⟨h1, h2⟩ := hadj
    change p = p' at h1
    subst h1
    exact h2 (hv.trans hw.symm)

/-- The set of a 0/1 vector has exactly one vertex in every clique. -/
theorem stabFace_stabSet (β : Fin n → Bool) : stabFace n (charVector (stabSet β)) = 0 := by
  rw [stabFace_apply]
  have h1 : ∀ i : Fin n, ∑ s : Bool, charVector (stabSet β) (Sum.inl (i, s)) = 1 := by
    intro i
    rw [Fintype.sum_bool, charVector_apply, charVector_apply]
    simp only [inl_mem_stabSet]
    cases β i <;> simp
  have h2 : ∀ p : OrdPair n, ∑ c : Bool × Bool, charVector (stabSet β) (Sum.inr (p, c)) = 1 := by
    intro p
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [charVector_apply, inr_mem_stabSet, Prod.mk.injEq]
    cases β p.1.1 <;> cases β p.1.2 <;> simp
  simp only [h1, h2, sub_self, Finset.sum_const_zero, add_zero]

/-- **From a vertex to a stable set of the face.** The set of the indicator vector of `b` is
projected to `b bᵀ`. -/
theorem stabProj_stabSet (b : Finset (Fin n)) :
    stabProj n (charVector (stabSet fun i => decide (i ∈ b))) = corPoint b := by
  ext i j
  rw [stabProj_apply, corPoint, charVector_apply]
  unfold pairVertex
  by_cases hij : i < j
  · simp only [hij, ↓reduceDIte, inr_mem_stabSet, Prod.mk.injEq]
    simp
  · by_cases hji : j < i
    · simp only [hij, hji, ↓reduceDIte, inr_mem_stabSet, Prod.mk.injEq]
      simp [and_comm]
    · have e : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
      subst e
      simp only [hij, ↓reduceDIte, inl_mem_stabSet, and_self]
      simp

end Gadget

namespace Proof

/-- **Faces and projections.** The image of an affine slice of a set under an affine map has at
most the extension complexity of the set. -/
theorem xc_face_extension {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (P : Set E) (g : E →ᵃ[ℝ] ℝ) (π : E →ᵃ[ℝ] E') :
    xc (π '' (P ∩ {x | g x = 0})) ≤ xc P := by
  have e : P ∩ {x | g x = 0} = P ∩ (zeroLocus fun _ : Unit => g : Set E) := by
    ext x
    simp [mem_zeroLocus]
  rw [e]
  exact (xc_image π _).trans (xc_slice P _)

/-- **Induced subgraphs.** The extension complexity of the stable set polytope of an induced
subgraph is at most that of the graph. -/
theorem xc_stab_mono {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : xc (stabPolytope G) ≤ xc (stabPolytope H) := by
  rw [← funLeft_image_stabPolytope f]
  exact xc_image (LinearMap.funLeft ℝ ℝ f).toAffineMap _

/-- **The face of the stable set polytope of `H_n`.** The projection maps the face where
`stabFace` vanishes onto the correlation polytope. -/
theorem stab_face_cor (n : ℕ) :
    (stabProj n) '' (stabPolytope (stabGadget n) ∩ {x | stabFace n x = 0}) =
      corPolytope (Fin n) := by
  have hnonneg : ∀ S : {S : Finset (StabVertex n) //
      (stabGadget n).IsIndepSet (S : Set (StabVertex n))}, 0 ≤ stabFace n (charVector S.1) :=
    fun S => stabFace_nonneg _ (subset_convexHull ℝ _ ⟨S.1, S.2, rfl⟩)
  rw [stabPolytope_eq, convexHull_face _ _ hnonneg, LinearMap.image_convexHull, corPolytope]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨⟨S, hS⟩, hg, rfl⟩, rfl⟩
    exact ⟨_, (stabProj_charVector hS hg).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨⟨stabSet fun i => decide (i ∈ b), stabSet_isIndepSet _⟩, stabFace_stabSet _, rfl⟩,
      stabProj_stabSet b⟩

/-- The correlation polytope has at most the extension complexity of the stable set polytope of
`H_n`. -/
theorem xc_cor_le_stab (n : ℕ) :
    xc (corPolytope (Fin n)) ≤ xc (stabPolytope (stabGadget n)) := by
  rw [← stab_face_cor n]
  exact xc_face_extension _ (stabFace n) (stabProj n).toAffineMap

/-- **Stable set polytopes.** For every `n ≥ 2` there is a graph on `n` vertices whose stable set
polytope has extension complexity at least `(3/2) ^ ⌊√(n/2)⌋`. -/
theorem xc_stabPolytope (n : ℕ) (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∀ r : ℕ, xc (stabPolytope G) ≤ r →
      (3 / 2 : ℝ) ^ Nat.sqrt (n / 2) ≤ r := by
  set p := Nat.sqrt (n / 2) with hp
  have hp1 : 0 < p := Nat.sqrt_pos.mpr (by omega)
  have hp2 : 2 * p ^ 2 ≤ n := by
    have h : p ^ 2 ≤ n / 2 := by
      rw [hp]
      exact Nat.sqrt_le' _
    omega
  have hcard : Fintype.card (StabVertex p) ≤ Fintype.card (Fin n) := by
    rw [card_stabVertex, Fintype.card_fin]
    exact hp2
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨(stabGadget p).map f, fun r hr => ?_⟩
  have h1 : xc (corPolytope (Fin p)) ≤ r :=
    ((xc_cor_le_stab p).trans (xc_stab_mono (SimpleGraph.Embedding.map f (stabGadget p)))).trans hr
  have hne : Nonempty (Fin p) := ⟨⟨0, hp1⟩⟩
  have h2 := xc_corPolytope r h1
  rwa [Fintype.card_fin] at h2

end Proof

end Lemmata.XCLowerBounds

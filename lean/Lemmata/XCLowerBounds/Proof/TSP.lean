module

public import Lemmata.XCLowerBounds.Proof.TSPFace
public import Lemmata.XCLowerBounds.Proof.Cut
public import Mathlib.Logic.Equiv.Option

@[expose] public section

/-!
# Traveling salesman polytopes

The extension complexity of the traveling salesman polytope does not decrease when a vertex is
added: the tours that use a fixed edge at the new vertex form a face, and contracting this edge
projects the face onto the polytope of the smaller graph. With the face that projects onto the
correlation polytope this gives the lower bound for every number of vertices.
-/

namespace Lemmata.XCLowerBounds

open Equiv Lemmata.ExtendedFormulations

/-! ### Renaming the vertices -/

section Rename

variable {V W : Type*}

theorem permCongr_pow_apply (e : V ≃ W) (p : Perm V) (i : ℕ) (y : W) :
    (e.permCongr p ^ i) y = e ((p ^ i) (e.symm y)) := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
    simp

theorem permCongr_isCycleOn [Finite V] (e : V ≃ W) {p : Perm V} (hp : p.IsCycleOn Set.univ) :
    (e.permCongr p).IsCycleOn Set.univ := by
  refine ⟨Set.bijOn_univ.mpr (e.permCongr p).bijective, fun x _ y _ => ?_⟩
  obtain ⟨i, hi⟩ :=
    (hp.2 (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y))).exists_nat_pow_eq
  exact ⟨(i : ℕ), by rw [zpow_natCast, permCongr_pow_apply, hi, Equiv.apply_symm_apply]⟩

/-- The tour of a renamed permutation, on a renamed edge. -/
theorem tourVector_permCongr (e : V ≃ W) (τ : Perm W) (z : {z : Sym2 V // ¬z.IsDiag}) :
    tourVector τ (edgeMap e.toEmbedding z) = tourVector (e.symm.permCongr τ) z := by
  classical
  obtain ⟨z, hz⟩ := z
  induction z using Sym2.ind with
  | _ u v =>
    have h' : ¬(s(e u, e v)).IsDiag := by
      rw [Sym2.mk_isDiag_iff] at hz ⊢
      exact fun h => hz (e.injective h)
    have e1 : edgeMap e.toEmbedding ⟨s(u, v), hz⟩ = ⟨s(e u, e v), h'⟩ := Subtype.ext rfl
    rw [e1, tourVector_mk, tourVector_mk]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_eq]

/-- Renaming the vertices maps the traveling salesman polytope onto itself. -/
theorem funLeft_image_tspPolytope [Finite V] [Finite W] (e : V ≃ W) :
    (LinearMap.funLeft ℝ ℝ (edgeMap e.toEmbedding)) '' tspPolytope W = tspPolytope V := by
  unfold tspPolytope
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨e.symm.permCongr τ, permCongr_isCycleOn e.symm hτ,
      funext fun z => tourVector_permCongr e τ z⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨_, ⟨e.permCongr σ, permCongr_isCycleOn e hσ, rfl⟩, funext fun z => ?_⟩
    change tourVector (e.permCongr σ) (edgeMap e.toEmbedding z) = _
    rw [tourVector_permCongr]
    congr 1
    ext v
    simp

theorem xc_tsp_equiv [Finite V] [Finite W] (e : V ≃ W) :
    xc (tspPolytope V) ≤ xc (tspPolytope W) := by
  rw [← funLeft_image_tspPolytope e]
  exact xc_image (LinearMap.funLeft ℝ ℝ (edgeMap e.toEmbedding)).toAffineMap _

end Rename

/-! ### Contracting an edge -/

section Contract

variable {V : Type*} [DecidableEq V]

/-- A function on the edges of the complete graph, extended by zero to all unordered pairs. -/
def edgeVal (x : {z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) (z : Sym2 (Option V)) : ℝ :=
  if h : z.IsDiag then 0 else x ⟨z, h⟩

theorem edgeVal_add (x y : {z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) (z : Sym2 (Option V)) :
    edgeVal (x + y) z = edgeVal x z + edgeVal y z := by
  unfold edgeVal
  split_ifs <;> simp

theorem edgeVal_smul (c : ℝ) (x : {z : Sym2 (Option V) // ¬z.IsDiag} → ℝ)
    (z : Sym2 (Option V)) : edgeVal (c • x) z = c * edgeVal x z := by
  unfold edgeVal
  split_ifs <;> simp

theorem edgeVal_tourVector (τ : Perm (Option V)) {a b : Option V} (hab : a ≠ b) :
    edgeVal (tourVector τ) s(a, b) = if τ a = b ∨ τ b = a then 1 else 0 := by
  have h : ¬(s(a, b)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    exact hab
  simp only [edgeVal, h, ↓reduceDIte]
  exact tourVector_mk τ a b h

/-- The contraction of the edge between the new vertex `none` and the vertex `v₀`, on a pair of
vertices: the coordinate of the edge `{u, v}`, plus the coordinate of the edge from the new
vertex to the other end if one end is `v₀`. -/
def contractFun (v₀ : V) (x : {z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) (u v : V) : ℝ :=
  edgeVal x s(some u, some v) + (if u = v₀ then edgeVal x s(none, some v) else 0) +
    if v = v₀ then edgeVal x s(none, some u) else 0

theorem contractFun_comm (v₀ : V) (x : {z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) (u v : V) :
    contractFun v₀ x u v = contractFun v₀ x v u := by
  unfold contractFun
  rw [Sym2.eq_swap (a := some u)]
  ring

/-- **The contraction map** from the space of the traveling salesman polytope on `Option V` to
the space of the traveling salesman polytope on `V`. -/
def contract (v₀ : V) :
    ({z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) →ₗ[ℝ] ({z : Sym2 V // ¬z.IsDiag} → ℝ) where
  toFun x := fun z => Sym2.lift ⟨contractFun v₀ x, contractFun_comm v₀ x⟩ z.1
  map_add' x y := by
    funext ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ u v =>
      change contractFun v₀ (x + y) u v = contractFun v₀ x u v + contractFun v₀ y u v
      unfold contractFun
      simp only [edgeVal_add]
      split_ifs <;> ring
  map_smul' c x := by
    funext ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ u v =>
      change contractFun v₀ (c • x) u v = c * contractFun v₀ x u v
      unfold contractFun
      simp only [edgeVal_smul]
      split_ifs <;> ring

theorem contract_mk (v₀ : V) (x : {z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) (u v : V)
    (h : ¬(s(u, v)).IsDiag) : contract v₀ x ⟨s(u, v), h⟩ = contractFun v₀ x u v := rfl

theorem ite_add_ite_of_not_and (P Q : Prop) [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) :
    (if P then (1 : ℝ) else 0) + (if Q then 1 else 0) = if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

/-- **Contracting a tour.** A tour of `Option V` that goes from the new vertex to `v₀` is
contracted to the tour of `V` that skips the new vertex. -/
theorem contract_tourVector [Fintype V] {v₀ : V} (τ : Perm (Option V))
    (hτ : τ.IsCycleOn Set.univ) (hV : 3 ≤ Fintype.card V) (h0 : τ none = some v₀) :
    Perm.IsCycleOn (removeNone τ) Set.univ ∧
      contract v₀ (tourVector τ) = tourVector (removeNone τ) := by
  have hcard : 3 ≤ Fintype.card (Option V) := by
    rw [Fintype.card_option]
    omega
  have h2 := no_two_cycle hτ hcard
  -- the vertex before the new vertex
  obtain ⟨a, ha⟩ : ∃ a, τ (some a) = none := by
    have hx' : τ (τ.symm none) = none := Equiv.apply_symm_apply τ none
    rcases hx : τ.symm none with _ | a
    · rw [hx, h0] at hx'
      exact absurd hx' (by simp)
    · rw [hx] at hx'
      exact ⟨a, hx'⟩
  have hσa : removeNone τ a = v₀ := Option.some.inj ((removeNone_none τ ha).trans h0)
  have hσs : ∀ u w, τ (some u) = some w → removeNone τ u = w := fun u w h =>
    Option.some.inj ((removeNone_some τ ⟨w, h⟩).trans h)
  have ha0 : a ≠ v₀ := by
    rintro rfl
    exact h2 none (by rw [h0, ha])
  have hnone : ∀ u, τ (some u) = none ↔ u = a := fun u =>
    ⟨fun h => Option.some.inj (τ.injective (h.trans ha.symm)), fun h => h ▸ ha⟩
  have hsome : ∀ u w, τ (some u) = some w ↔ (u ≠ a ∧ removeNone τ u = w) := by
    intro u w
    constructor
    · intro h
      refine ⟨fun hu => ?_, hσs u w h⟩
      rw [hu, ha] at h
      exact absurd h (by simp)
    · rintro ⟨hu, hw⟩
      rcases hx : τ (some u) with _ | w'
      · exact absurd ((hnone u).mp hx) hu
      · exact congrArg some ((hσs u w' hx).symm.trans hw)
  -- the contracted permutation is a tour
  have hP : ∀ y : Option V, Perm.SameCycle (removeNone τ) v₀ (y.getD a) := by
    refine cycle_induction hτ (fun y => Perm.SameCycle (removeNone τ) v₀ (y.getD a)) (some v₀)
      (Perm.SameCycle.refl _ _) ?_
    rintro (_ | w) hw
    · simp only [h0, Option.getD_some]
      exact Perm.SameCycle.refl _ _
    · change Perm.SameCycle (removeNone τ) v₀ w at hw
      rcases hx : τ (some w) with _ | w'
      · simp only [Option.getD_none]
        rw [← (hnone w).mp hx]
        exact hw
      · simp only [Option.getD_some]
        rw [← hσs w w' hx]
        exact Perm.sameCycle_apply_right.mpr hw
  have hcyc : Perm.IsCycleOn (removeNone τ) Set.univ :=
    isCycleOn_univ_of_sameCycle v₀ fun w => hP (some w)
  refine ⟨hcyc, ?_⟩
  have h2σ := no_two_cycle hcyc hV
  funext ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      rw [Sym2.mk_isDiag_iff] at hz
      exact hz
    rw [contract_mk, tourVector_mk]
    unfold contractFun
    have e1 : edgeVal (tourVector τ) s(some u, some v) =
        if (u ≠ a ∧ removeNone τ u = v) ∨ (v ≠ a ∧ removeNone τ v = u) then 1 else 0 := by
      rw [edgeVal_tourVector τ (by simpa using huv)]
      simp only [hsome]
    have e2 : ∀ w, edgeVal (tourVector τ) s(none, some w) =
        if w = v₀ ∨ w = a then 1 else 0 := by
      intro w
      rw [edgeVal_tourVector τ (by simp)]
      simp only [h0, hnone, Option.some.injEq, eq_comm (a := v₀)]
    rw [e1, e2, e2]
    by_cases hua : u = a
    · have hva : v ≠ a := fun h => huv (hua.trans h.symm)
      have c1 : ((u ≠ a ∧ removeNone τ u = v) ∨ (v ≠ a ∧ removeNone τ v = u)) ↔
          removeNone τ v = u := by
        constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact absurd hua h
          · exact h
        · exact fun h => Or.inr ⟨hva, h⟩
      have c2 : ¬u = v₀ := fun h => ha0 (hua.symm.trans h)
      have c3 : u = v₀ ∨ u = a := Or.inr hua
      have c4 : (removeNone τ u = v ∨ removeNone τ v = u) ↔ (v = v₀ ∨ removeNone τ v = u) := by
        rw [hua, hσa, eq_comm (a := v₀)]
      have t2 : (if u = v₀ then (if v = v₀ ∨ v = a then (1 : ℝ) else 0) else 0) = 0 := by
        simp only [c2, ↓reduceIte]
      have t3 : (if v = v₀ then (if u = v₀ ∨ u = a then (1 : ℝ) else 0) else 0) =
          if v = v₀ then 1 else 0 := by
        simp only [c3, ↓reduceIte]
      rw [t2, t3, add_zero]
      simp only [c1, c4]
      rw [add_comm]
      refine ite_add_ite_of_not_and _ _ ?_
      rintro ⟨h1, h3⟩
      refine h2σ u ?_
      rw [hua, hσa, ← h1, h3]
      exact hua
    · by_cases hva : v = a
      · have c1 : ((u ≠ a ∧ removeNone τ u = v) ∨ (v ≠ a ∧ removeNone τ v = u)) ↔
            removeNone τ u = v := by
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact h
            · exact absurd hva h
          · exact fun h => Or.inl ⟨hua, h⟩
        have c2 : ¬v = v₀ := fun h => ha0 (hva.symm.trans h)
        have c3 : v = v₀ ∨ v = a := Or.inr hva
        have c4 : (removeNone τ u = v ∨ removeNone τ v = u) ↔
            (removeNone τ u = v ∨ u = v₀) := by
          rw [hva, hσa, eq_comm (a := v₀)]
        have t2 : (if u = v₀ then (if v = v₀ ∨ v = a then (1 : ℝ) else 0) else 0) =
            if u = v₀ then 1 else 0 := by
          simp only [c3, ↓reduceIte]
        have t3 : (if v = v₀ then (if u = v₀ ∨ u = a then (1 : ℝ) else 0) else 0) = 0 := by
          simp only [c2, ↓reduceIte]
        rw [t2, t3, add_zero]
        simp only [c1, c4]
        refine ite_add_ite_of_not_and _ _ ?_
        rintro ⟨h1, h3⟩
        refine h2σ a ?_
        rw [hσa, ← h3, h1, hva]
      · have c1 : ((u ≠ a ∧ removeNone τ u = v) ∨ (v ≠ a ∧ removeNone τ v = u)) ↔
            (removeNone τ u = v ∨ removeNone τ v = u) := by
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl ⟨hua, h⟩
            · exact Or.inr ⟨hva, h⟩
        have hsec : (if u = v₀ then (if v = v₀ ∨ v = a then (1 : ℝ) else 0) else 0) = 0 := by
          by_cases hu0 : u = v₀
          · have : ¬(v = v₀ ∨ v = a) := by
              rintro (h | h)
              · exact huv (hu0.trans h.symm)
              · exact hva h
            simp only [hu0, this, ↓reduceIte]
          · simp only [hu0, ↓reduceIte]
        have hthd : (if v = v₀ then (if u = v₀ ∨ u = a then (1 : ℝ) else 0) else 0) = 0 := by
          by_cases hv0 : v = v₀
          · have : ¬(u = v₀ ∨ u = a) := by
              rintro (h | h)
              · exact huv (h.trans hv0.symm)
              · exact hua h
            simp only [hv0, this, ↓reduceIte]
          · simp only [hv0, ↓reduceIte]
        rw [hsec, hthd, add_zero, add_zero]
        simp only [c1]

/-- The tour of `Option V` that visits the new vertex right before `v₀`. -/
def insertNone (v₀ : V) (σ : Perm V) : Perm (Option V) :=
  swap none (some v₀) * optionCongr σ

theorem insertNone_none (v₀ : V) (σ : Perm V) : insertNone v₀ σ none = some v₀ := by
  simp [insertNone]

theorem insertNone_some (v₀ : V) (σ : Perm V) (v : V) :
    insertNone v₀ σ (some v) = if σ v = v₀ then none else some (σ v) := by
  simp only [insertNone, Perm.mul_apply, optionCongr_apply, Option.map_some]
  by_cases h : σ v = v₀
  · simp only [h, ↓reduceIte, swap_apply_right]
  · simp only [h, ↓reduceIte]
    exact swap_apply_of_ne_of_ne (by simp) (by simpa using h)

theorem removeNone_insertNone (v₀ : V) (σ : Perm V) : removeNone (insertNone v₀ σ) = σ := by
  ext v
  apply Option.some.inj
  by_cases h : σ v = v₀
  · have h1 : insertNone v₀ σ (some v) = none := by simp only [insertNone_some, h, ↓reduceIte]
    rw [removeNone_none _ h1, insertNone_none, h]
  · have h1 : insertNone v₀ σ (some v) = some (σ v) := by
      simp only [insertNone_some, h, ↓reduceIte]
    rw [removeNone_some _ ⟨σ v, h1⟩, h1]

theorem insertNone_isCycleOn [Finite V] (v₀ : V) {σ : Perm V} (hσ : σ.IsCycleOn Set.univ) :
    (insertNone v₀ σ).IsCycleOn Set.univ := by
  have hbase : (insertNone v₀ σ).SameCycle none (some v₀) := by
    rw [← insertNone_none v₀ σ]
    exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
  have hP : ∀ w, (insertNone v₀ σ).SameCycle none (some w) := by
    refine cycle_induction hσ (fun w => (insertNone v₀ σ).SameCycle none (some w)) v₀ hbase ?_
    intro w hw
    by_cases h : σ w = v₀
    · rw [h]
      exact hbase
    · have h1 : insertNone v₀ σ (some w) = some (σ w) := by
        simp only [insertNone_some, h, ↓reduceIte]
      rw [← h1]
      exact Perm.sameCycle_apply_right.mpr hw
  refine isCycleOn_univ_of_sameCycle none ?_
  rintro (_ | w)
  · exact Perm.SameCycle.refl _ _
  · exact hP w

/-- The edge between the new vertex and `v₀`. -/
def newEdge (v₀ : V) : {z : Sym2 (Option V) // ¬z.IsDiag} :=
  ⟨s(none, some v₀), by simp⟩

/-- One minus the coordinate of the edge between the new vertex and `v₀`: this function is
nonnegative on the traveling salesman polytope and vanishes on the tours that use the edge. -/
def contractFace (v₀ : V) : ({z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ 1 - (LinearMap.proj (newEdge v₀)).toAffineMap

omit [DecidableEq V] in
theorem contractFace_apply (v₀ : V) (x : {z : Sym2 (Option V) // ¬z.IsDiag} → ℝ) :
    contractFace v₀ x = 1 - x (newEdge v₀) := by
  simp [contractFace]

/-- **The face of the tours through a fixed edge** is contracted onto the traveling salesman
polytope of the smaller graph. -/
theorem contract_image [Fintype V] (hV : 3 ≤ Fintype.card V) (v₀ : V) :
    (contract v₀) '' (tspPolytope (Option V) ∩ {x | contractFace v₀ x = 0}) =
      tspPolytope V := by
  have hnonneg : ∀ τ : {τ : Perm (Option V) // τ.IsCycleOn Set.univ},
      0 ≤ contractFace v₀ (tourVector τ.1) := fun τ => by
    rw [contractFace_apply]
    exact sub_nonneg.mpr (tourVector_le_one _ _)
  rw [tspPolytope_eq (Option V), convexHull_face _ _ hnonneg, LinearMap.image_convexHull,
    tspPolytope]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨⟨τ, hτ⟩, hg, rfl⟩, rfl⟩
    have hg0 : contractFace v₀ (tourVector τ) = 0 := hg
    rw [contractFace_apply] at hg0
    have hcond : τ none = some v₀ ∨ τ (some v₀) = none := by
      by_contra hc
      have h1 : tourVector τ (newEdge v₀) = 0 := by
        rw [newEdge, tourVector_mk]
        simp only [hc, ↓reduceIte]
      rw [h1] at hg0
      norm_num at hg0
    rcases hcond with h | h
    · obtain ⟨h1, h3⟩ := contract_tourVector τ hτ hV h
      exact ⟨removeNone τ, h1, h3⟩
    · have h' : τ⁻¹ none = some v₀ := by
        rw [Perm.inv_eq_iff_eq]
        exact h.symm
      obtain ⟨h1, h3⟩ := contract_tourVector τ⁻¹ hτ.inv hV h'
      refine ⟨removeNone τ⁻¹, h1, ?_⟩
      change contract v₀ (tourVector τ) = _
      rw [← tourVector_inv τ]
      exact h3
  · rintro ⟨σ, hσ, rfl⟩
    have hτ := insertNone_isCycleOn v₀ hσ
    obtain ⟨_, h3⟩ := contract_tourVector (insertNone v₀ σ) hτ hV (insertNone_none v₀ σ)
    refine ⟨_, ⟨⟨insertNone v₀ σ, hτ⟩, ?_, rfl⟩, by
      change contract v₀ (tourVector (insertNone v₀ σ)) = _
      rw [h3, removeNone_insertNone]⟩
    change contractFace v₀ (tourVector (insertNone v₀ σ)) = 0
    rw [contractFace_apply, newEdge, tourVector_mk]
    simp [insertNone_none]

end Contract

namespace Proof

/-- Adding a vertex does not decrease the extension complexity of the traveling salesman
polytope. -/
theorem xc_tsp_option {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) :
    xc (tspPolytope V) ≤ xc (tspPolytope (Option V)) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  rw [← contract_image hV v₀]
  exact xc_face_extension _ (contractFace v₀) (contract v₀).toAffineMap

/-- **More vertices.** The extension complexity of the traveling salesman polytope is monotone
in the number of vertices, from three vertices on. -/
theorem xc_tsp_mono {V W : Type*} [Fintype V] [Fintype W] (hV : 3 ≤ Fintype.card V)
    (h : Fintype.card V ≤ Fintype.card W) : xc (tspPolytope V) ≤ xc (tspPolytope W) := by
  have key : ∀ d : ℕ, xc (tspPolytope (Fin (Fintype.card V))) ≤
      xc (tspPolytope (Fin (Fintype.card V + d))) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      refine ih.trans ?_
      have h1 : xc (tspPolytope (Fin (Fintype.card V + d))) ≤
          xc (tspPolytope (Option (Fin (Fintype.card V + d)))) :=
        xc_tsp_option (by rw [Fintype.card_fin]; omega)
      exact h1.trans (xc_tsp_equiv (finSuccEquiv (Fintype.card V + d)).symm)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  exact ((xc_tsp_equiv (Fintype.equivFin V)).trans (key d)).trans
    (xc_tsp_equiv (Fintype.equivFinOfCardEq hd).symm)

/-- The correlation polytope has at most the extension complexity of the traveling salesman
polytope of the lifted graph of its formula. -/
theorem xc_cor_le_tsp {n : ℕ} (hn : 1 ≤ n) :
    xc (corPolytope (Fin n)) ≤ xc (tspPolytope (TNode n × Fin 3)) := by
  rw [← tsp_face_cor hn]
  exact xc_face_extension _ (liftFace (TArc n)).toAffineMap (tspProj hn).toAffineMap

/-- **Traveling salesman polytopes.** For `n ≥ 39` vertices the extension complexity of the
traveling salesman polytope is at least `(3/2) ^ ⌊√(n/39)⌋`. -/
theorem xc_tspPolytope {V : Type*} [Fintype V] (hV : 39 ≤ Fintype.card V) (r : ℕ)
    (h : xc (tspPolytope V) ≤ r) : (3 / 2 : ℝ) ^ Nat.sqrt (Fintype.card V / 39) ≤ r := by
  set p := Nat.sqrt (Fintype.card V / 39) with hp
  have hp1 : 0 < p := Nat.sqrt_pos.mpr (by omega)
  have hp2 : 39 * p ^ 2 ≤ Fintype.card V := by
    have h' : p ^ 2 ≤ Fintype.card V / 39 := by
      rw [hp]
      exact Nat.sqrt_le' _
    omega
  have hc := card_tNode p
  have hc8 := card_tNode_ge hp1
  have hcard : Fintype.card (TNode p × Fin 3) ≤ Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  have hcard3 : 3 ≤ Fintype.card (TNode p × Fin 3) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  have h1 : xc (corPolytope (Fin p)) ≤ r :=
    ((xc_cor_le_tsp hp1).trans (xc_tsp_mono hcard3 hcard)).trans h
  have hne : Nonempty (Fin p) := ⟨⟨0, hp1⟩⟩
  have h2 := xc_corPolytope r h1
  rwa [Fintype.card_fin] at h2

end Proof

end Lemmata.XCLowerBounds

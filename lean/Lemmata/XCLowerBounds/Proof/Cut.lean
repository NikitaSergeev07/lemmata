module

public import Lemmata.XCLowerBounds.Proof.Correlation
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# The cut polytope

The covariance map of De Simone: the correlation polytope of an `n`-element set is linearly
isomorphic to the cut polytope of the complete graph on `n + 1` vertices. One vertex of the
graph is distinguished; a cut is described by the side that does not contain this vertex.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

variable {α : Type*} [DecidableEq α]

/-- The cut vector at an edge `{u, v}`. -/
theorem cutVector_mk {V : Type*} [DecidableEq V] (X : Finset V) (u v : V)
    (h : ¬(s(u, v)).IsDiag) :
    cutVector X ⟨s(u, v), h⟩ = if (u ∈ X ↔ v ∈ X) then 0 else 1 := rfl

/-- The edge of the complete graph on `Option α` between the distinguished vertex and `i`. -/
def edgeNone (i : α) : {e : Sym2 (Option α) // ¬e.IsDiag} :=
  ⟨s(none, some i), by simp⟩

/-- The edge of the complete graph on `Option α` between two different elements of `α`. -/
def edgeSome {i j : α} (h : i ≠ j) : {e : Sym2 (Option α) // ¬e.IsDiag} :=
  ⟨s(some i, some j), by simpa using h⟩

/-- The covariance map as a function: `y i i = x {*, i}` and
`y i j = (x {*, i} + x {*, j} - x {i, j}) / 2` for `i ≠ j`, where `*` is the distinguished
vertex. -/
noncomputable def covarianceFun (x : {e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) : Matrix α α ℝ :=
  fun i j =>
    if h : i = j then x (edgeNone i)
    else (x (edgeNone i) + x (edgeNone j) - x (edgeSome h)) / 2

theorem covarianceFun_diag (x : {e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) (i : α) :
    covarianceFun x i i = x (edgeNone i) := by
  simp only [covarianceFun, ↓reduceDIte]

theorem covarianceFun_of_ne (x : {e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) {i j : α}
    (h : i ≠ j) :
    covarianceFun x i j = (x (edgeNone i) + x (edgeNone j) - x (edgeSome h)) / 2 := by
  simp only [covarianceFun, h, ↓reduceDIte]

/-- **The covariance map**, from the space of the cut polytope on `Option α` to the space of the
correlation polytope on `α`. -/
noncomputable def covariance (α : Type*) [DecidableEq α] :
    ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) →ₗ[ℝ] Matrix α α ℝ where
  toFun := covarianceFun
  map_add' x y := by
    ext i j
    by_cases h : i = j
    · subst h
      rw [Matrix.add_apply, covarianceFun_diag, covarianceFun_diag, covarianceFun_diag,
        Pi.add_apply]
    · rw [Matrix.add_apply, covarianceFun_of_ne _ h, covarianceFun_of_ne _ h,
        covarianceFun_of_ne _ h]
      simp only [Pi.add_apply]
      ring
  map_smul' c x := by
    ext i j
    by_cases h : i = j
    · subst h
      rw [Matrix.smul_apply, covarianceFun_diag, covarianceFun_diag, Pi.smul_apply,
        RingHom.id_apply]
    · rw [Matrix.smul_apply, covarianceFun_of_ne _ h, covarianceFun_of_ne _ h]
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

theorem covariance_apply (x : {e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) :
    covariance α x = covarianceFun x := rfl

/-- The inverse of the covariance map, as a function of two vertices. -/
def covarianceInvFun (y : Matrix α α ℝ) : Option α → Option α → ℝ
  | none, none => 0
  | none, some i => y i i
  | some i, none => y i i
  | some i, some j => y i i + y j j - y i j - y j i

omit [DecidableEq α] in
theorem covarianceInvFun_comm (y : Matrix α α ℝ) (u v : Option α) :
    covarianceInvFun y u v = covarianceInvFun y v u := by
  cases u <;> cases v <;> simp [covarianceInvFun]
  ring

/-- **The inverse of the covariance map**: `x {*, i} = y i i` and
`x {i, j} = y i i + y j j - y i j - y j i`. -/
def covarianceInv (α : Type*) [DecidableEq α] :
    Matrix α α ℝ →ₗ[ℝ] ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) where
  toFun y := fun e => Sym2.lift ⟨covarianceInvFun y, covarianceInvFun_comm y⟩ e.1
  map_add' y z := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u <;> cases v <;> simp [covarianceInvFun]
      ring
  map_smul' c y := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u <;> cases v <;> simp [covarianceInvFun]
      ring

variable [Fintype α]

/-- The side of a cut of the complete graph on `Option α` that does not contain the
distinguished vertex, as a subset of `α`. -/
def cutSide (X : Finset (Option α)) : Finset α :=
  Finset.univ.filter fun i => ¬(some i ∈ X ↔ none ∈ X)

omit [Fintype α] in
theorem mem_image_some {b : Finset α} {u : Option α} :
    u ∈ b.image some ↔ ∃ i ∈ b, some i = u := Finset.mem_image

/-- The covariance map sends the cut vector of `X` to the vertex of the correlation polytope of
the side of the cut that does not contain the distinguished vertex. -/
theorem covariance_cutVector (X : Finset (Option α)) :
    covariance α (cutVector X) = corPoint (cutSide X) := by
  rw [covariance_apply]
  ext i j
  by_cases h : i = j
  · subst h
    rw [covarianceFun_diag]
    simp only [edgeNone, cutVector_mk, corPoint, cutSide, Finset.mem_filter, Finset.mem_univ,
      true_and, and_self]
    by_cases h1 : none ∈ X <;> by_cases h2 : some i ∈ X <;> simp [h1, h2]
  · rw [covarianceFun_of_ne _ h]
    simp only [edgeNone, edgeSome, cutVector_mk, corPoint, cutSide, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h1 : none ∈ X <;> by_cases h2 : some i ∈ X <;> by_cases h3 : some j ∈ X <;>
      simp [h1, h2, h3]

omit [Fintype α] in
/-- The inverse of the covariance map sends the vertex `b bᵀ` to the cut vector of `b`. -/
theorem covarianceInv_corPoint (b : Finset α) :
    covarianceInv α (corPoint b) = cutVector (b.image some) := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hmem : ∀ i : α, some i ∈ b.image some ↔ i ∈ b := fun i => by simp
    have hnone : (none : Option α) ∉ b.image some := by simp
    rw [cutVector_mk]
    cases u with
    | none =>
      cases v with
      | none => simp at he
      | some j =>
        by_cases hj : j ∈ b <;>
          simp [covarianceInv, covarianceInvFun, corPoint, hj]
    | some i =>
      cases v with
      | none =>
        by_cases hi : i ∈ b <;>
          simp [covarianceInv, covarianceInvFun, corPoint, hi]
      | some j =>
        by_cases hi : i ∈ b <;> by_cases hj : j ∈ b <;>
          simp [covarianceInv, covarianceInvFun, corPoint, hi, hj]

/-- A cut is determined by the side that does not contain the distinguished vertex. -/
theorem cutVector_image_cutSide (X : Finset (Option α)) :
    cutVector ((cutSide X).image some) = cutVector X := by
  have hmem : ∀ u : Option α, u ∈ (cutSide X).image some ↔ ¬(u ∈ X ↔ none ∈ X) := by
    intro u
    cases u with
    | none => simp
    | some i => simp [cutSide]
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [cutVector_mk, cutVector_mk]
    simp only [hmem u, hmem v]
    by_cases h1 : none ∈ X <;> by_cases h2 : u ∈ X <;> by_cases h3 : v ∈ X <;> simp [h1, h2, h3]

omit [Fintype α] in
theorem cutSide_image_some [Fintype α] (b : Finset α) : cutSide (b.image some) = b := by
  ext i
  simp [cutSide]

/-- The correlation polytope is the image of the cut polytope under the covariance map. -/
theorem covariance_image_cutPolytope :
    (covariance α) '' cutPolytope (Option α) = corPolytope α := by
  rw [cutPolytope, corPolytope, LinearMap.image_convexHull]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    exact ⟨cutSide X, (covariance_cutVector X).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨b.image some, rfl⟩, by rw [covariance_cutVector, cutSide_image_some]⟩

/-- The cut polytope is the image of the correlation polytope under the inverse of the
covariance map. -/
theorem covarianceInv_image_corPolytope :
    (covarianceInv α) '' corPolytope α = cutPolytope (Option α) := by
  rw [cutPolytope, corPolytope, LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b.image some, (covarianceInv_corPoint b).symm⟩
  · rintro ⟨X, rfl⟩
    exact ⟨_, ⟨cutSide X, rfl⟩, by rw [covarianceInv_corPoint, cutVector_image_cutSide]⟩

omit [Fintype α] in
/-- The inverse of the covariance map is a left inverse. -/
theorem covarianceInv_covariance (x : {e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) :
    covarianceInv α (covariance α x) = x := by
  rw [covariance_apply]
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    cases u with
    | none =>
      cases v with
      | none => simp at he
      | some j =>
        change covarianceFun x j j = _
        rw [covarianceFun_diag]
        rfl
    | some i =>
      cases v with
      | none =>
        change covarianceFun x i i = _
        rw [covarianceFun_diag]
        exact congrArg x (Subtype.ext Sym2.eq_swap)
      | some j =>
        have hij : i ≠ j := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        change covarianceFun x i i + covarianceFun x j j - covarianceFun x i j -
          covarianceFun x j i = _
        rw [covarianceFun_diag, covarianceFun_diag, covarianceFun_of_ne x hij,
          covarianceFun_of_ne x hij.symm]
        have e1 : x (edgeSome hij.symm) = x (edgeSome hij) :=
          congrArg x (Subtype.ext Sym2.eq_swap)
        rw [e1]
        change _ = x (edgeSome hij)
        ring

/-- Relabelling the vertices along an embedding: the edge `{u, v}` goes to `{f u, f v}`. -/
def edgeMap {V W : Type*} (f : V ↪ W) (e : {e : Sym2 V // ¬e.IsDiag}) :
    {e : Sym2 W // ¬e.IsDiag} :=
  ⟨e.1.map f, by rw [Sym2.isDiag_map f.injective]; exact e.2⟩

/-- The cut vector of `Y` at a relabelled edge is the cut vector of the preimage of `Y`. -/
theorem cutVector_edgeMap {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (Y : Finset W) (e : {e : Sym2 V // ¬e.IsDiag}) :
    cutVector Y (edgeMap f e) = cutVector (Y.preimage f f.injective.injOn) e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    change (if (f u ∈ Y ↔ f v ∈ Y) then (0 : ℝ) else 1) = _
    rw [cutVector_mk]
    simp only [Finset.mem_preimage]

/-- The cut polytope on `V` is the image of the cut polytope on `W` under the restriction to the
edges between the vertices of `V`, for an embedding of `V` into `W`. -/
theorem funLeft_image_cutPolytope {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W) :
    (LinearMap.funLeft ℝ ℝ (edgeMap f)) '' cutPolytope W = cutPolytope V := by
  rw [cutPolytope, cutPolytope, LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨Y, rfl⟩, rfl⟩
    exact ⟨Y.preimage f f.injective.injOn, funext fun e => (cutVector_edgeMap f Y e).symm⟩
  · rintro ⟨X, rfl⟩
    refine ⟨_, ⟨X.map f, rfl⟩, funext fun e => ?_⟩
    change cutVector (X.map f) (edgeMap f e) = _
    rw [cutVector_edgeMap]
    congr 1
    ext u
    simp

namespace Proof

/-- **Cut and correlation polytopes are linearly isomorphic.** -/
theorem cut_correlation :
    ∃ (f : ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) →ₗ[ℝ] Matrix α α ℝ)
      (g : Matrix α α ℝ →ₗ[ℝ] ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ)),
      (∀ x, g (f x) = x) ∧ f '' cutPolytope (Option α) = corPolytope α ∧
        g '' corPolytope α = cutPolytope (Option α) :=
  ⟨covariance α, covarianceInv α, covarianceInv_covariance, covariance_image_cutPolytope,
    covarianceInv_image_corPolytope⟩

/-- **Cut and correlation polytopes.** The cut polytope of the complete graph on `n + 1`
vertices and the correlation polytope of an `n`-element set have the same extension
complexity. -/
theorem xc_cutPolytope_option : xc (cutPolytope (Option α)) = xc (corPolytope α) := by
  refine le_antisymm ?_ ?_
  · rw [← covarianceInv_image_corPolytope]
    exact xc_image (covarianceInv α).toAffineMap _
  · rw [← covariance_image_cutPolytope]
    exact xc_image (covariance α).toAffineMap _

omit [Fintype α] [DecidableEq α] in
/-- **Cut polytopes of smaller graphs.** -/
theorem xc_cut_mono {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W) :
    xc (cutPolytope V) ≤ xc (cutPolytope W) := by
  rw [← funLeft_image_cutPolytope f]
  exact xc_image (LinearMap.funLeft ℝ ℝ (edgeMap f)).toAffineMap _

omit [Fintype α] [DecidableEq α] in
/-- **The cut polytope.** For `n ≥ 2` vertices the extension complexity of the cut polytope is
at least `(3/2) ^ (n - 1)`. -/
theorem xc_cutPolytope {V : Type*} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (r : ℕ) (h : xc (cutPolytope V) ≤ r) : (3 / 2 : ℝ) ^ (Fintype.card V - 1) ≤ r := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
  have e : Option (Fin n) ≃ V :=
    (finSuccEquiv n).symm.trans ((Fintype.equivFinOfCardEq hn).symm)
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 : xc (corPolytope (Fin n)) ≤ r := by
    rw [← xc_cutPolytope_option]
    exact (xc_cut_mono e.toEmbedding).trans h
  have h2 := xc_corPolytope r h1
  rw [Fintype.card_fin] at h2
  rw [hn, Nat.add_sub_cancel]
  exact h2

end Proof

end Lemmata.XCLowerBounds

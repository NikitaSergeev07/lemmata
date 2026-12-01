module

public import Lemmata.XCLowerBounds.Proof.GadgetTour
public import Lemmata.XCLowerBounds.Proof.Formula
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# A face of the traveling salesman polytope

The directed graph of the formula for the correlation polytope is turned into an undirected
graph on three times as many vertices. The tours of the complete graph that avoid all other
edges form a face of the traveling salesman polytope, and they are the lifts of the directed
tours, which correspond to the satisfying assignments. Reading off, for every variable, the edge
that tells its value projects this face onto the correlation polytope.
-/

namespace Lemmata.XCLowerBounds

open Equiv Lemmata.ExtendedFormulations

/-- The traveling salesman polytope as the convex hull of a family of points. -/
theorem tspPolytope_eq (V : Type*) :
    tspPolytope V = convexHull ℝ (Set.range
      fun σ : {σ : Perm V // σ.IsCycleOn Set.univ} => tourVector σ.1) := by
  unfold tspPolytope
  congr 1
  ext x
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    exact ⟨σ, hσ, rfl⟩

theorem tourVector_nonneg {V : Type*} (σ : Perm V) (e : {e : Sym2 V // ¬e.IsDiag}) :
    0 ≤ tourVector σ e :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) e

theorem tourVector_le_one {V : Type*} (σ : Perm V) (e : {e : Sym2 V // ¬e.IsDiag}) :
    tourVector σ e ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) e

/-- A cyclic permutation of a finite type. -/
noncomputable def cyclicPerm (X : Type*) [Fintype X] : Perm X :=
  (Fintype.equivFin X).symm.permCongr (finRotate (Fintype.card X))

theorem finRotate_isCycleOn (K : ℕ) : (finRotate K).IsCycleOn Set.univ := by
  by_cases hK : 2 ≤ K
  · have h := (isCycle_finRotate_of_le hK).isCycleOn
    have e : {x | finRotate K x ≠ x} = Set.univ := by
      ext x
      have hx : x ∈ (finRotate K).support := by
        rw [support_finRotate_of_le hK]
        exact Finset.mem_univ x
      simpa using Perm.mem_support.mp hx
    rwa [e] at h
  · have : Subsingleton (Fin K) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact Perm.isCycleOn_of_subsingleton _ _

theorem cyclicPerm_isCycleOn (X : Type*) [Fintype X] : (cyclicPerm X).IsCycleOn Set.univ := by
  have hpow : ∀ (i : ℕ) (x : X), (cyclicPerm X ^ i) x =
      (Fintype.equivFin X).symm ((finRotate (Fintype.card X) ^ i) (Fintype.equivFin X x)) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      simp [cyclicPerm]
  refine ⟨Set.bijOn_univ.mpr (cyclicPerm X).bijective, fun x _ y _ => ?_⟩
  obtain ⟨i, hi⟩ := ((finRotate_isCycleOn (Fintype.card X)).2
    (Set.mem_univ (Fintype.equivFin X x)) (Set.mem_univ (Fintype.equivFin X y))).exists_nat_pow_eq
  exact ⟨(i : ℕ), by rw [zpow_natCast, hpow, hi, Equiv.symm_apply_apply]⟩

/-! ### The face of the tours of a lifted graph -/

section LiftFace

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- An edge of the complete graph on `N × Fin 3` is an edge of the lifted graph. -/
def IsLiftEdge (Arc : N → N → Prop) (e : Sym2 (N × Fin 3)) : Prop :=
  ∃ x y, e = s(x, y) ∧ liftAdj Arc x y

omit [Fintype N] [DecidableEq N] in
theorem isLiftEdge_mk {Arc : N → N → Prop} {x y : N × Fin 3} :
    IsLiftEdge Arc s(x, y) ↔ liftAdj Arc x y := by
  constructor
  · rintro ⟨x', y', h, hadj⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact liftAdj_symm hadj
  · exact fun h => ⟨x, y, rfl, h⟩

open Classical in
/-- The sum of the coordinates of the edges that are not in the lifted graph. It is nonnegative
on the traveling salesman polytope and vanishes on the tours of the lifted graph. -/
noncomputable def liftFace (Arc : N → N → Prop) :
    ({e : Sym2 (N × Fin 3) // ¬e.IsDiag} → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ Finset.univ.filter fun e : {e : Sym2 (N × Fin 3) // ¬e.IsDiag} => ¬IsLiftEdge Arc e.1,
    LinearMap.proj e

open Classical in
theorem liftFace_apply (Arc : N → N → Prop) (x : {e : Sym2 (N × Fin 3) // ¬e.IsDiag} → ℝ) :
    liftFace Arc x = ∑ e ∈ Finset.univ.filter
      fun e : {e : Sym2 (N × Fin 3) // ¬e.IsDiag} => ¬IsLiftEdge Arc e.1, x e := by
  simp [liftFace, LinearMap.sum_apply]

theorem liftFace_tourVector_nonneg (Arc : N → N → Prop) (τ : Perm (N × Fin 3)) :
    0 ≤ liftFace Arc (tourVector τ) := by
  rw [liftFace_apply]
  exact Finset.sum_nonneg fun e _ => tourVector_nonneg τ e

/-- The function `liftFace` vanishes at a tour exactly when the tour uses only edges of the
lifted graph. -/
theorem liftFace_tourVector_eq_zero_iff (Arc : N → N → Prop) (τ : Perm (N × Fin 3))
    (hfix : ∀ x, τ x ≠ x) :
    liftFace Arc (tourVector τ) = 0 ↔ ∀ x, liftAdj Arc x (τ x) := by
  classical
  rw [liftFace_apply]
  constructor
  · intro h x
    by_contra hna
    have hd : ¬(s(x, τ x)).IsDiag := by
      rw [Sym2.mk_isDiag_iff]
      exact (hfix x).symm
    have hmem : (⟨s(x, τ x), hd⟩ : {e : Sym2 (N × Fin 3) // ¬e.IsDiag}) ∈ Finset.univ.filter
        fun e : {e : Sym2 (N × Fin 3) // ¬e.IsDiag} => ¬IsLiftEdge Arc e.1 := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun h' => hna (isLiftEdge_mk.mp h')⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => tourVector_nonneg τ e).mp h _ hmem
    rw [tourVector_mk] at h0
    simp at h0
  · intro hadj
    refine Finset.sum_eq_zero fun e he => ?_
    rw [Finset.mem_filter] at he
    unfold tourVector
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨v, hv⟩
    exact he.2 (by rw [hv]; exact isLiftEdge_mk.mpr (hadj v))

end LiftFace

/-! ### The graph of the formula and the projection -/

section Instance

variable (n : ℕ)

/-- The nodes of the directed graph of the formula for the correlation polytope. -/
abbrev TNode (n : ℕ) := GNode (Fin n ⊕ OrdPair n) (OrdPair n × Fin 3) (fPos n)

/-- The arcs of the directed graph of the formula. -/
noncomputable abbrev TArc (n : ℕ) : TNode n → TNode n → Prop :=
  GArc (cyclicPerm (Fin n ⊕ OrdPair n)) (fPos n) (fOcc n)

variable {n}

/-- The variable whose value is the entry `(i, j)` of a vertex of the correlation polytope. -/
def entryVar (i j : Fin n) : Fin n ⊕ OrdPair n :=
  if h : i < j then Sum.inr ⟨(i, j), h⟩
  else if h' : j < i then Sum.inr ⟨(j, i), h'⟩
  else Sum.inl i

/-- The edge of the lifted graph that a tour uses exactly when the variable `k` is true: the
edge of the arc from node `1` to node `0` of its chain. -/
def varEdge (hn : 1 ≤ n) (k : Fin n ⊕ OrdPair n) : {e : Sym2 (TNode n × Fin 3) // ¬e.IsDiag} :=
  ⟨s(((chn k 1 (by have := fPos_pos hn k; omega) : TNode n), (2 : Fin 3)),
    ((chn k 0 (Nat.zero_le _) : TNode n), (0 : Fin 3))), by
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact absurd (show (2 : Fin 3) = 0 from (Prod.ext_iff.mp h).2) (by decide)⟩

/-- **The projection** from the space of the traveling salesman polytope to the space of the
correlation polytope. -/
def tspProj (hn : 1 ≤ n) :
    ({e : Sym2 (TNode n × Fin 3) // ¬e.IsDiag} → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun x := fun i j => x (varEdge hn (entryVar i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tspProj_liftPerm (hn : 1 ≤ n) (σ : Perm (TNode n)) (i j : Fin n) :
    tspProj hn (tourVector (liftPerm σ)) i j =
      if σ (chn (entryVar i j) 1 (by have := fPos_pos hn (entryVar i j); omega)) =
        chn (entryVar i j) 0 (Nat.zero_le _) then 1 else 0 :=
  tourVector_liftPerm σ _ _ _

/-- The value of the variable of an entry under an assignment that is a product. -/
theorem entryVar_and {β : Fin n ⊕ OrdPair n → Bool}
    (h : ∀ p : OrdPair n, β (Sum.inr p) = (β (Sum.inl p.1.1) && β (Sum.inl p.1.2)))
    (i j : Fin n) : β (entryVar i j) = (β (Sum.inl i) && β (Sum.inl j)) := by
  unfold entryVar
  by_cases hij : i < j
  · simp only [hij, ↓reduceDIte]
    exact h ⟨(i, j), hij⟩
  · by_cases hji : j < i
    · simp only [hij, hji, ↓reduceDIte]
      rw [h ⟨(j, i), hji⟩, Bool.and_comm]
    · have e : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
      subst e
      simp only [hij, ↓reduceDIte, Bool.and_self]

theorem card_tNode (n : ℕ) : Fintype.card (TNode n) + 5 * n = 13 * n ^ 2 := by
  have h := card_ordPair n
  have h1 : ∑ k : Fin n ⊕ OrdPair n, (3 * fPos n k + 1) =
      n * (3 * (n * 2) + 1) + Fintype.card (OrdPair n) * 10 := by
    rw [Fintype.sum_sum_type]
    simp only [fPos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, h1]
  have h2 : n * (3 * (n * 2) + 1) = 6 * (n * n) + n := by ring
  rw [h2, sq]
  omega

theorem card_tNode_ge (hn : 1 ≤ n) : 8 ≤ Fintype.card (TNode n) := by
  have h := card_tNode n
  have h1 : n ≤ n ^ 2 := by nlinarith
  omega

/-- **From a tour of the face to a vertex.** A tour of the lifted graph is projected to a vertex
of the correlation polytope. -/
theorem tsp_face_to_cor (hn : 1 ≤ n) (τ : Perm (TNode n × Fin 3)) (hτ : τ.IsCycleOn Set.univ)
    (h0 : liftFace (TArc n) (tourVector τ) = 0) :
    ∃ b : Finset (Fin n), tspProj hn (tourVector τ) = corPoint b := by
  classical
  have hne : Nonempty (TNode n) := ⟨jn (Sum.inl ⟨0, hn⟩)⟩
  have hcardN := card_tNode_ge hn
  have hcardV : 2 ≤ Fintype.card (TNode n × Fin 3) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  have hadj := (liftFace_tourVector_eq_zero_iff (TArc n) τ (no_fixed_point hτ hcardV)).mp h0
  obtain ⟨σ, hσc, hσarc, hvec⟩ := exists_perm_of_lift_tour (TArc n) τ hτ hadj
  have h2 := no_two_cycle hσc (by omega)
  let β : Fin n ⊕ OrdPair n → Bool := fun k =>
    decide (σ (jn k) = chn k (3 * fPos n k) le_rfl)
  obtain ⟨hsat, hone⟩ := gadget_assignment hσarc h2 (fPos_pos hn) β (fun k => by simp [β])
  have hand := and_of_fSat hsat
  refine ⟨Finset.univ.filter fun i => β (Sum.inl i) = true, ?_⟩
  rw [hvec]
  ext i j
  rw [tspProj_liftPerm, corPoint]
  have hPQ : σ (chn (entryVar i j) 1 (by have := fPos_pos hn (entryVar i j); omega)) =
      chn (entryVar i j) 0 (Nat.zero_le _) ↔
      (i ∈ Finset.univ.filter fun i => β (Sum.inl i) = true) ∧
        j ∈ Finset.univ.filter fun i => β (Sum.inl i) = true := by
    rw [hone (entryVar i j), entryVar_and hand i j, Bool.and_eq_true]
    simp
  simp only [hPQ]

/-- **From a vertex to a tour of the face.** Every vertex of the correlation polytope is the
projection of a tour of the lifted graph. -/
theorem cor_to_tsp_face (hn : 1 ≤ n) (b : Finset (Fin n)) :
    ∃ τ : Perm (TNode n × Fin 3), τ.IsCycleOn Set.univ ∧
      liftFace (TArc n) (tourVector τ) = 0 ∧ tspProj hn (tourVector τ) = corPoint b := by
  classical
  have hneX : Nonempty (Fin n ⊕ OrdPair n) := ⟨Sum.inl ⟨0, hn⟩⟩
  let β : Fin n ⊕ OrdPair n → Bool := fun k =>
    match k with
    | Sum.inl i => decide (i ∈ b)
    | Sum.inr p => decide (p.1.1 ∈ b) && decide (p.1.2 ∈ b)
  have hβ : ∀ p : OrdPair n, β (Sum.inr p) = (β (Sum.inl p.1.1) && β (Sum.inl p.1.2)) :=
    fun p => rfl
  obtain ⟨σ, hσc, hσarc, hone⟩ :=
    gadget_tour (cyclicPerm_isCycleOn _) (fPos_pos hn) β (fSat_of_and hβ)
  have hcardN := card_tNode_ge hn
  have hcardV : 2 ≤ Fintype.card (TNode n × Fin 3) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  have hτ := liftPerm_isCycleOn hσc
  refine ⟨liftPerm σ, hτ, ?_, ?_⟩
  · exact (liftFace_tourVector_eq_zero_iff (TArc n) _ (no_fixed_point hτ hcardV)).mpr
      (liftAdj_liftPerm hσarc)
  · ext i j
    rw [tspProj_liftPerm, corPoint]
    have hPQ : σ (chn (entryVar i j) 1 (by have := fPos_pos hn (entryVar i j); omega)) =
        chn (entryVar i j) 0 (Nat.zero_le _) ↔ (i ∈ b ∧ j ∈ b) := by
      rw [hone (entryVar i j), entryVar_and hβ i j, Bool.and_eq_true]
      simp [β]
    simp only [hPQ]

/-- The function `liftFace` is nonnegative on the traveling salesman polytope. -/
theorem liftFace_nonneg (n : ℕ) :
    ∀ x ∈ tspPolytope (TNode n × Fin 3), 0 ≤ (liftFace (TArc n)).toAffineMap x := by
  have hconv : Convex ℝ ((liftFace (TArc n)).toAffineMap ⁻¹' Set.Ici 0) :=
    (convex_Ici 0).affine_preimage _
  intro x hx
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨τ, _, rfl⟩
  exact liftFace_tourVector_nonneg _ τ

namespace Proof

/-- **The face of the traveling salesman polytope.** The projection maps the face of the tours
of the lifted graph onto the correlation polytope. -/
theorem tsp_face_cor (hn : 1 ≤ n) :
    (tspProj hn) '' (tspPolytope (TNode n × Fin 3) ∩
      {x | (liftFace (TArc n)).toAffineMap x = 0}) = corPolytope (Fin n) := by
  have hnonneg : ∀ τ : {τ : Perm (TNode n × Fin 3) // τ.IsCycleOn Set.univ},
      0 ≤ (liftFace (TArc n)).toAffineMap (tourVector τ.1) :=
    fun τ => liftFace_tourVector_nonneg _ _
  rw [tspPolytope_eq, convexHull_face _ _ hnonneg, LinearMap.image_convexHull, corPolytope]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨⟨τ, hτ⟩, hg, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := tsp_face_to_cor hn τ hτ hg
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨τ, hτ, hg, hb⟩ := cor_to_tsp_face hn b
    exact ⟨_, ⟨⟨τ, hτ⟩, hg, rfl⟩, hb⟩

end Proof

end Instance

end Lemmata.XCLowerBounds

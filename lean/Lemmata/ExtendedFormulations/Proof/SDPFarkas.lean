module

public import Lemmata.ExtendedFormulations.Defs.PSD
public import Lemmata.ExtendedFormulations.Proof.Farkas
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.WellFounded
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Farkas' lemma for the cone of positive semidefinite matrices

An affine function that is nonnegative on a nonempty spectrahedron is, on the spectrahedron, the
trace against a positive semidefinite matrix plus a nonnegative constant. Without a strictly
feasible point such a certificate need not exist on the whole affine subspace, but it exists on
the spectrahedron itself: a feasible point of maximal rank spans the smallest face of the cone
that contains the spectrahedron, and inside that face the point is strictly feasible. There the
certificate comes from the extension theorem of M. Riesz.
-/

namespace Lemmata.ExtendedFormulations.Proof

open Matrix

variable {P κ F : Type*} [Fintype P] [Fintype κ] [AddCommGroup F] [Module ℝ F]

/-- A real matrix is positive semidefinite if it is symmetric and its quadratic form is
nonnegative. -/
theorem posSemidef_of_quadratic {A : Matrix P P ℝ} (hsym : Aᵀ = A)
    (hq : ∀ z : P → ℝ, 0 ≤ z ⬝ᵥ (A *ᵥ z)) : A.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym], fun z => by
      simpa using hq z⟩

/-- The quadratic form of a positive semidefinite real matrix is nonnegative. -/
theorem quadratic_nonneg {A : Matrix P P ℝ} (hA : A.PosSemidef) (z : P → ℝ) :
    0 ≤ z ⬝ᵥ (A *ᵥ z) := by
  simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 z

omit [Fintype P] in
/-- A positive semidefinite real matrix is symmetric. -/
theorem transpose_eq_of_posSemidef {A : Matrix P P ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  have h := hA.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- **Diagonal dominance.** A positive diagonal matrix is an order unit for quadratic forms: every
real matrix `V` has a multiple `c` such that `c • diagonal d + V` has a nonnegative quadratic
form. -/
theorem exists_diagonal_dominates [DecidableEq P] {d : P → ℝ} (hd : ∀ p, 0 < d p)
    (V : Matrix P P ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : P → ℝ, 0 ≤ z ⬝ᵥ ((c • Matrix.diagonal d + V) *ᵥ z) := by
  set ρ : ℝ := ∑ i, ∑ j, |V i j| with hρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set σ : ℝ := ∑ p, (d p)⁻¹ with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun p _ => (inv_pos.mpr (hd p)).le
  refine ⟨ρ * σ, mul_nonneg hρ0 hσ0, fun z => ?_⟩
  set S : ℝ := ∑ k, z k ^ 2 with hS
  have hSk : ∀ k, z k ^ 2 ≤ S := fun k =>
    Finset.single_le_sum (f := fun k => z k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  -- the diagonal part dominates `ρ * S`
  have hdiag : ρ * S ≤ ∑ i, z i * (ρ * σ * (d i * z i)) := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (d i)⁻¹ ≤ σ :=
      Finset.single_le_sum (f := fun p => (d p)⁻¹) (fun p _ => (inv_pos.mpr (hd p)).le)
        (Finset.mem_univ i)
    have h2 : 1 ≤ σ * d i := by
      have := mul_le_mul_of_nonneg_right h1 (hd i).le
      rwa [inv_mul_cancel₀ (hd i).ne'] at this
    have h3 : ρ * z i ^ 2 ≤ ρ * z i ^ 2 * (σ * d i) :=
      le_mul_of_one_le_right (mul_nonneg hρ0 (sq_nonneg _)) h2
    calc ρ * z i ^ 2 ≤ ρ * z i ^ 2 * (σ * d i) := h3
      _ = z i * (ρ * σ * (d i * z i)) := by ring
  -- the other part is at least `-ρ * S`
  have hoff : -(ρ * S) ≤ ∑ i, z i * ∑ j, V i j * z j := by
    have hterm : ∀ i j, -(|V i j| * S) ≤ z i * (V i j * z j) := by
      intro i j
      have h1 : |z i * (V i j * z j)| ≤ |V i j| * S := by
        have e : |z i * (V i j * z j)| = |V i j| * (|z i| * |z j|) := by
          rw [abs_mul, abs_mul]
          ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h2 : |z i| * |z j| ≤ (z i ^ 2 + z j ^ 2) / 2 := by
          nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
        linarith [hSk i, hSk j]
      linarith [neg_abs_le (z i * (V i j * z j))]
    calc -(ρ * S) = ∑ i, ∑ j, -(|V i j| * S) := by
          rw [hρ, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      _ ≤ ∑ i, ∑ j, z i * (V i j * z j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = ∑ i, z i * ∑ j, V i j * z j :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hexp : z ⬝ᵥ (((ρ * σ) • Matrix.diagonal d + V) *ᵥ z) =
      ∑ i, z i * (ρ * σ * (d i * z i)) + ∑ i, z i * ∑ j, V i j * z j := by
    have hdm : Matrix.diagonal d *ᵥ z = fun i => d i * z i :=
      funext fun i => Matrix.mulVec_diagonal d z i
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, hdm]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec]
  rw [hexp]
  linarith

omit [Fintype P] in
/-- An affine map into a module at `c • y +ᵥ x₀`. -/
theorem affineMat_apply_smul_vadd (G : F →ᵃ[ℝ] Matrix P P ℝ) (c : ℝ) (y x₀ : F) :
    G (c • y +ᵥ x₀) = c • G.linear y + G x₀ := by
  rw [AffineMap.map_vadd, map_smul, vadd_eq_add]

omit [Fintype P] in
/-- An affine map into a module through its linear part and a base point. -/
theorem affineMat_linear_vsub (G : F →ᵃ[ℝ] Matrix P P ℝ) (x x₀ : F) :
    G.linear (x -ᵥ x₀) + G x₀ = G x := by
  have h := G.map_vadd x₀ (x -ᵥ x₀)
  rw [vsub_vadd, vadd_eq_add] at h
  exact h.symm

/-- The quadratic form of the matrix unit `single i j 1`. -/
theorem quadratic_single [DecidableEq P] (i j : P) (z : P → ℝ) :
    z ⬝ᵥ (Matrix.single i j (1 : ℝ) *ᵥ z) = z i * z j := by
  simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    have : ∀ b, (if i = a ∧ j = b then (1 : ℝ) else 0) * z b = 0 := fun b => by
      simp [Ne.symm ha]
    simp [this]
  · simp

/-- The quadratic form of the rank-one matrix `z zᵀ` is a square. -/
theorem quadratic_vecMulVec (z y : P → ℝ) :
    y ⬝ᵥ (Matrix.vecMulVec z z *ᵥ y) = (∑ a, y a * z a) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **Farkas' lemma for a spectrahedron with a strictly feasible point.** Let `G` be an affine map
into the symmetric matrices on the affine subspace `L`, with a point `x₀` of `L` where `G x₀` is a
positive diagonal matrix. If the affine function `w` is nonnegative wherever `G` is positive
semidefinite on `L`, then on `L` it is the trace against a positive semidefinite matrix plus a
nonnegative constant. -/
theorem sdp_farkas_slater [DecidableEq P] (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix P P ℝ)
    (w : F →ᵃ[ℝ] ℝ) (hsym : ∀ x ∈ L, (G x)ᵀ = G x) {x₀ : F} (hx₀ : x₀ ∈ L) {d : P → ℝ}
    (hd : ∀ p, 0 < d p) (h₀ : G x₀ = Matrix.diagonal d)
    (hw : ∀ x ∈ L, (G x).PosSemidef → 0 ≤ w x) :
    ∃ (T : Matrix P P ℝ) (t₀ : ℝ), T.PosSemidef ∧ 0 ≤ t₀ ∧
      ∀ x ∈ L, w x = (T * G x).trace + t₀ := by
  have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal fun p => (hd p).le
  -- the homogenized map `(y, r) ↦ G.linear y + r • diagonal d`
  let lin : (L.direction × ℝ) →ₗ[ℝ] Matrix P P ℝ :=
    (G.linear.comp L.direction.subtype).coprod
      (LinearMap.toSpanSingleton ℝ (Matrix P P ℝ) (Matrix.diagonal d))
  have hlin : ∀ (y : L.direction) (r : ℝ),
      lin (y, r) = G.linear (y : F) + r • Matrix.diagonal d := fun y r => by
    simp [lin, LinearMap.toSpanSingleton_apply]
  -- the cone: a nonnegative scalar and a matrix with nonnegative quadratic form
  let C : ConvexCone ℝ ((L.direction × ℝ) × Matrix P P ℝ) :=
    { carrier := {e | 0 ≤ e.1.2 ∧ ∀ z : P → ℝ, 0 ≤ z ⬝ᵥ (e.2 *ᵥ z)}
      smul_mem' := fun c hc e he => ⟨mul_nonneg hc.le he.1, fun z => by
        have h := mul_nonneg hc.le (he.2 z)
        simpa [Matrix.smul_mulVec, dotProduct_smul] using h⟩
      add_mem' := fun e he e' he' => ⟨add_nonneg he.1 he'.1, fun z => by
        have h := add_nonneg (he.2 z) (he'.2 z)
        simpa [Matrix.add_mulVec, dotProduct_add] using h⟩ }
  have hC0 : C.Pointed := ⟨le_rfl, fun z => by simp⟩
  have hmemC : ∀ e : (L.direction × ℝ) × Matrix P P ℝ, e ∈ C.toPointedCone hC0 ↔
      0 ≤ e.1.2 ∧ ∀ z : P → ℝ, 0 ≤ z ⬝ᵥ (e.2 *ᵥ z) := fun e => by
    rw [ConvexCone.mem_toPointedCone]
    rfl
  -- the functional on the graph of `lin`
  let f : ((L.direction × ℝ) × Matrix P P ℝ) →ₗ.[ℝ] ℝ :=
    { domain := lin.graph
      toFun := (homog L.direction x₀ w).comp
        ((LinearMap.fst ℝ (L.direction × ℝ) (Matrix P P ℝ)).comp lin.graph.subtype) }
  have hf : ∀ x : f.domain,
      f x = homog L.direction x₀ w (x : (L.direction × ℝ) × Matrix P P ℝ).1 := fun x => rfl
  have hnonneg : ∀ x : f.domain,
      (x : (L.direction × ℝ) × Matrix P P ℝ) ∈ C.toPointedCone hC0 → 0 ≤ f x := by
    rintro ⟨⟨⟨y, r⟩, V⟩, hV⟩ hmem
    have hV' : V = G.linear (y : F) + r • Matrix.diagonal d := by
      have h := (LinearMap.mem_graph_iff _ _).mp hV
      simpa [hlin] using h
    obtain ⟨hr, hq⟩ := (hmemC _).mp hmem
    simp only at hr hq
    rw [hf, homog_apply]
    rcases hr.eq_or_lt with rfl | hr
    · simp only [zero_smul, add_zero, zero_mul] at hV' ⊢
      subst hV'
      by_contra hneg
      rw [not_le] at hneg
      have hw0 : 0 ≤ w x₀ := hw x₀ hx₀ (h₀ ▸ hdiag)
      set m := (w x₀ + 1) / (-(w.linear (y : F))) with hm
      have hm0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
      have hmem' : m • (y : F) +ᵥ x₀ ∈ L :=
        AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem m y.2) hx₀
      have hpsd : (G (m • (y : F) +ᵥ x₀)).PosSemidef := by
        refine posSemidef_of_quadratic (hsym _ hmem') fun z => ?_
        rw [affineMat_apply_smul_vadd, h₀, Matrix.add_mulVec, dotProduct_add,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact add_nonneg (mul_nonneg hm0 (hq z)) (quadratic_nonneg hdiag z)
      have h1 := hw _ hmem' hpsd
      rw [affine_apply_smul_vadd] at h1
      have h2 : m * w.linear (y : F) = -(w x₀ + 1) := by
        rw [hm, div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hneg.ne)]
        ring
      linarith
    · have hmem' : r⁻¹ • (y : F) +ᵥ x₀ ∈ L :=
        AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem _ y.2) hx₀
      have hG : G (r⁻¹ • (y : F) +ᵥ x₀) = r⁻¹ • V := by
        rw [affineMat_apply_smul_vadd, h₀, hV', smul_add, smul_smul, inv_mul_cancel₀ hr.ne',
          one_smul]
      have hpsd : (G (r⁻¹ • (y : F) +ᵥ x₀)).PosSemidef := by
        refine posSemidef_of_quadratic (hsym _ hmem') fun z => ?_
        rw [hG, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hr.le) (hq z)
      have h1 := hw _ hmem' hpsd
      rw [affine_apply_smul_vadd] at h1
      have he : w.linear (y : F) + r * w x₀ = r * (r⁻¹ * w.linear (y : F) + w x₀) := by
        field_simp
      rw [he]
      exact mul_nonneg hr.le h1
  have hdense : ∀ e : (L.direction × ℝ) × Matrix P P ℝ,
      ∃ x : f.domain, (x : (L.direction × ℝ) × Matrix P P ℝ) + e ∈ C.toPointedCone hC0 := by
    rintro ⟨⟨y, r⟩, V⟩
    obtain ⟨c, hc, hcq⟩ := exists_diagonal_dominates hd V
    refine ⟨⟨((0, c + |r|), lin (0, c + |r|)), (LinearMap.mem_graph_iff _ _).mpr rfl⟩,
      (hmemC _).mpr ⟨?_, fun z => ?_⟩⟩
    · change 0 ≤ c + |r| + r
      linarith [neg_abs_le r]
    · change 0 ≤ z ⬝ᵥ ((lin (0, c + |r|) + V) *ᵥ z)
      have e : lin (0, c + |r|) + V =
          (c • Matrix.diagonal d + V) + |r| • Matrix.diagonal d := by
        rw [hlin]
        simp only [ZeroMemClass.coe_zero, map_zero, zero_add, add_smul]
        abel
      rw [e, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec (b := |r|), dotProduct_smul,
        smul_eq_mul]
      exact add_nonneg (hcq z) (mul_nonneg (abs_nonneg r) (quadratic_nonneg hdiag z))
  obtain ⟨g, hg, hpos⟩ := riesz_extension (C.toPointedCone hC0) f hnonneg hdense
  -- the three parts of the extension
  have ht₀ : 0 ≤ g ((0, 1), 0) := hpos _ ((hmemC _).mpr ⟨zero_le_one, fun z => by simp⟩)
  have hy0 : ∀ y : L.direction, g ((y, 0), 0) = 0 := fun y => by
    have h1 := hpos ((y, 0), 0) ((hmemC _).mpr ⟨le_rfl, fun z => by simp⟩)
    have h2 := hpos ((-y, 0), 0) ((hmemC _).mpr ⟨le_rfl, fun z => by simp⟩)
    have h3 : g ((-y, 0), 0) = -g ((y, 0), 0) := by
      rw [← map_neg]
      simp
    linarith
  have hτnn : ∀ V : Matrix P P ℝ, (∀ z : P → ℝ, 0 ≤ z ⬝ᵥ (V *ᵥ z)) → 0 ≤ g ((0, 0), V) :=
    fun V hV => hpos _ ((hmemC _).mpr ⟨le_rfl, hV⟩)
  have hτadd : ∀ V V' : Matrix P P ℝ, g ((0, 0), V + V') = g ((0, 0), V) + g ((0, 0), V') :=
    fun V V' => by
      rw [← map_add]
      simp
  have hτsmul : ∀ (c : ℝ) (V : Matrix P P ℝ), g ((0, 0), c • V) = c * g ((0, 0), V) :=
    fun c V => by
      rw [← smul_eq_mul, ← map_smul]
      simp
  have hτsum : ∀ (s : Finset P) (h : P → Matrix P P ℝ),
      g ((0, 0), ∑ a ∈ s, h a) = ∑ a ∈ s, g ((0, 0), h a) := by
    intro s h
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact map_zero g
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hτadd, ih]
  let T : Matrix P P ℝ := fun i j => g ((0, 0), Matrix.single j i 1)
  have htrace : ∀ V : Matrix P P ℝ, (T * V).trace = g ((0, 0), V) := by
    intro V
    have hL : (T * V).trace = ∑ i, ∑ j, T i j * V j i := by
      simp [Matrix.trace, Matrix.mul_apply]
    have hR : g ((0, 0), V) = ∑ a, ∑ b, V a b * T b a := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single V]
      rw [hτsum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hτsum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have e : Matrix.single a b (V a b) = V a b • Matrix.single a b (1 : ℝ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [e, hτsmul]
    rw [hL, hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hTsym : Tᵀ = T := by
    ext i j
    change g ((0, 0), Matrix.single i j 1) = g ((0, 0), Matrix.single j i 1)
    have hz : ∀ z : P → ℝ,
        z ⬝ᵥ ((Matrix.single i j (1 : ℝ) + (-1 : ℝ) • Matrix.single j i (1 : ℝ)) *ᵥ z) = 0 := by
      intro z
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        quadratic_single, quadratic_single]
      simp only [smul_eq_mul]
      ring
    have hz' : ∀ z : P → ℝ,
        z ⬝ᵥ ((Matrix.single j i (1 : ℝ) + (-1 : ℝ) • Matrix.single i j (1 : ℝ)) *ᵥ z) = 0 := by
      intro z
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        quadratic_single, quadratic_single]
      simp only [smul_eq_mul]
      ring
    have h1 := hτnn _ fun z => (hz z).ge
    have h2 := hτnn _ fun z => (hz' z).ge
    rw [hτadd, hτsmul] at h1 h2
    linarith
  have hTpsd : T.PosSemidef := by
    refine posSemidef_of_quadratic hTsym fun z => ?_
    have h1 : z ⬝ᵥ (T *ᵥ z) = (T * Matrix.vecMulVec z z).trace := by
      simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, htrace]
    exact hτnn _ fun y => by
      rw [quadratic_vecMulVec]
      exact sq_nonneg _
  refine ⟨T, g ((0, 1), 0), hTpsd, ht₀, fun x hx => ?_⟩
  have hy : x -ᵥ x₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hx hx₀
  have hgraph : (((⟨x -ᵥ x₀, hy⟩ : L.direction), (1 : ℝ)), G x) ∈ lin.graph := by
    rw [LinearMap.mem_graph_iff, hlin, one_smul, ← h₀]
    exact (affineMat_linear_vsub G x x₀).symm
  have h1 : g (((⟨x -ᵥ x₀, hy⟩ : L.direction), (1 : ℝ)), G x) = w x := by
    refine (hg ⟨_, hgraph⟩).trans ?_
    change homog L.direction x₀ w (⟨x -ᵥ x₀, hy⟩, 1) = w x
    rw [homog_apply, one_mul]
    exact affine_linear_vsub w x x₀
  have hdec : (((⟨x -ᵥ x₀, hy⟩ : L.direction), (1 : ℝ)), G x) =
      ((⟨x -ᵥ x₀, hy⟩, 0), 0) + ((0, 1), 0) + ((0, 0), G x) := by
    simp
  rw [hdec, map_add, map_add, hy0, zero_add] at h1
  rw [htrace]
  linarith

/-! ### Facial reduction -/

/-- The kernel of a square matrix, as a subspace. -/
def kerSub (A : Matrix κ κ ℝ) : Submodule ℝ (κ → ℝ) where
  carrier := {n | A *ᵥ n = 0}
  add_mem' := by
    intro a b ha hb
    change A *ᵥ (a + b) = 0
    rw [Matrix.mulVec_add, ha, hb, add_zero]
  zero_mem' := Matrix.mulVec_zero A
  smul_mem' := by
    intro c a ha
    change A *ᵥ (c • a) = 0
    rw [Matrix.mulVec_smul, ha, smul_zero]

theorem mem_kerSub {A : Matrix κ κ ℝ} {n : κ → ℝ} : n ∈ kerSub A ↔ A *ᵥ n = 0 :=
  Iff.rfl

/-- The kernel of a sum of two positive semidefinite matrices lies in both kernels. -/
theorem ker_add_posSemidef {A A' : Matrix κ κ ℝ} (hA : A.PosSemidef) (hA' : A'.PosSemidef)
    {n : κ → ℝ} (h : (A + A') *ᵥ n = 0) : A *ᵥ n = 0 ∧ A' *ᵥ n = 0 := by
  have h1 : n ⬝ᵥ (A *ᵥ n) + n ⬝ᵥ (A' *ᵥ n) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, h, dotProduct_zero]
  have h2 := quadratic_nonneg hA n
  have h3 := quadratic_nonneg hA' n
  have h4 : n ⬝ᵥ (A *ᵥ n) = 0 := by linarith
  have h5 : n ⬝ᵥ (A' *ᵥ n) = 0 := by linarith
  exact ⟨hA.dotProduct_mulVec_zero_iff.mp (by simpa using h4),
    hA'.dotProduct_mulVec_zero_iff.mp (by simpa using h5)⟩

/-- **A feasible point of maximal rank.** A nonempty spectrahedron has a point `x₀` such that the
kernel of `G x₀` is contained in the kernel of `G x` for every point `x` of the spectrahedron. -/
theorem exists_minimal_kernel (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (hne : ∃ x ∈ L, (G x).PosSemidef) :
    ∃ x₀ ∈ L, (G x₀).PosSemidef ∧ ∀ x ∈ L, (G x).PosSemidef →
      ∀ n : κ → ℝ, G x₀ *ᵥ n = 0 → G x *ᵥ n = 0 := by
  classical
  have hQ : {x | x ∈ L ∧ (G x).PosSemidef}.Nonempty := by
    obtain ⟨x, hx, hp⟩ := hne
    exact ⟨x, hx, hp⟩
  set φ : F → ℕ := fun x => Module.finrank ℝ (kerSub (G x)) with hφ
  set x₀ := Function.argminOn φ _ hQ with hx₀def
  have hx₀ : x₀ ∈ L ∧ (G x₀).PosSemidef := Function.argminOn_mem φ _ hQ
  refine ⟨x₀, hx₀.1, hx₀.2, fun x hx hp n hn => ?_⟩
  -- the midpoint of `x₀` and `x`
  set m : F := (1 / 2 : ℝ) • (x -ᵥ x₀) +ᵥ x₀ with hm
  have hmL : m ∈ L := AffineSubspace.vadd_mem_of_mem_direction
    (L.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hx hx₀.1)) hx₀.1
  have hGm : G m = (1 / 2 : ℝ) • (G x₀ + G x) := by
    have h1 : G.linear (x -ᵥ x₀) = G x - G x₀ := eq_sub_of_add_eq (affineMat_linear_vsub G x x₀)
    rw [hm, affineMat_apply_smul_vadd, h1, smul_sub, smul_add]
    have h2 : G x₀ = (1 / 2 : ℝ) • G x₀ + (1 / 2 : ℝ) • G x₀ := by
      rw [← add_smul]
      norm_num
    nth_rewrite 2 [h2]
    abel
  have hmp : (G m).PosSemidef := by
    rw [hGm]
    exact (hx₀.2.add hp).smul (by norm_num)
  have hkm : ∀ n : κ → ℝ, G m *ᵥ n = 0 → G x₀ *ᵥ n = 0 ∧ G x *ᵥ n = 0 := by
    intro n hn
    rw [hGm, Matrix.smul_mulVec] at hn
    have hn' : (G x₀ + G x) *ᵥ n = 0 := by
      have := congrArg (fun v => (2 : ℝ) • v) hn
      simpa [smul_smul] using this
    exact ker_add_posSemidef hx₀.2 hp hn'
  have hle : kerSub (G m) ≤ kerSub (G x₀) := fun n hn => (hkm n hn).1
  have hmin : φ x₀ ≤ φ m :=
    Function.argminOn_le φ {x | x ∈ L ∧ (G x).PosSemidef} (a := m) ⟨hmL, hmp⟩
  have heq : kerSub (G m) = kerSub (G x₀) := Submodule.eq_of_le_of_finrank_le hle hmin
  have hn' : n ∈ kerSub (G m) := heq ▸ (mem_kerSub.mpr hn)
  exact (hkm n hn').2

/-- The eigenvectors with positive eigenvalue of a positive semidefinite matrix, as the columns of
a matrix. They span the range of the matrix. -/
noncomputable def rangeBasis [DecidableEq κ] {X : Matrix κ κ ℝ} (hX : X.PosSemidef) :
    Matrix κ {i // 0 < hX.isHermitian.eigenvalues i} ℝ :=
  fun a p => (hX.isHermitian.eigenvectorUnitary : Matrix κ κ ℝ) a p

/-- **Compression onto the range.** Let `X` be positive semidefinite and let `B` consist of its
eigenvectors with positive eigenvalue. Then `Bᵀ X B` is the positive diagonal matrix of these
eigenvalues, and every symmetric matrix `Y` whose kernel contains that of `X` satisfies
`Y = B (Bᵀ Y B) Bᵀ`. -/
theorem rangeBasis_spec [DecidableEq κ] {X : Matrix κ κ ℝ} (hX : X.PosSemidef) :
    (rangeBasis hX)ᵀ * X * rangeBasis hX =
        Matrix.diagonal (fun p : {i // 0 < hX.isHermitian.eigenvalues i} =>
          hX.isHermitian.eigenvalues p) ∧
      ∀ Y : Matrix κ κ ℝ, Yᵀ = Y → (∀ n, X *ᵥ n = 0 → Y *ᵥ n = 0) →
        Y = rangeBasis hX * ((rangeBasis hX)ᵀ * Y * rangeBasis hX) * (rangeBasis hX)ᵀ := by
  set d := hX.isHermitian.eigenvalues with hd
  set B := rangeBasis hX with hB
  set U : Matrix κ κ ℝ := (hX.isHermitian.eigenvectorUnitary : Matrix κ κ ℝ) with hU
  have hBU : ∀ a (p : {i // 0 < d i}), B a p = U a p := fun _ _ => rfl
  have hUtU : Uᵀ * U = 1 := by
    have h := Matrix.UnitaryGroup.star_mul_self hX.isHermitian.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUUt : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff (A := U)).mp hX.isHermitian.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  -- the columns of `U` are eigenvectors
  have hcol : ∀ j, X *ᵥ (fun a => U a j) = d j • (fun a => U a j) := fun j =>
    hX.isHermitian.mulVec_eigenvectorBasis j
  have hXU : ∀ a j, (X * U) a j = d j * U a j := fun a j => by
    have h := congrFun (hcol j) a
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  have hd0 : ∀ j, ¬ 0 < d j → d j = 0 := fun j hj =>
    le_antisymm (not_lt.mp hj) (hX.eigenvalues_nonneg j)
  constructor
  · ext p q
    have h1 : (Bᵀ * X * B) p q = ∑ a, U a p * (X * U) a q := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.transpose_apply, Matrix.mul_apply, hBU]
    have h2 : ∑ a, U a p * U a q = (1 : Matrix κ κ ℝ) p q := by
      rw [← hUtU, Matrix.mul_apply]
      rfl
    have h3 : ∑ a, U a p * (d q * U a q) = d q * ∑ a, U a p * U a q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1]
    simp only [hXU]
    rw [h3, h2, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp [hd]
    · have hne : (p : κ) ≠ q := fun h => hpq (Subtype.ext h)
      simp [hpq, hne]
  · intro Y hYsym hker
    -- `Y` kills the columns of `U` that are not in `B`
    have hYU : ∀ a j, ¬ 0 < d j → (Y * U) a j = 0 := fun a j hj => by
      have h1 : X *ᵥ (fun a => U a j) = 0 := by rw [hcol j, hd0 j hj, zero_smul]
      have h2 := congrFun (hker _ h1) a
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h2
    have hYB : Y = Y * B * Bᵀ := by
      ext a b
      have h1 : Y a b = ∑ j, (Y * U) a j * U b j := by
        have h : Y * U * Uᵀ = Y := by rw [Matrix.mul_assoc, hUUt, Matrix.mul_one]
        conv_lhs => rw [← h]
        rw [Matrix.mul_apply]
        rfl
      have h2 : ∑ j, (Y * U) a j * U b j =
          ∑ j ∈ Finset.univ.filter (fun j => 0 < d j), (Y * U) a j * U b j := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : 0 < d j
          · simp [hj]
          · simp [hj, hYU a j hj]
      have h3 : ∑ j ∈ Finset.univ.filter (fun j => 0 < d j), (Y * U) a j * U b j =
          ∑ p : {i // 0 < d i}, (Y * U) a p * U b p :=
        Finset.sum_subtype (Finset.univ.filter (fun j => 0 < d j)) (by simp)
          (fun j => (Y * U) a j * U b j)
      rw [h1, h2, h3, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hBU]
    have hBY : Y = B * Bᵀ * Y := by
      have h := congrArg Matrix.transpose hYB
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hYsym,
        ← Matrix.mul_assoc] at h
      exact h
    calc Y = B * Bᵀ * Y := hBY
      _ = B * Bᵀ * (Y * B * Bᵀ) := by rw [← hYB]
      _ = B * (Bᵀ * Y * B) * Bᵀ := by simp only [Matrix.mul_assoc]

/-- The trace of a product of two positive semidefinite real matrices is nonnegative. -/
theorem trace_mul_nonneg {A A' : Matrix κ κ ℝ} (hA : A.PosSemidef) (hA' : A'.PosSemidef) :
    0 ≤ (A * A').trace := by
  classical
  obtain ⟨hdiag, hY⟩ := rangeBasis_spec hA
  have hrep := hY A (transpose_eq_of_posSemidef hA) (fun n hn => hn)
  rw [hdiag] at hrep
  have h2 : ((rangeBasis hA)ᵀ * A' * rangeBasis hA).PosSemidef := by
    have h := hA'.conjTranspose_mul_mul_same (rangeBasis hA)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have e1 : A * A' = rangeBasis hA *
      (Matrix.diagonal (fun p : {i // 0 < hA.isHermitian.eigenvalues i} =>
        hA.isHermitian.eigenvalues p) * ((rangeBasis hA)ᵀ * A')) := by
    conv_lhs => rw [hrep]
    simp only [Matrix.mul_assoc]
  have e2 : Matrix.diagonal (fun p : {i // 0 < hA.isHermitian.eigenvalues i} =>
        hA.isHermitian.eigenvalues p) * ((rangeBasis hA)ᵀ * A') * rangeBasis hA =
      Matrix.diagonal (fun p : {i // 0 < hA.isHermitian.eigenvalues i} =>
        hA.isHermitian.eigenvalues p) * ((rangeBasis hA)ᵀ * A' * rangeBasis hA) := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, e2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg p.2.le h2.diag_nonneg

/-- **Farkas' lemma for spectrahedra.** If the affine function `w` is nonnegative on the nonempty
spectrahedron `{x ∈ L | G x is positive semidefinite}`, then there are a positive semidefinite
matrix `T` and a constant `t₀ ≥ 0` with `w x = tr (T * G x) + t₀` for all points `x` of the
spectrahedron. -/
theorem sdp_farkas (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (w : F →ᵃ[ℝ] ℝ)
    (hne : ∃ x ∈ L, (G x).PosSemidef) (hw : ∀ x ∈ L, (G x).PosSemidef → 0 ≤ w x) :
    ∃ (T : Matrix κ κ ℝ) (t₀ : ℝ), T.PosSemidef ∧ 0 ≤ t₀ ∧
      ∀ x ∈ L, (G x).PosSemidef → w x = (T * G x).trace + t₀ := by
  classical
  obtain ⟨x₀, hx₀, hp₀, hker⟩ := exists_minimal_kernel L G hne
  obtain ⟨hdiag, hrep⟩ := rangeBasis_spec hp₀
  set B := rangeBasis hp₀ with hB
  -- compression `M ↦ Bᵀ M B` and its right inverse on the face `M ↦ B M Bᵀ`
  let cmp : Matrix κ κ ℝ →ₗ[ℝ] Matrix {i // 0 < hp₀.isHermitian.eigenvalues i}
      {i // 0 < hp₀.isHermitian.eigenvalues i} ℝ :=
    { toFun := fun M => Bᵀ * M * B
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by simp }
  let fac : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ :=
    { toFun := fun M => B * (Bᵀ * M * B) * Bᵀ - M
      map_add' := fun M N => by
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c M => by simp [smul_sub] }
  let sym : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ :=
    { toFun := fun M => Mᵀ - M
      map_add' := fun M N => by
        simp only [Matrix.transpose_add]
        abel
      map_smul' := fun c M => by simp [smul_sub] }
  -- the affine subspace of the points whose matrix lies in the face of `G x₀`
  let L' : AffineSubspace ℝ F :=
    L ⊓ ((LinearMap.ker fac).toAffineSubspace.comap G ⊓
      (LinearMap.ker sym).toAffineSubspace.comap G)
  have hfac : ∀ M, fac M = B * (Bᵀ * M * B) * Bᵀ - M := fun _ => rfl
  have hsymm : ∀ M, sym M = Mᵀ - M := fun _ => rfl
  have hL' : ∀ x, x ∈ L' ↔ x ∈ L ∧ B * (Bᵀ * G x * B) * Bᵀ = G x ∧ (G x)ᵀ = G x := fun x => by
    simp only [L', AffineSubspace.mem_inf_iff, AffineSubspace.mem_comap,
      Submodule.mem_toAffineSubspace, LinearMap.mem_ker, hfac, hsymm, sub_eq_zero]
  have hmemL' : ∀ x ∈ L, (G x).PosSemidef → x ∈ L' := fun x hx hp =>
    (hL' x).mpr ⟨hx, (hrep (G x) (transpose_eq_of_posSemidef hp) (hker x hx hp)).symm,
      transpose_eq_of_posSemidef hp⟩
  let G' : F →ᵃ[ℝ] Matrix {i // 0 < hp₀.isHermitian.eigenvalues i}
      {i // 0 < hp₀.isHermitian.eigenvalues i} ℝ := cmp.toAffineMap.comp G
  have hG' : ∀ x, G' x = Bᵀ * G x * B := fun x => rfl
  obtain ⟨T', t₀, hT', ht₀, hcert⟩ := sdp_farkas_slater L' G' w
    (fun x hx => by
      rw [hG', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ((hL' x).mp hx).2.2, Matrix.mul_assoc])
    (hmemL' x₀ hx₀ hp₀) (d := fun p => hp₀.isHermitian.eigenvalues p) (fun p => p.2)
    (by rw [hG']; exact hdiag)
    (fun x hx hp => by
      have hx' := (hL' x).mp hx
      refine hw x hx'.1 ?_
      rw [← hx'.2.1]
      have h := hp.mul_mul_conjTranspose_same B
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hG'] at h)
  refine ⟨B * T' * Bᵀ, t₀, ?_, ht₀, fun x hx hp => ?_⟩
  · have h := hT'.mul_mul_conjTranspose_same B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have e1 : B * T' * Bᵀ * G x = B * (T' * (Bᵀ * G x)) := by simp only [Matrix.mul_assoc]
    have e2 : T' * (Bᵀ * G x) * B = T' * (Bᵀ * G x * B) := by simp only [Matrix.mul_assoc]
    have e3 : (B * (T' * (Bᵀ * G x))).trace = (T' * (Bᵀ * G x) * B).trace :=
      Matrix.trace_mul_comm _ _
    rw [hcert x (hmemL' x hx hp), hG', e1, e3, e2]

end Lemmata.ExtendedFormulations.Proof

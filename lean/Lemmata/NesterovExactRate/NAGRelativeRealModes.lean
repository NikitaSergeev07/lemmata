module

public import Lemmata.NesterovExactRate.NAGRelativeAtoms

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The frozen scalar/planar packing, with exactly one coordinate at each endpoint
angle. The inner-product formula explicitly requires reality in the omitted
boundary coordinate. Packing itself is real-linear for every input. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem width_pos (θ : Angle) : 0 < width θ := by unfold width; split_ifs <;> norm_num

theorem width_eq_one_or_two (θ : Angle) : width θ = 1 ∨ width θ = 2 := by
  unfold width
  split_ifs <;> simp

theorem width_eq_one_iff (θ : Angle) :
    width θ = 1 ↔ θ.val = 0 ∨ θ.val = Real.pi := by
  unfold width
  split_ifs with h <;> simp [h]

/-- The scalar endpoint symbols are real, even for totalized q=0. -/
theorem z_boundary_im (q : ℝ) (θ : Angle) (hθ : width θ = 1) : (z q θ).im = 0 := by
  rcases (width_eq_one_iff θ).mp hθ with h | h
  · simp [z, h]
  · rw [z, h, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    simp

theorem pack_add (A : Atoms) (v w : Fin A.count → ℂ) :
    pack A (v+w) = pack A v + pack A w := by
  unfold pack
  rw [← map_add]
  congr 1
  ext k
  by_cases h : k.2.val = 0 <;> simp [h, PiLp.add_apply]

theorem pack_smul (A : Atoms) (a : ℝ) (v : Fin A.count → ℂ) :
    pack A (a • v) = a • pack A v := by
  unfold pack
  rw [← map_smul]
  congr 1
  ext k
  by_cases h : k.2.val = 0 <;> simp [h, PiLp.smul_apply]

/-- A named real-linear map for recurrence transport; no spectral assumptions. -/
def packRealLinearMap (A : Atoms) : (Fin A.count → ℂ) →ₗ[ℝ] Space (modeDimension A) where
  toFun := pack A
  map_add' := pack_add A
  map_smul' := pack_smul A

/-- Omitting a boundary imaginary coordinate is valid under these
explicit reality conditions; no such condition is imposed at an interior angle. -/
theorem pack_inner (A : Atoms) (v w : Fin A.count → ℂ)
    (hv : BoundaryReal A v) (hw : BoundaryReal A w) :
    inner ℝ (pack A v) (pack A w) = ∑ j, (star (v j) * w j).re := by
  unfold pack
  rw [LinearIsometryEquiv.inner_map_map, PiLp.inner_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : Fin (width (A.angle j)), inner ℝ
    (if k.val = 0 then (v j).re else (v j).im)
    (if k.val = 0 then (w j).re else (w j).im)) = _
  rcases width_eq_one_or_two (A.angle j) with h | h
  · rw [h]
    simp [hv j h, hw j h, Complex.mul_re, mul_comm]
  · rw [h]
    simp [Fin.sum_univ_succ, Complex.mul_re, mul_comm]

theorem pack_norm_sq (A : Atoms) (v : Fin A.count → ℂ) (hv : BoundaryReal A v) :
    ‖pack A v‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pack_inner A v v hv hv]
  simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem atomicData_modeDimension_pos (ν : ProbabilityMeasure Angle) (A : Atoms)
    (hA : AtomicData ν A) : 1 ≤ modeDimension A := by
  obtain ⟨j⟩ := atomicData_index_nonempty ν A hA
  exact Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr
    ⟨⟨j, ⟨0, width_pos (A.angle j)⟩⟩⟩)

theorem complexR_boundary_real (q : ℝ) (A : Atoms) (t : ℤ) :
    BoundaryReal A (complexR q A t) := by
  intro j hj
  have hz : ((z q (A.angle j)).re : ℂ) = z q (A.angle j) := by
    apply Complex.ext <;> simp [z_boundary_im q (A.angle j) hj]
  rw [complexR, ← hz, ← Complex.ofReal_zpow, ← Complex.ofReal_mul]
  rfl

theorem complexSigma_boundary_real (s q : ℝ) (A : Atoms) (t : ℤ) :
    BoundaryReal A (complexSigma s q A t) := by
  intro j hj
  have hz : ((z q (A.angle j)).re : ℂ) = z q (A.angle j) := by
    apply Complex.ext <;> simp [z_boundary_im q (A.angle j) hj]
  have hd : (nagIterateCoefficient (s : ℂ) (z q (A.angle j))).im = 0 := by
    rw [← hz, iterateCoefficient_ofReal]
    rfl
  simp only [complexSigma, Complex.mul_im, hd, complexR_boundary_real q A t j hj,
    mul_zero, zero_mul, add_zero]

end NAGRelative

end

end Lemmata.NesterovExactRate

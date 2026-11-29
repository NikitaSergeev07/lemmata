module

public import Lemmata.NesterovExactRate.NAGRelativeFocusedFourier

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Bounded measurable quadratic supplies are continuous on coordinate L2.
No Hermitian positivity, continuous multiplier, or pointwise convergence is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate
namespace NAGRelative.SourceFourier
open SignalAnalysis

section ScalarL2
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem bounded_mul_memLp {m g : α → ℂ} {M : ℝ}
    (hm : AEStronglyMeasurable m μ) (hM : ∀ᵐ x ∂μ, ‖m x‖ ≤ M)
    (hg : MemLp g 2 μ) : MemLp (fun x ↦ m x * g x) 2 μ := by
  apply hg.of_le_mul (c := M) (hm.mul hg.aestronglyMeasurable)
  filter_upwards [hM] with x hx
  simpa only [Pi.mul_apply, norm_mul] using
    mul_le_mul_of_nonneg_right hx (norm_nonneg (g x))

theorem integral_star_mul_toLp {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, star (f x) * g x ∂μ) = inner ℂ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

theorem toLp_tendsto_of_mse {f : ℕ → α → ℂ} {g : α → ℂ}
    (hf : ∀ N, MemLp (f N) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun N ↦ ∫ x, ‖f N x - g x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun N ↦ (hf N).toLp (f N)) atTop (nhds (hg.toLp g)) := by
  have heq (N : ℕ) : (∫ x, ‖f N x - g x‖ ^ 2 ∂μ) =
      ‖(hf N).toLp (f N) - hg.toLp g‖ ^ 2 := by
    change (∫ x, ‖(f N - g) x‖ ^ 2 ∂μ) = _
    rw [toLp_integral_norm_sq ((hf N).sub hg), MemLp.toLp_sub]
  simp_rw [heq] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h.sqrt

theorem bounded_mul_tendsto {m g : α → ℂ} {f : ℕ → α → ℂ} {M : ℝ}
    (hm : AEStronglyMeasurable m μ) (hM : ∀ᵐ x ∂μ, ‖m x‖ ≤ M)
    (hf : ∀ N, MemLp (f N) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun N ↦ (hf N).toLp (f N)) atTop (nhds (hg.toLp g))) :
    Tendsto (fun N ↦ (bounded_mul_memLp hm hM (hf N)).toLp (fun x ↦ m x * f N x))
      atTop (nhds ((bounded_mul_memLp hm hM hg).toLp (fun x ↦ m x * g x))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb (N : ℕ) :
      ‖(bounded_mul_memLp hm hM (hf N)).toLp (fun x ↦ m x * f N x) -
        (bounded_mul_memLp hm hM hg).toLp (fun x ↦ m x * g x)‖ ≤
      M * ‖(hf N).toLp (f N) - hg.toLp g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub
      ((bounded_mul_memLp hm hM (hf N)).toLp (fun x ↦ m x * f N x))
      ((bounded_mul_memLp hm hM hg).toLp (fun x ↦ m x * g x)),
      Lp.coeFn_sub ((hf N).toLp (f N)) (hg.toLp g),
      (bounded_mul_memLp hm hM (hf N)).coeFn_toLp,
      (bounded_mul_memLp hm hM hg).coeFn_toLp,
      (hf N).coeFn_toLp, hg.coeFn_toLp, hM] with x ha hb hc hd he hf hm'
    simp only [ha, hb, Pi.sub_apply, hc, hd, he, hf, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right hm' (norm_nonneg _)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hb
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul M)

theorem bounded_term_integrable {m f g : α → ℂ} {M : ℝ}
    (hm : AEStronglyMeasurable m μ) (hM : ∀ᵐ x ∂μ, ‖m x‖ ≤ M)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ star (f x) * m x * g x) μ := by
  have hi := hf.star.integrable_mul (bounded_mul_memLp hm hM hg)
  change Integrable (fun x ↦ star (f x) * (m x * g x)) μ at hi
  simpa only [mul_assoc] using hi

theorem bounded_term_tendsto {m f g : α → ℂ} {a b : ℕ → α → ℂ} {M : ℝ}
    (hm : AEStronglyMeasurable m μ) (hM : ∀ᵐ x ∂μ, ‖m x‖ ≤ M)
    (ha : ∀ N, MemLp (a N) 2 μ) (hb : ∀ N, MemLp (b N) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfa : Tendsto (fun N ↦ (ha N).toLp (a N)) atTop (nhds (hf.toLp f)))
    (hgb : Tendsto (fun N ↦ (hb N).toLp (b N)) atTop (nhds (hg.toLp g))) :
    Tendsto (fun N ↦ ∫ x, star (a N x) * m x * b N x ∂μ)
      atTop (nhds (∫ x, star (f x) * m x * g x ∂μ)) := by
  have h := hfa.inner (bounded_mul_tendsto hm hM hb hg hgb) (𝕜 := ℂ)
  simpa only [← integral_star_mul_toLp, mul_assoc] using h
end ScalarL2

theorem polynomial_memLp {d : ℕ} (u : Signal d) (N : ℕ) (i : Fin d) :
    MemLp (fun θ ↦ fourierPolynomial u N θ i) 2 angularMeasure := by
  unfold fourierPolynomial
  apply memLp_finsetSum
  intro n hn
  have hcont : Continuous (fun θ : ℝ ↦ (u n i : ℂ) * circlePoint (-θ) ^ n) := by
    exact continuous_const.mul ((continuous_circlePoint.comp continuous_neg).pow n)
  apply MemLp.of_bound hcont.aestronglyMeasurable ‖(u n i : ℂ)‖
  filter_upwards [] with θ
  simp only [norm_mul, norm_pow, circlePoint_norm, one_pow, mul_one, le_refl]

theorem stack_memLp {d : ℕ} {U W : ℝ → CVector d}
    (hU : ∀ i, MemLp (fun θ ↦ U θ i) 2 angularMeasure)
    (hW : ∀ i, MemLp (fun θ ↦ W θ i) 2 angularMeasure) (i : BlockIndex d) :
    MemLp (fun θ ↦ stack (U θ) (W θ) i) 2 angularMeasure := by
  cases i with
  | inl i => exact hU i
  | inr i => exact hW i

theorem source_supply_identification_proof : SupplyIdentification := by
  intro d Pi hPi u w hu hw U W hU hW
  obtain ⟨hPm, hPh, M, hM, hPb⟩ := hPi
  let A : ℕ → ℝ → BlockIndex d → ℂ := fun N θ ↦
    stack (fourierPolynomial u N θ) (fourierPolynomial w N θ)
  let X : ℝ → BlockIndex d → ℂ := fun θ ↦ stack (U θ) (W θ)
  have hA (i : BlockIndex d) (N : ℕ) : MemLp (fun θ ↦ A N θ i) 2 angularMeasure :=
    stack_memLp (polynomial_memLp u N) (polynomial_memLp w N) i
  have hX (i : BlockIndex d) : MemLp (fun θ ↦ X θ i) 2 angularMeasure :=
    stack_memLp hU.2.1 hW.2.1 i
  have hAX (i : BlockIndex d) : Tendsto (fun N ↦ (hA i N).toLp (fun θ ↦ A N θ i))
      atTop (nhds ((hX i).toLp (fun θ ↦ X θ i))) := by
    apply toLp_tendsto_of_mse
    cases i with
    | inl i => exact hU.2.2.1 i
    | inr i => exact hW.2.2.1 i
  have hm (i j : BlockIndex d) : AEStronglyMeasurable
      (fun θ ↦ Pi (circlePoint θ) i j) angularMeasure :=
    ((hPm i j).comp continuous_circlePoint.measurable).aestronglyMeasurable
  have hb (i j : BlockIndex d) : ∀ᵐ θ ∂angularMeasure, ‖Pi (circlePoint θ) i j‖ ≤ M :=
    ae_of_all _ (fun θ ↦ hPb _ (circlePoint_norm θ) i j)
  have hi (i j : BlockIndex d) : Integrable
      (fun θ ↦ star (X θ i) * Pi (circlePoint θ) i j * X θ j) angularMeasure :=
    bounded_term_integrable (hm i j) (hb i j) (hX i) (hX j)
  have hiN (N : ℕ) (i j : BlockIndex d) : Integrable
      (fun θ ↦ star (A N θ i) * Pi (circlePoint θ) i j * A N θ j) angularMeasure :=
    bounded_term_integrable (hm i j) (hb i j) (hA i N) (hA j N)
  have ht (i j : BlockIndex d) : Tendsto
      (fun N ↦ ∫ θ, star (A N θ i) * Pi (circlePoint θ) i j * A N θ j ∂angularMeasure)
      atTop (nhds (∫ θ, star (X θ i) * Pi (circlePoint θ) i j * X θ j ∂angularMeasure)) :=
    bounded_term_tendsto (hm i j) (hb i j) (hA i) (hA j) (hX i) (hX j) (hAX i) (hAX j)
  have hiSum : Integrable
      (fun θ ↦ ∑ i, ∑ j, star (X θ i) * Pi (circlePoint θ) i j * X θ j) angularMeasure :=
    integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))
  have hlimC := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_finsetSum Finset.univ (fun j _ ↦ ht i j))
  have hlim := (Complex.continuous_re.tendsto _).comp hlimC
  refine ⟨hiSum.re, ?_⟩
  have hN (N : ℕ) : prefixSupply Pi u w N =
      (∑ i, ∑ j, ∫ θ, star (A N θ i) * Pi (circlePoint θ) i j * A N θ j
        ∂angularMeasure).re := by
    rw [prefixSupply_eq_angular]
    change (∫ θ, (∑ i, ∑ j, star (A N θ i) * Pi (circlePoint θ) i j * A N θ j).re
      ∂angularMeasure) = _
    trans (∫ θ, ∑ i, ∑ j, star (A N θ i) * Pi (circlePoint θ) i j * A N θ j
      ∂angularMeasure).re
    · exact integral_re (integrable_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ (fun j _ ↦ hiN N i j)))
    · congr 1
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hiN N i j))]
      apply Finset.sum_congr rfl
      intro i hi'
      exact integral_finsetSum _ (fun j _ ↦ hiN N i j)
  have hS : sourceSupply Pi U W =
      (∑ i, ∑ j, ∫ θ, star (X θ i) * Pi (circlePoint θ) i j * X θ j ∂angularMeasure).re := by
    change (∫ θ, (∑ i, ∑ j, star (X θ i) * Pi (circlePoint θ) i j * X θ j).re
      ∂angularMeasure) = _
    trans (∫ θ, ∑ i, ∑ j, star (X θ i) * Pi (circlePoint θ) i j * X θ j ∂angularMeasure).re
    · exact integral_re hiSum
    · congr 1
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
      apply Finset.sum_congr rfl
      intro i hi'
      exact integral_finsetSum _ (fun j _ ↦ hi i j)
  change Tendsto (fun N ↦ prefixSupply Pi u w N) atTop (nhds (sourceSupply Pi U W))
  simp_rw [hN, hS]
  exact hlim

end NAGRelative.SourceFourier
namespace NAGRelative
theorem source_supply_identification : SourceFourier.SupplyIdentification :=
  SourceFourier.source_supply_identification_proof
end NAGRelative

end

end Lemmata.NesterovExactRate

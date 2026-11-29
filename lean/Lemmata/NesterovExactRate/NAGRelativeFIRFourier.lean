module

public import Lemmata.NesterovExactRate.NAGRelativeFIRFourierCore

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The finite-delay time supplies and angular Fourier supplies have exactly
one value. Absolute convergence and the Hilbert correlation identity justify
all finite sums and integral interchanges. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis SourceFourier
local instance fir_supply_period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def fourierPair (A B c : ℝ) (U W V : ℂ) : ℝ :=
  (star ((A : ℂ)*(U-(c : ℂ)*W))*((A : ℂ)*W-(B : ℂ)*V)).re

theorem fourier_pair_expansion (A B c : ℝ) (U W V : ℂ) :
    fourierPair A B c U W V = A^2*(star U*W).re-A*B*(star U*V).re-
      c*A^2*(star W*W).re+c*A*B*(star W*V).re := by
  simp [fourierPair, Complex.mul_re, Complex.mul_im]
  ring

theorem fir_fourier_pair (A B c : ℝ) {d : ℕ} (u w : Seq d)
    (hu : InL2 u) (hw : InL2 w) (l m : ℕ) (i : Fin d) :
    Integrable (fun x : AddCircle (2*Real.pi) ↦ fourierPair A B c
      (fourier (-(l : ℤ)) x*circleSynthesis hu i x)
      (fourier (-(l : ℤ)) x*circleSynthesis hw i x)
      (fourier (-(m : ℤ)) x*circleSynthesis hw i x)) AddCircle.haarAddCircle ∧
    HasSum (fun k ↦ (A*delay u l k i-c*(A*delay w l k i))*
      (A*delay w l k i-B*delay w m k i))
      (∫ x : AddCircle (2*Real.pi), fourierPair A B c
        (fourier (-(l : ℤ)) x*circleSynthesis hu i x)
        (fourier (-(l : ℤ)) x*circleSynthesis hw i x)
        (fourier (-(m : ℤ)) x*circleSynthesis hw i x) ∂AddCircle.haarAddCircle) := by
  let F (v z : Seq d) (hv : InL2 v) (hz : InL2 z) (a b : ℕ) :=
    fun x : AddCircle (2*Real.pi) ↦
      (star (fourier (-(a : ℤ)) x*circleSynthesis hv i x)*
        (fourier (-(b : ℤ)) x*circleSynthesis hz i x)).re
  have hi (v z : Seq d) (hv : InL2 v) (hz : InL2 z) (a b : ℕ) :
      Integrable (F v z hv hz a b) AddCircle.haarAddCircle :=
    (delayed_fourier_product_integrable v z hv hz a b i).re
  have hs (v z : Seq d) (hv : InL2 v) (hz : InL2 z) (a b : ℕ) :
      HasSum (fun k ↦ delay v a k i*delay z b k i)
        (∫ x, F v z hv hz a b x ∂AddCircle.haarAddCircle) := by
    change HasSum _ (∫ x : AddCircle (2*Real.pi),
      (star (fourier (-(a : ℤ)) x*circleSynthesis hv i x)*
        (fourier (-(b : ℤ)) x*circleSynthesis hz i x)).re ∂AddCircle.haarAddCircle)
    rw [delayed_fourier_correlation]
    exact (delay_product_summable v z hv hz a b i).of_abs.hasSum
  have h1 := (hi u w hu hw l l).const_mul (A^2)
  have h2 := (hi u w hu hw l m).const_mul (A*B)
  have h3 := (hi w w hw hw l l).const_mul (c*A^2)
  have h4 := (hi w w hw hw l m).const_mul (c*A*B)
  have he : (fun x : AddCircle (2*Real.pi) ↦ fourierPair A B c
      (fourier (-(l : ℤ)) x*circleSynthesis hu i x)
      (fourier (-(l : ℤ)) x*circleSynthesis hw i x)
      (fourier (-(m : ℤ)) x*circleSynthesis hw i x)) =
      (fun x ↦ A^2*F u w hu hw l l x-A*B*F u w hu hw l m x-
        c*A^2*F w w hw hw l l x+c*A*B*F w w hw hw l m x) := by
    funext x
    exact fourier_pair_expansion _ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · rw [he]
    exact ((h1.sub h2).sub h3).add h4
  · have h := (((hs u w hu hw l l).mul_left (A^2)).sub
        ((hs u w hu hw l m).mul_left (A*B))).sub
        ((hs w w hw hw l l).mul_left (c*A^2)) |>.add
        ((hs w w hw hw l m).mul_left (c*A*B))
    convert! h using 1
    · funext k
      ring
    · have hi12 := integral_sub h1 h2
      have hi123 := integral_sub (h1.sub h2) h3
      have hi1234 := integral_add ((h1.sub h2).sub h3) h4
      simp only [Pi.sub_apply] at hi12 hi123 hi1234
      rw [he, hi1234, hi123, hi12]
      simp only [integral_const_mul]

theorem fir_row_on_circle (q : ℝ) (γ : Cycle) (x : AddCircle (2*Real.pi))
    (j : Fin (γ.1+1)) : firRow q γ (fourier 1 x) j =
      ((Real.sqrt q^γ.2 j : ℝ) : ℂ)*fourier (-((radius γ-γ.2 j : ℕ) : ℤ)) x := by
  induction x using QuotientAddGroup.induction_on
  simpa only [fourier_circle, zpow_one] using fir_row_fourier q γ _ j

theorem frequency_supply_pairs (s q : ℝ) {d : ℕ} (γ : Cycle)
    (x : AddCircle (2*Real.pi)) (U W : CVector d) :
    frequencySupply s q γ (fourier 1 x) U W =
      ∑ j : Fin (γ.1+1), ∑ i : Fin d,
        fourierPair (Real.sqrt q^γ.2 j) (Real.sqrt q^γ.2 (j+1)) (c s)
          (fourier (-((radius γ-γ.2 j : ℕ) : ℤ)) x*U i)
          (fourier (-((radius γ-γ.2 j : ℕ) : ℤ)) x*W i)
          (fourier (-((radius γ-γ.2 (j+1) : ℕ) : ℤ)) x*W i) := by
  simp only [frequencySupply, fir_row_on_circle]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  unfold fourierPair
  congr 1
  simp only [star_mul, star_sub]
  push_cast
  ring

theorem cycle_fourier_hasSum (s q : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d)
    (hu : InL2 u) (hw : InL2 w) :
    Integrable (fun x : AddCircle (2*Real.pi) ↦ frequencySupply s q γ (fourier 1 x)
      (fun i ↦ circleSynthesis hu i x) (fun i ↦ circleSynthesis hw i x))
      AddCircle.haarAddCircle ∧
    HasSum (firSupply s q γ u w)
      (∫ x : AddCircle (2*Real.pi), frequencySupply s q γ (fourier 1 x)
        (fun i ↦ circleSynthesis hu i x) (fun i ↦ circleSynthesis hw i x)
        ∂AddCircle.haarAddCircle) := by
  have hp (j : Fin (γ.1+1)) (i : Fin d) :=
    fir_fourier_pair (Real.sqrt q^γ.2 j) (Real.sqrt q^γ.2 (j+1)) (c s)
      u w hu hw (radius γ-γ.2 j) (radius γ-γ.2 (j+1)) i
  refine ⟨?_, ?_⟩
  · simp_rw [frequency_supply_pairs]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ (hp j i).1
  · have ht := hasSum_sum (s := Finset.univ) fun j _ ↦
      hasSum_sum (s := Finset.univ) fun i _ ↦ (hp j i).2
    convert! ht using 1
    simp_rw [frequency_supply_pairs]
    rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun i _ ↦ (hp j i).1))]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ (fun i _ ↦ (hp j i).1)

end NAGRelative

end

end Lemmata.NesterovExactRate

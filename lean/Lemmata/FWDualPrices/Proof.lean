module

public import Lemmata.FWDualPrices.Statement
public import Lemmata.FrankWolfe.Proof.Run

@[expose] public section

/-!
# Dual prices for Frank–Wolfe algorithms: proofs

Everything is linear algebra plus the two inequalities of convexity and smoothness at `x`. Dual
prices give `g z = -λAz ≥ -λb = g v` on `P`, the Frank–Wolfe gap is
`g(x - v) = -λAx + λb`, and for common dual prices `g(v' - v) = -λb' + λb`. The lower bounds of
Observation 2.1 are `f(z) ≥ f(x) + g(z - x)` with `g z ≥ g v` (or `g v'`), and the upper bound is
smoothness along `x' - x = v' - v`.
-/

namespace Lemmata.FWDualPrices

open Lemmata.FrankWolfe

universe u

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

theorem neg_sum_apply (lam : Fin m → ℝ) (a : Fin m → StrongDual ℝ E) (z : E) :
    (-∑ i, lam i • a i) z = -∑ i, lam i * a i z := by
  simp

theorem dual_certificate_aux (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ) (g : StrongDual ℝ E)
    (v : E) (lam : Fin m → ℝ) (hv : v ∈ poly a b) (hlam : ∀ i, 0 ≤ lam i)
    (hg : g = -∑ i, lam i • a i) :
    (IsDualPrice a b g v lam ↔ ∀ i, 0 < lam i → a i v = b i) ∧
      (IsDualPrice a b g v lam → IsFWVertex (poly a b) g v) := by
  have hgv : g v = -∑ i, lam i * a i v := by rw [hg, neg_sum_apply]
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ lam i * (b i - a i v) :=
    fun i _ => mul_nonneg (hlam i) (sub_nonneg.mpr (hv i))
  have hiff : g v = -∑ i, lam i * b i ↔ ∀ i, 0 < lam i → a i v = b i := by
    have e : (g v = -∑ i, lam i * b i) ↔ ∑ i, lam i * (b i - a i v) = 0 := by
      rw [hgv]
      simp only [mul_sub, Finset.sum_sub_distrib]
      constructor <;> intro h <;> linarith
    rw [e, Finset.sum_eq_zero_iff_of_nonneg hterm]
    constructor
    · intro h i hi
      have := h i (Finset.mem_univ _)
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    · intro h i _
      rcases (hlam i).lt_or_eq with hp | h0
      · rw [h i hp, sub_self, mul_zero]
      · rw [← h0, zero_mul]
  constructor
  · constructor
    · intro h
      exact hiff.mp h.2.2
    · intro h
      exact ⟨hlam, hg, hiff.mpr h⟩
  · intro h
    refine ⟨hv, fun z hz => ?_⟩
    rw [h.2.2, hg, neg_sum_apply]
    have : ∑ i, lam i * a i z ≤ ∑ i, lam i * b i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (hlam i)
    linarith

theorem dual_certificate : DualCertificate.{u} := by
  intro E _ _ m a b g v lam hv hlam hg
  exact dual_certificate_aux a b g v lam hv hlam hg

theorem gap_complementarity : GapComplementarity.{u} := by
  intro E _ _ m a b g v lam h x
  rw [map_sub, h.2.2, h.2.1, neg_sum_apply]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem dual_price_sensitivity : DualPriceSensitivity.{u} := by
  intro E _ _ m a b b' D f L x v v' hPD hPD' hconv hsmooth hx hdiff hv hv' hx'
  set g := fderiv ℝ f x with hgdef
  have hxD : x ∈ D := hPD hx
  have hlow : ∀ z ∈ D, f x + g (z - x) ≤ f z := fun z hz =>
    convexOn_add_fderiv_le hconv hxD hdiff hz
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_, fun lam hl hl' => ?_⟩
  · have h1 := hlow z (hPD hz)
    have h2 := hv.2 z hz
    rw [map_sub] at h1
    rw [map_sub]
    linarith
  · have h1 := hlow z (hPD' hz)
    have h2 := hv'.2 z hz
    rw [map_sub] at h1
    rw [map_sub, map_sub]
    linarith
  · have h := hsmooth x hxD (x - v + v') (hPD' hx')
    have e : x - v + v' - x = v' - v := by abel
    rw [e] at h
    exact h
  · rw [map_sub, hl'.2.2, hl.2.2]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

theorem translate_feasible : TranslateFeasible.{u} := by
  intro E _ _ m a b b' x v v' hx hv' htight hslack i
  have e : a i (x - v + v') = a i x - a i v + a i v' := by
    rw [map_add, map_sub]
  rw [e]
  rcases (hx i).lt_or_eq with hlt | heq
  · have h1 := hslack i hlt
    have h2 : a i v' - a i v ≤ ‖a i‖ * ‖v' - v‖ := by
      rw [← map_sub]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (a i).le_opNorm (v' - v))
    have h3 := neg_abs_le (b' i - b i)
    have h4 := norm_nonneg (a i)
    linarith
  · have := htight i heq
    have := hv' i
    linarith

end Proof

end Lemmata.FWDualPrices

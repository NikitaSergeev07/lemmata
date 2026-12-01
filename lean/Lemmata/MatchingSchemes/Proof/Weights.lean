module

public import Lemmata.MatchingSchemes.Proof.Hellinger

@[expose] public section

/-!
# Mutual information of weights

For nonnegative weights `w` on a product `X × K`, `weightInfo w` is the mutual information of the
two coordinates under the distribution proportional to `w`. It does not increase when the first
coordinate is replaced by a function of it, and it is bounded from below by the mass of the
values `k` of the second coordinate at which some weight `w (x, k)` deviates from the product of
the marginals by a fixed factor.
-/

namespace Lemmata.MatchingSchemes

open Real Lemmata.ExtendedFormulations

variable {X X' K : Type*} [Fintype X] [Fintype X'] [Fintype K]

/-- The mutual information of the two coordinates under the distribution proportional to the
weights `w`. -/
noncomputable def weightInfo (w : X × K → ℝ) : ℝ :=
  mutualInfo (fun p => w p / ∑ p', w p') Prod.fst Prod.snd

/-- Nonnegative weights of positive total mass define a distribution. -/
theorem isDistribution_normalize (w : X × K → ℝ) (hw : ∀ p, 0 ≤ w p) (hW : 0 < ∑ p, w p) :
    IsDistribution fun p => w p / ∑ p', w p' :=
  ⟨fun p => div_nonneg (hw p) hW.le, by rw [← Finset.sum_div, div_self hW.ne']⟩

/-- **Deviating weights carry information.** Let `B` be a set of values `k` of the second
coordinate, each with a value `x k` of the first coordinate at which the weight deviates from
the product of the marginals by the factor `δ`. Then the mutual information is at least
`δ² / 9` times the mass that the product of the marginals gives to these pairs. -/
theorem weightInfo_ge_of_deviation (w : X × K → ℝ) (hw : ∀ p, 0 ≤ w p) (hW : 0 < ∑ p, w p)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (B : Finset K) (x : K → X)
    (hdev : ∀ k ∈ B, δ * ((∑ k', w (x k, k')) * (∑ a, w (a, k)) / ∑ p, w p) ≤
      |w (x k, k) - (∑ k', w (x k, k')) * (∑ a, w (a, k)) / ∑ p, w p|) :
    δ ^ 2 / 9 * ∑ k ∈ B, (∑ k', w (x k, k')) * (∑ a, w (a, k)) / (∑ p, w p) ^ 2 ≤
      weightInfo w := by
  set W := ∑ p, w p with hWdef
  have hP := isDistribution_normalize w hw hW
  have h := mutualInfo_ge_sum_sq (fun p => w p / W) hP
  have hX : ∀ a, law (fun p : X × K => w p / W) Prod.fst a = (∑ k', w (a, k')) / W := fun a => by
    rw [law_fst, Finset.sum_div]
  have hK : ∀ k, law (fun p : X × K => w p / W) Prod.snd k = (∑ a, w (a, k)) / W := fun k => by
    rw [law_snd, Finset.sum_div]
  have hwX : ∀ a, 0 ≤ ∑ k', w (a, k') := fun a => Finset.sum_nonneg fun _ _ => hw _
  have hwK : ∀ k, 0 ≤ ∑ a, w (a, k) := fun k => Finset.sum_nonneg fun _ _ => hw _
  refine le_trans ?_ h
  rw [Finset.sum_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun k hk => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun k _ _ =>
      Finset.sum_nonneg fun a _ => sq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => (√(w (a, k) / W) -
    √(law (fun p : X × K => w p / W) Prod.fst a * law (fun p : X × K => w p / W) Prod.snd k)) ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ (x k)))
  simp only [hX, hK]
  have hb : 0 ≤ (∑ k', w (x k, k')) / W * ((∑ a, w (a, k)) / W) :=
    mul_nonneg (div_nonneg (hwX _) hW.le) (div_nonneg (hwK _) hW.le)
  have hd := hdev k hk
  have e : w (x k, k) / W - (∑ k', w (x k, k')) / W * ((∑ a, w (a, k)) / W) =
      (w (x k, k) - (∑ k', w (x k, k')) * (∑ a, w (a, k)) / W) / W := by
    field_simp
  have h2 : δ * ((∑ k', w (x k, k')) / W * ((∑ a, w (a, k)) / W)) ≤
      |w (x k, k) / W - (∑ k', w (x k, k')) / W * ((∑ a, w (a, k)) / W)| := by
    rw [e, abs_div, abs_of_pos hW]
    have h3 := div_le_div_of_nonneg_right hd hW.le
    refine le_trans (le_of_eq ?_) h3
    field_simp
  have h4 := sqrt_sub_sq_ge (div_nonneg (hw _) hW.le) hb hδ0 hδ1 h2
  refine le_trans (le_of_eq ?_) h4
  field_simp

/-- **Data processing.** Replacing the first coordinate by a function of it does not increase
the mutual information. -/
theorem weightInfo_map_le [DecidableEq X'] (w : X × K → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hW : 0 < ∑ p, w p) (f : X → X') :
    weightInfo (fun p : X' × K => ∑ a, if f a = p.1 then w (a, p.2) else 0) ≤ weightInfo w := by
  classical
  set W := ∑ p, w p with hWdef
  have hP := isDistribution_normalize w hw hW
  have h1 : mutualInfo (fun p : X × K => w p / W) (f ∘ Prod.fst) Prod.snd ≤
      mutualInfo (fun p : X × K => w p / W) Prod.fst Prod.snd := by
    rw [← condMutualInfo_const hP, ← condMutualInfo_const hP]
    exact condMutualInfo_comp_le hP.1 Prod.fst f Prod.snd _
  have hlaw : ∀ p' : X' × K, law (fun p : X × K => w p / W)
      (fun p => ((f ∘ Prod.fst) p, Prod.snd p)) p' =
      (∑ a, if f a = p'.1 then w (a, p'.2) else 0) / W := by
    rintro ⟨a', k⟩
    simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      Fintype.sum_prod_type, Function.comp_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single k]
    · by_cases ha : f a = a' <;> simp [ha]
    · intro k' _ hk'
      simp [hk']
    · intro h
      exact absurd (Finset.mem_univ _) h
  have htot : ∑ p' : X' × K, ∑ a, (if f a = p'.1 then w (a, p'.2) else 0) = W := by
    have e1 : ∀ k, ∑ a' : X', ∑ a, (if f a = a' then w (a, k) else 0) = ∑ a, w (a, k) := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    rw [hWdef, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => e1 k
  have e : (fun p' : X' × K => (∑ a, if f a = p'.1 then w (a, p'.2) else 0) /
      ∑ p'' : X' × K, ∑ a, (if f a = p''.1 then w (a, p''.2) else 0)) =
      law (fun p : X × K => w p / W) fun p => ((f ∘ Prod.fst) p, Prod.snd p) := by
    funext p'
    rw [hlaw, htot]
  rw [mutualInfo_eq_law] at h1
  unfold weightInfo
  rw [e]
  exact h1

end Lemmata.MatchingSchemes

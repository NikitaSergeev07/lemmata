module

public import Lemmata.MatchingSchemes.Proof.Weights

@[expose] public section

/-!
# Independent blocks

Let a probability space consist of a condition `z`, a seed `k` and a family of pairs
`(t i, t' i)`, one for each block `i`, with weights

`(∏ i, f z i (t i) * g z i (t' i)) * (a z t k * b z k t')`,

where the sum of `a z t k * b z k t'` over the seeds is the same number for all tuples of
positive weight. Then, given the condition, the blocks are independent, and the direct sum
property of mutual information bounds the logarithm of the number of seeds from below by the sum
over the blocks of the information that a block and the seed have about each other, given the
condition. For a single block and a fixed condition, this information is the mutual information
of the weights `blockMarginal`.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations

/-- The law of a pair whose second component is the first coordinate of a product space is the
law under the slice of the distribution. -/
theorem law_slice {Z Ω' C : Type*} [Fintype Z] [Fintype Ω'] (P : Z × Ω' → ℝ) (Y : Ω' → C) (c : C)
    (z : Z) : law P (fun ω => (Y ω.2, ω.1)) (c, z) = law (fun ω' => P (z, ω')) Y c := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · exact Finset.sum_congr rfl fun ω' _ => by simp
  · intro z' _ hz'
    exact Finset.sum_eq_zero fun ω' _ => by simp [hz']
  · intro h
    exact absurd (Finset.mem_univ _) h

variable {ι Z A B K : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [Fintype A] [Fintype B]
  [Fintype K]

/-- The weight of a point of the product space: a condition, a seed and a pair for every
block. -/
def blockWeight (f : Z → ι → A → ℝ) (g : Z → ι → B → ℝ) (a : Z → (ι → A) → K → ℝ)
    (b : Z → K → (ι → B) → ℝ) (ω : Z × K × (ι → A × B)) : ℝ :=
  (∏ i, f ω.1 i (ω.2.2 i).1 * g ω.1 i (ω.2.2 i).2) *
    (a ω.1 (fun i => (ω.2.2 i).1) ω.2.1 * b ω.1 ω.2.1 fun i => (ω.2.2 i).2)

/-- The weights of the pair of the block `i` and the seed, for a fixed condition `z`. -/
def blockMarginal [DecidableEq A] [DecidableEq B] (f : Z → ι → A → ℝ) (g : Z → ι → B → ℝ)
    (a : Z → (ι → A) → K → ℝ) (b : Z → K → (ι → B) → ℝ) (i : ι) (z : Z) (p : (A × B) × K) : ℝ :=
  (∑ t : ι → A, if t i = p.1.1 then (∏ j, f z j (t j)) * a z t p.2 else 0) *
    ∑ t' : ι → B, if t' i = p.1.2 then (∏ j, g z j (t' j)) * b z p.2 t' else 0

/-- The mass of the condition `z`, up to a constant factor. -/
def blockMass (f : Z → ι → A → ℝ) (g : Z → ι → B → ℝ) (z : Z) : ℝ :=
  ∏ j, (∑ x, f z j x) * ∑ y, g z j y

/-- The distribution on the product space proportional to the weights. -/
noncomputable def blockLaw (f : Z → ι → A → ℝ) (g : Z → ι → B → ℝ) (a : Z → (ι → A) → K → ℝ)
    (b : Z → K → (ι → B) → ℝ) (ω : Z × K × (ι → A × B)) : ℝ :=
  blockWeight f g a b ω / ∑ ω', blockWeight f g a b ω'

variable [DecidableEq A] [DecidableEq B]

/-- **Independent blocks.** Under the distribution proportional to the weights, the information
that the seed has about the tuple of all blocks, given the condition, is at least the average,
over the conditions, of the sum over the blocks of the mutual information of the block and the
seed. -/
theorem sum_blockInfo_le_info [Nonempty Z] (f : Z → ι → A → ℝ) (g : Z → ι → B → ℝ)
    (a : Z → (ι → A) → K → ℝ) (b : Z → K → (ι → B) → ℝ) {lam : ℝ} (hf : ∀ z i x, 0 ≤ f z i x)
    (hg : ∀ z i y, 0 ≤ g z i y) (ha : ∀ z t k, 0 ≤ a z t k) (hb : ∀ z k t, 0 ≤ b z k t)
    (hlam : 0 < lam)
    (hsum : ∀ z (t : ι → A) (t' : ι → B), (∏ i, f z i (t i)) * (∏ i, g z i (t' i)) ≠ 0 →
      ∑ k, a z t k * b z k t' = lam)
    (hF : ∀ z j, 0 < (∑ x, f z j x) * ∑ y, g z j y) :
    IsDistribution (blockLaw f g a b) ∧
      ∑ i, ∑ z, blockMass f g z * weightInfo (blockMarginal f g a b i z) ≤
        (∑ z, blockMass f g z) *
          condMutualInfo (blockLaw f g a b) (fun ω => ω.2.2) (fun ω => ω.2.1) fun ω => ω.1 := by
  classical
  set w := blockWeight f g a b with hw
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (hf _ _ _) (hg _ _ _))
      (mul_nonneg (ha _ _ _) (hb _ _ _))
  have hseed : ∀ z (x : ι → A × B),
      ∑ k, w (z, k, x) = (∏ i, f z i (x i).1 * g z i (x i).2) * lam := by
    intro z x
    simp only [hw, blockWeight]
    rw [← Finset.mul_sum]
    by_cases h0 : (∏ i, f z i (x i).1 * g z i (x i).2) = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hsum z _ _ (by rwa [← Finset.prod_mul_distrib])]
  have hmassx : ∀ z, ∑ x : ι → A × B, ∏ i, f z i (x i).1 * g z i (x i).2 = blockMass f g z := by
    intro z
    rw [← Fintype.prod_sum fun i (p : A × B) => f z i p.1 * g z i p.2, blockMass]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  set D := ∑ z, blockMass f g z with hD
  have hmass0 : ∀ z, 0 < blockMass f g z := fun z => Finset.prod_pos fun j _ => hF z j
  have hD0 : 0 < D := Finset.sum_pos (fun z _ => hmass0 z) Finset.univ_nonempty
  have hWtot : ∑ ω, w ω = D * lam := by
    rw [Fintype.sum_prod_type, hD, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type_right]
    simp_rw [hseed]
    rw [← Finset.sum_mul, hmassx]
  set W := D * lam with hW
  have hW0 : 0 < W := mul_pos hD0 hlam
  set Pr : Z × K × (ι → A × B) → ℝ := fun ω => w ω / W with hPrdef
  have hPr : IsDistribution Pr :=
    ⟨fun ω => div_nonneg (hw0 ω) hW0.le, by rw [← Finset.sum_div, hWtot, div_self hW0.ne']⟩
  -- the law of the tuple and the condition
  have hlawXZ : ∀ x z, law Pr (fun ω => (ω.2.2, ω.1)) (x, z) =
      (∏ i, f z i (x i).1 * g z i (x i).2) * lam / W := by
    intro x z
    have h1 : law Pr (fun ω => (ω.2.2, ω.1)) (x, z) =
        law (fun ω' => Pr (z, ω')) (fun ω' : K × (ι → A × B) => ω'.2) x :=
      law_slice Pr (fun ω' : K × (ι → A × B) => ω'.2) x z
    rw [h1, law_snd]
    simp only [hPrdef]
    rw [← Finset.sum_div, hseed]
  have hlawZ : ∀ z, law Pr (fun ω => ω.1) z = blockMass f g z * lam / W := by
    intro z
    rw [← sum_law_pair_fst Pr (fun ω => ω.2.2) (fun ω => ω.1) z]
    simp_rw [hlawXZ]
    rw [← Finset.sum_div, ← Finset.sum_mul, hmassx]
  have hprodform : ∀ (x : ι → A × B) (z : Z), law Pr (fun ω => (ω.2.2, ω.1)) (x, z) =
      law Pr (fun ω => ω.1) z *
        ∏ i, f z i (x i).1 * g z i (x i).2 / ((∑ x, f z i x) * ∑ y, g z i y) := by
    intro x z
    have h0 : (∏ i, (∑ x, f z i x) * ∑ y, g z i y) ≠ 0 := (hmass0 z).ne'
    rw [hlawXZ, hlawZ, Finset.prod_div_distrib, blockMass]
    field_simp
  -- the law of one block, the seed and the condition
  have hlawB : ∀ i z (c : (A × B) × K), law Pr (fun ω => ((ω.2.2 i, ω.2.1), ω.1)) (c, z) =
      blockMarginal f g a b i z c / W := by
    rintro i z ⟨xi, k⟩
    have h1 : law Pr (fun ω => ((ω.2.2 i, ω.2.1), ω.1)) ((xi, k), z) =
        law (fun ω' => Pr (z, ω')) (fun ω' : K × (ι → A × B) => (ω'.2 i, ω'.1)) (xi, k) :=
      law_slice Pr (fun ω' : K × (ι → A × B) => (ω'.2 i, ω'.1)) (xi, k) z
    have h2 : law (fun ω' => Pr (z, ω')) (fun ω' : K × (ι → A × B) => (ω'.2 i, ω'.1)) (xi, k) =
        law (fun x => Pr (z, k, x)) (fun x : ι → A × B => x i) xi :=
      law_slice (fun ω' : K × (ι → A × B) => Pr (z, ω')) (fun x : ι → A × B => x i) xi k
    rw [h1, h2]
    simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, hPrdef, hw,
      blockWeight, blockMarginal]
    have e5 : (∑ x : ι → A × B, if x i = xi then
        (∏ j, f z j (x j).1 * g z j (x j).2) *
          (a z (fun i => (x i).1) k * b z k fun i => (x i).2) / W else 0) =
        ∑ tt : (ι → A) × (ι → B), if (tt.1 i, tt.2 i) = xi then
          (∏ j, f z j (tt.1 j) * g z j (tt.2 j)) * (a z tt.1 k * b z k tt.2) / W else 0 :=
      Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => A) fun _ => B) _ _
        fun x => rfl
    rw [e5, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t' _ => ?_
    obtain ⟨xa, xb⟩ := xi
    by_cases h3 : t i = xa <;> by_cases h4 : t' i = xb <;>
      simp [h3, h4, Finset.prod_mul_distrib]
    ring
  -- the information of one block
  have hblock : ∀ i, condMutualInfo Pr (fun ω => ω.2.2 i) (fun ω => ω.2.1) (fun ω => ω.1) =
      ∑ z, blockMass f g z / D * weightInfo (blockMarginal f g a b i z) := by
    intro i
    rw [condMutualInfo_eq_sum_condOn hPr.1]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hs : ∑ c', blockMarginal f g a b i z c' = blockMass f g z * lam := by
      have h3 := sum_law_pair_fst Pr (fun ω => (ω.2.2 i, ω.2.1)) (fun ω => ω.1) z
      simp_rw [hlawB] at h3
      rw [hlawZ, ← Finset.sum_div] at h3
      exact (div_left_inj' hW0.ne').mp h3
    have hlawc : law (condOn Pr ((fun ω => ω.1) ⁻¹' {z})) (fun ω => (ω.2.2 i, ω.2.1)) =
        fun c => blockMarginal f g a b i z c / ∑ c', blockMarginal f g a b i z c' := by
      funext c
      rw [law_condOn_fiber Pr (fun ω => (ω.2.2 i, ω.2.1)) (fun ω => ω.1) z c, hlawB, hlawZ, hs]
      have := (hmass0 z).ne'
      field_simp
    rw [hlawZ, mutualInfo_eq_law, hlawc]
    unfold weightInfo
    congr 1
    rw [hW]
    field_simp
  have hds := sum_condMutualInfo_le_of_prod hPr.1 (fun ω : Z × K × (ι → A × B) => ω.2.2)
    (fun ω => ω.2.1) (fun ω => ω.1)
    (fun i (p : A × B) (z : Z) => f z i p.1 * g z i p.2 / ((∑ x, f z i x) * ∑ y, g z i y))
    hprodform
  simp only [hblock] at hds
  have e : ∑ i, ∑ z, blockMass f g z * weightInfo (blockMarginal f g a b i z) =
      D * ∑ i, ∑ z, blockMass f g z / D * weightInfo (blockMarginal f g a b i z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    field_simp
  have hPrEq : blockLaw f g a b = Pr := by
    funext ω
    rw [blockLaw, hWtot]
  rw [hPrEq, e]
  exact ⟨hPr, mul_le_mul_of_nonneg_left hds hD0.le⟩

/-- **Independent blocks and the number of seeds.** The logarithm of the number of seeds is at
least the average, over the conditions, of the sum over the blocks of the mutual information of
the block and the seed. -/
theorem sum_blockInfo_le [Nonempty Z] (f : Z → ι → A → ℝ) (g : Z → ι → B → ℝ)
    (a : Z → (ι → A) → K → ℝ) (b : Z → K → (ι → B) → ℝ) {lam : ℝ} (hf : ∀ z i x, 0 ≤ f z i x)
    (hg : ∀ z i y, 0 ≤ g z i y) (ha : ∀ z t k, 0 ≤ a z t k) (hb : ∀ z k t, 0 ≤ b z k t)
    (hlam : 0 < lam)
    (hsum : ∀ z (t : ι → A) (t' : ι → B), (∏ i, f z i (t i)) * (∏ i, g z i (t' i)) ≠ 0 →
      ∑ k, a z t k * b z k t' = lam)
    (hF : ∀ z j, 0 < (∑ x, f z j x) * ∑ y, g z j y) :
    ∑ i, ∑ z, blockMass f g z * weightInfo (blockMarginal f g a b i z) ≤
      (∑ z, blockMass f g z) * Real.log (Fintype.card K) := by
  obtain ⟨hP, h⟩ := sum_blockInfo_le_info f g a b hf hg ha hb hlam hsum hF
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun z _ => Finset.prod_nonneg fun j _ => (hF z j).le))
  rw [condMutualInfo_comm hP.1]
  exact condMutualInfo_le_log_card hP _ _ _

end Lemmata.MatchingSchemes

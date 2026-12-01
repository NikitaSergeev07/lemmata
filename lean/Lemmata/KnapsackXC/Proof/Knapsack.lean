module

public import Lemmata.KnapsackXC.Proof.Face
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Knapsack polytopes with large extension complexity

The face of the knapsack polytope where the knapsack inequality is tight projects onto the
correlation polytope, for the 0-1 knapsack polytope and for the unbounded one. Items can be
added without decreasing the extension complexity, which gives knapsack polytopes in every
dimension.
-/

namespace Lemmata.KnapsackXC

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

section FaceImage

variable {n : ℕ}

/-- The affine function `b - ∑ v, a v * x v` of the knapsack with the aggregated weights. -/
def kSlack (w : KCon n → ℝ) : (KVar n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (kCap w) - (kAgg w).toAffineMap

theorem kSlack_apply (w : KCon n → ℝ) (x : KVar n → ℝ) :
    kSlack w x = kCap w - ∑ v, kWeight w v * x v := by
  simp [kSlack, kAgg_eq_sum]

theorem kFace_eq (w : KCon n → ℝ) :
    {x : KVar n → ℝ | ∑ v, kWeight w v * x v = kCap w} = {x | kSlack w x = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, kSlack_apply, sub_eq_zero]
  exact eq_comm

/-- **The face and its projection**, for any class of integer vectors that contains the
encodings of all 0/1 vectors. -/
theorem face_image {w : KCon n → ℝ}
    (hind : ∀ d : KCon n → ℤ, ∑ c, w c * d c = 0 → ∀ c, d c = 0)
    (S : Set (KVar n → ℝ)) (hS1 : ∀ x ∈ S, ∀ v, ∃ k : ℕ, x v = k)
    (hS2 : ∀ b : Finset (Fin n), (fun v => (kEnc b v : ℝ)) ∈ S) :
    (kProj n) '' (convexHull ℝ {x | x ∈ S ∧ ∑ v, kWeight w v * x v ≤ kCap w} ∩
      {x | ∑ v, kWeight w v * x v = kCap w}) = corPolytope (Fin n) := by
  have hrange : convexHull ℝ {x | x ∈ S ∧ ∑ v, kWeight w v * x v ≤ kCap w} =
      convexHull ℝ (Set.range fun x : {x : KVar n → ℝ //
        x ∈ S ∧ ∑ v, kWeight w v * x v ≤ kCap w} => (x : KVar n → ℝ)) := by
    congr 1
    exact (Subtype.range_coe_subtype (p := fun x : KVar n → ℝ =>
      x ∈ S ∧ ∑ v, kWeight w v * x v ≤ kCap w)).symm
  have hnonneg : ∀ x : {x : KVar n → ℝ // x ∈ S ∧ ∑ v, kWeight w v * x v ≤ kCap w},
      0 ≤ kSlack w (x : KVar n → ℝ) := fun x => by
    rw [kSlack_apply]
    exact sub_nonneg.mpr x.2.2
  rw [kFace_eq, hrange, convexHull_face _ _ hnonneg, LinearMap.image_convexHull, corPolytope]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨⟨x, hxS, hxle⟩, hx0, rfl⟩, rfl⟩
    choose k hk using hS1 x hxS
    have hxk : x = fun v => (k v : ℝ) := funext hk
    have hx0' : kSlack w x = 0 := hx0
    rw [kSlack_apply, sub_eq_zero] at hx0'
    have hsol : ∀ c, kLhsNat c k = kRhs c :=
      (kAgg_eq_cap_iff hind k).mp (by rw [← hxk, kAgg_eq_sum]; exact hx0'.symm)
    refine ⟨Finset.univ.filter fun i => k (kB i) = 1, ?_⟩
    change _ = kProj n x
    rw [hxk]
    exact (kProj_of_solution k hsol).symm
  · rintro ⟨b, rfl⟩
    have hagg : kAgg w (fun v => (kEnc b v : ℝ)) = kCap w :=
      (kAgg_eq_cap_iff hind (kEnc b)).mpr (kEnc_solves b)
    rw [kAgg_eq_sum] at hagg
    refine ⟨_, ⟨⟨fun v => (kEnc b v : ℝ), hS2 b, hagg.le⟩, ?_, rfl⟩, kProj_kEnc b⟩
    change kSlack w _ = 0
    rw [kSlack_apply, hagg, sub_self]

end FaceImage

/-! ### Adding items -/

section Padding

variable {V W : Type*} [Fintype V] [Fintype W]

theorem sum_extend (f : V ↪ W) (a : V → ℝ) (a' : W → ℝ) (ha : ∀ v, a' (f v) = a v)
    (x' : W → ℝ) (hx : ∀ w, w ∉ Set.range f → x' w = 0) :
    ∑ w, a' w * x' w = ∑ v, a v * x' (f v) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) (fun w _ hw => by
    rw [hx w (by simpa using hw), mul_zero]), Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [ha]

theorem sum_restrict_le (f : V ↪ W) (a : V → ℝ) (a' : W → ℝ) (ha : ∀ v, a' (f v) = a v)
    (ha' : ∀ w, 0 ≤ a' w) (x' : W → ℝ) (hx : ∀ w, 0 ≤ x' w) :
    ∑ v, a v * x' (f v) ≤ ∑ w, a' w * x' w := by
  classical
  calc ∑ v, a v * x' (f v) = ∑ w ∈ Finset.univ.map f, a' w * x' w := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun v _ => by rw [ha]
    _ ≤ ∑ w, a' w * x' w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
          mul_nonneg (ha' w) (hx w)

/-- **Adding items.** Restricting to the old items maps the knapsack polytope with additional
items of nonnegative weight onto the knapsack polytope. The admissible values of a coordinate
are given by a predicate. -/
theorem funLeft_image_hull (f : V ↪ W) (a : V → ℝ) (a' : W → ℝ) (b : ℝ)
    (ha : ∀ v, a' (f v) = a v) (ha' : ∀ w, 0 ≤ a' w) (Adm : ℝ → Prop) (h0 : Adm 0)
    (hnn : ∀ t, Adm t → 0 ≤ t) :
    (LinearMap.funLeft ℝ ℝ f) ''
        convexHull ℝ {x' : W → ℝ | (∀ w, Adm (x' w)) ∧ ∑ w, a' w * x' w ≤ b} =
      convexHull ℝ {x : V → ℝ | (∀ v, Adm (x v)) ∧ ∑ v, a v * x v ≤ b} := by
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨x', ⟨hx1, hx2⟩, rfl⟩
    exact ⟨fun v => hx1 (f v),
      (sum_restrict_le f a a' ha ha' x' fun w => hnn _ (hx1 w)).trans hx2⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨Function.extend f x 0, ⟨fun w => ?_, ?_⟩, ?_⟩
    · by_cases hw : ∃ v, f v = w
      · obtain ⟨v, rfl⟩ := hw
        rw [f.injective.extend_apply]
        exact hx1 v
      · rw [Function.extend_apply' _ _ _ hw]
        exact h0
    · rw [sum_extend f a a' ha (Function.extend f x 0) fun w hw => by
        rw [Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hw ⟨v, hv⟩]
        rfl]
      simp only [f.injective.extend_apply]
      exact hx2
    · funext v
      simp [LinearMap.funLeft_apply, f.injective.extend_apply]

end Padding

namespace Proof

/-- **The face of a knapsack polytope.** For every `n ≥ 1` there are positive weights and a
positive capacity on the variables of the system such that the face of the 0-1 knapsack polytope
and the face of the unbounded knapsack polytope where the knapsack inequality is tight both
project onto the correlation polytope. -/
theorem knapsack_face_cor (n : ℕ) (hn : 1 ≤ n) :
    ∃ (a : KVar n → ℝ) (b : ℝ), (∀ v, 0 < a v) ∧ 0 < b ∧
      (kProj n) '' (knapsackPolytope a b ∩ {x | ∑ v, a v * x v = b}) = corPolytope (Fin n) ∧
      (kProj n) '' (unboundedKnapsack a b ∩ {x | ∑ v, a v * x v = b}) =
        corPolytope (Fin n) := by
  obtain ⟨w, hw, hind⟩ := exists_weights (KCon n)
  refine ⟨kWeight w, kCap w, kWeight_pos hw, kCap_pos hw hn, ?_, ?_⟩
  · exact face_image hind {x | ∀ v, x v = 0 ∨ x v = 1}
      (fun x hx v => by
        rcases hx v with h | h
        · exact ⟨0, by rw [h, Nat.cast_zero]⟩
        · exact ⟨1, by rw [h, Nat.cast_one]⟩)
      (fun b v => by
        rcases kEnc_zero_one b v with h | h
        · exact Or.inl (by change ((kEnc b v : ℕ) : ℝ) = 0; rw [h, Nat.cast_zero])
        · exact Or.inr (by change ((kEnc b v : ℕ) : ℝ) = 1; rw [h, Nat.cast_one]))
  · exact face_image hind {x | ∀ v, ∃ k : ℕ, x v = k} (fun x hx v => hx v)
      (fun b v => ⟨kEnc b v, rfl⟩)

theorem card_kVar (n : ℕ) : 2 * Fintype.card (KVar n) = 3 * n ^ 2 + n := by
  have h := card_ordPair n
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [sq]
  omega

/-- The correlation polytope has at most the extension complexity of the two knapsack
polytopes. -/
theorem xc_cor_le_knapsack (n : ℕ) (hn : 1 ≤ n) :
    ∃ (a : KVar n → ℝ) (b : ℝ), (∀ v, 0 < a v) ∧ 0 < b ∧
      xc (corPolytope (Fin n)) ≤ xc (knapsackPolytope a b) ∧
      xc (corPolytope (Fin n)) ≤ xc (unboundedKnapsack a b) := by
  obtain ⟨w, hw, hind⟩ := exists_weights (KCon n)
  have h1 := face_image hind {x | ∀ v, x v = 0 ∨ x v = 1}
      (fun x hx v => by
        rcases hx v with h | h
        · exact ⟨0, by rw [h, Nat.cast_zero]⟩
        · exact ⟨1, by rw [h, Nat.cast_one]⟩)
      (fun b v => by
        rcases kEnc_zero_one b v with h | h
        · exact Or.inl (by change ((kEnc b v : ℕ) : ℝ) = 0; rw [h, Nat.cast_zero])
        · exact Or.inr (by change ((kEnc b v : ℕ) : ℝ) = 1; rw [h, Nat.cast_one]))
  have h2 := face_image hind {x | ∀ v, ∃ k : ℕ, x v = k} (fun x hx v => hx v)
      (fun b v => ⟨kEnc b v, rfl⟩)
  rw [kFace_eq] at h1 h2
  refine ⟨kWeight w, kCap w, kWeight_pos hw, kCap_pos hw hn, ?_, ?_⟩
  · rw [← h1]
    exact xc_face_extension _ (kSlack w) (kProj n).toAffineMap
  · rw [← h2]
    exact xc_face_extension _ (kSlack w) (kProj n).toAffineMap

/-- The knapsack inequality is valid for both knapsack polytopes. -/
theorem knapsack_valid {V : Type*} [Fintype V] (a : V → ℝ) (b : ℝ) :
    (∀ x ∈ knapsackPolytope a b, ∑ v, a v * x v ≤ b) ∧
      ∀ x ∈ unboundedKnapsack a b, ∑ v, a v * x v ≤ b := by
  let L : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, a v • LinearMap.proj v
  have hL : ∀ x : V → ℝ, L x = ∑ v, a v * x v := fun x => by simp [L, LinearMap.sum_apply]
  have hconv : Convex ℝ {x : V → ℝ | ∑ v, a v * x v ≤ b} := by
    have h := (convex_Iic b).linear_preimage L
    have e : (L : (V → ℝ) → ℝ) ⁻¹' Set.Iic b = {x : V → ℝ | ∑ v, a v * x v ≤ b} := by
      ext x
      rw [Set.mem_preimage, Set.mem_Iic, hL]
      rfl
    rwa [e] at h
  exact ⟨fun x hx => convexHull_min (fun y hy => hy.2) hconv hx,
    fun x hx => convexHull_min (fun y hy => hy.2) hconv hx⟩

/-- **Adding items** does not decrease the extension complexity of a knapsack polytope. -/
theorem xc_knapsack_mono {V W : Type*} [Fintype V] [Fintype W] (f : V ↪ W) (a : V → ℝ)
    (a' : W → ℝ) (b : ℝ) (ha : ∀ v, a' (f v) = a v) (ha' : ∀ w, 0 ≤ a' w) :
    xc (knapsackPolytope a b) ≤ xc (knapsackPolytope a' b) ∧
      xc (unboundedKnapsack a b) ≤ xc (unboundedKnapsack a' b) := by
  constructor
  · have h := funLeft_image_hull f a a' b ha ha' (fun t => t = 0 ∨ t = 1) (Or.inl rfl) (by
      rintro t (rfl | rfl) <;> norm_num)
    change (LinearMap.funLeft ℝ ℝ f) '' knapsackPolytope a' b = knapsackPolytope a b at h
    rw [← h]
    exact xc_image (LinearMap.funLeft ℝ ℝ f).toAffineMap _
  · have h := funLeft_image_hull f a a' b ha ha' (fun t => ∃ k : ℕ, t = k)
      ⟨0, by rw [Nat.cast_zero]⟩ (by
        rintro t ⟨k, rfl⟩
        exact Nat.cast_nonneg k)
    change (LinearMap.funLeft ℝ ℝ f) '' unboundedKnapsack a' b = unboundedKnapsack a b at h
    rw [← h]
    exact xc_image (LinearMap.funLeft ℝ ℝ f).toAffineMap _

/-- **Knapsack polytopes in every dimension.** For every `N ≥ 2` there are positive weights and
a positive capacity for `N` items such that the 0-1 knapsack polytope and the unbounded knapsack
polytope have at least the extension complexity of the correlation polytope of a set with
`⌊√(N/2)⌋` elements. -/
theorem xc_knapsack (N : ℕ) (hN : 2 ≤ N) :
    ∃ (a : Fin N → ℝ) (b : ℝ), (∀ i, 0 < a i) ∧ 0 < b ∧
      xc (corPolytope (Fin (Nat.sqrt (N / 2)))) ≤ xc (knapsackPolytope a b) ∧
      xc (corPolytope (Fin (Nat.sqrt (N / 2)))) ≤ xc (unboundedKnapsack a b) := by
  set p := Nat.sqrt (N / 2) with hp
  have hp1 : 1 ≤ p := Nat.sqrt_pos.mpr (by omega)
  have hp2 : 2 * p ^ 2 ≤ N := by
    have h : p ^ 2 ≤ N / 2 := by
      rw [hp]
      exact Nat.sqrt_le' _
    omega
  have hcard : Fintype.card (KVar p) ≤ Fintype.card (Fin N) := by
    have h := card_kVar p
    have h1 : p ≤ p ^ 2 := by nlinarith
    rw [Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨a, b, ha, hb, h1, h2⟩ := xc_cor_le_knapsack p hp1
  have ha' : ∀ w, 0 < Function.extend f a 1 w := by
    intro w
    by_cases hw : ∃ v, f v = w
    · obtain ⟨v, rfl⟩ := hw
      rw [f.injective.extend_apply]
      exact ha v
    · rw [Function.extend_apply' _ _ _ hw]
      exact zero_lt_one
  have hext : ∀ v, Function.extend f a 1 (f v) = a v := fun v => f.injective.extend_apply _ _ _
  have hmono := xc_knapsack_mono f a (Function.extend f a 1) b hext fun w => (ha' w).le
  exact ⟨Function.extend f a 1, b, ha', hb, h1.trans hmono.1, h2.trans hmono.2⟩

/-- **Knapsack polytopes with large extension complexity**, in the form of the statements: every
natural number below `(3/2) ^ ⌊√(N/2)⌋` is below both extension complexities. -/
theorem xc_knapsack_lt (N : ℕ) (hN : 2 ≤ N) :
    ∃ (a : Fin N → ℝ) (b : ℝ), (∀ i, 0 < a i) ∧ 0 < b ∧
      ∀ k : ℕ, (k : ℝ) < (3 / 2) ^ Nat.sqrt (N / 2) →
        (k : ℕ∞) < xc (knapsackPolytope a b) ∧ (k : ℕ∞) < xc (unboundedKnapsack a b) := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := xc_knapsack N hN
  have hp1 : 1 ≤ Nat.sqrt (N / 2) := Nat.sqrt_pos.mpr (by omega)
  have hne : Nonempty (Fin (Nat.sqrt (N / 2))) := ⟨⟨0, hp1⟩⟩
  refine ⟨a, b, ha, hb, fun k hk => ?_⟩
  have h := (xc_corPolytope (α := Fin (Nat.sqrt (N / 2)))).1 k (by rwa [Fintype.card_fin])
  exact ⟨lt_of_lt_of_le h h1, lt_of_lt_of_le h h2⟩

end Proof

end Lemmata.KnapsackXC

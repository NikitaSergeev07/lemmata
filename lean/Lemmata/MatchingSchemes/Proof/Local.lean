module

public import Lemmata.MatchingSchemes.Proof.Weights
public import Lemmata.MatchingSchemes.Proof.Family
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# The local case, in abstract form

This file contains the analytic core of the lower bound of Braun and Pokutta for the matching
problem, with the matchings and the cuts replaced by arrays of nonnegative numbers.

The data are indexed by a seed `π`, a three-element set `s` of positions (the edges of the
matching `H`), and a parameter `t` (the matchings `m ⊇ h`):

* `α π s t` stands for `P[M = m | Π = π]` for the matching `m` given by `s` and `t`;
* `β π s` stands for `P[U = C(h) | Π = π]`, and `γ π` for `P[U = C | Π = π]`;
* `φ π` stands for `P[M = F | Π = π]`, and `ψ π a b` for `P[M = m' | Π = π]`, where `m'` arises
  from `F` by exchanging the two edges at the positions `a`, `b`.

The hypotheses are the identities these numbers satisfy because the seed comes from a
factorization of the slack matrix. A pair `(π, s)` is good if the numbers `α π s t` are within
a factor `1 ± δ` of their average and `β π s` is within a factor `1 ± δ` of the average of
`β π s` and `γ π`. The good pairs carry little mass, and every bad pair contributes to the
mutual information.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations

variable {P K R : Type*} [Fintype P] [DecidableEq P] [Fintype K] [Fintype R]

/-- The pair `(π, s)` is good for the matchings: the numbers `α π s t` are within a factor
`1 ± δ` of their average. -/
def MGood (α : K → Finset P → R → ℝ) (δ : ℝ) (π : K) (s : Finset P) : Prop :=
  ∀ t, (1 - δ) * ((∑ t', α π s t') / Fintype.card R) ≤ α π s t ∧
    α π s t ≤ (1 + δ) * ((∑ t', α π s t') / Fintype.card R)

/-- The pair `(π, s)` is good for the sets: `β π s` is within a factor `1 ± δ` of the average of
`β π s` and `γ π`. -/
def UGood (β : K → Finset P → ℝ) (γ : K → ℝ) (δ : ℝ) (π : K) (s : Finset P) : Prop :=
  (1 - δ) * ((β π s + γ π) / 2) ≤ β π s ∧ β π s ≤ (1 + δ) * ((β π s + γ π) / 2)

/-- The mass of the pair `(π, s)`: the average of `α π s t * β π s` over `t ∈ R₁`. -/
noncomputable def mass (R₁ : Finset R) (α : K → Finset P → R → ℝ) (β : K → Finset P → ℝ) (π : K)
    (s : Finset P) : ℝ :=
  (∑ t ∈ R₁, α π s t) * β π s / R₁.card

/-- The weights of the pairs when the coin shows `0`: the set is fixed and the matching is
free. -/
def weightZero (α : K → Finset P → R → ℝ) (β : K → Finset P → ℝ) (s : Finset P) :
    (R × Bool) × K → ℝ :=
  fun p => if p.1.2 then 0 else α p.2 s p.1.1 * β p.2 s

/-- The weights of the pairs when the coin shows `1`: the matching lies in `R₁` and the set is
one of two. -/
def weightOne [DecidableEq R] (R₁ : Finset R) (α : K → Finset P → R → ℝ) (β : K → Finset P → ℝ)
    (γ : K → ℝ) (s : Finset P) : (R × Bool) × K → ℝ :=
  fun p => if p.1.1 ∈ R₁ then α p.2 s p.1.1 * (if p.1.2 then γ p.2 else β p.2 s) else 0

section Ratios

variable {α : K → Finset P → R → ℝ} {β : K → Finset P → ℝ} {γ : K → ℝ} {δ : ℝ} {π : K}
  {s : Finset P}

omit [Fintype P] [DecidableEq P] [Fintype K] in
/-- In a good pair any two of the numbers `α π s t` differ by at most the factor
`(1 + δ) / (1 - δ)`. -/
theorem MGood.ratio (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : MGood α δ π s) (t t' : R) :
    (1 - δ) * α π s t' ≤ (1 + δ) * α π s t := by
  have h1 := (h t).1
  have h2 := (h t').2
  calc (1 - δ) * α π s t' ≤ (1 - δ) * ((1 + δ) * ((∑ t', α π s t') / Fintype.card R)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = (1 + δ) * ((1 - δ) * ((∑ t', α π s t') / Fintype.card R)) := by ring
    _ ≤ (1 + δ) * α π s t := mul_le_mul_of_nonneg_left h1 (by linarith)

omit [Fintype P] [DecidableEq P] [Fintype K] [Fintype R] in
/-- In a good pair `β π s` is at most `(1 + δ) / (1 - δ)` times `γ π`. -/
theorem UGood.ratio (h : UGood β γ δ π s) : (1 - δ) * β π s ≤ (1 + δ) * γ π := by
  have h2 := h.2
  linarith

omit [Fintype P] [DecidableEq P] [Fintype K] [Fintype R] in
/-- A bound on all products `α π s t * β π s` with `t ∈ R₁` is a bound on the mass. -/
theorem mass_le_of_forall {R₁ : Finset R} (hR₁ : R₁.Nonempty) {c d : ℝ}
    (h : ∀ t ∈ R₁, c * (α π s t * β π s) ≤ d) : c * mass R₁ α β π s ≤ d := by
  have hr : 0 < (R₁.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hR₁)
  have h1 : c * ((∑ t ∈ R₁, α π s t) * β π s) ≤ R₁.card * d := by
    rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ t ∈ R₁, c * (α π s t * β π s) ≤ ∑ _t ∈ R₁, d := Finset.sum_le_sum h
      _ = R₁.card * d := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold mass
  rw [← mul_div_assoc, div_le_iff₀ hr]
  linarith

end Ratios

section Good

variable (R₁ : Finset R) (tstar : R) (α : K → Finset P → R → ℝ) (β : K → Finset P → ℝ)
  (γ φ : K → ℝ) (ψ : K → P → P → ℝ) (κ ε δ : ℝ)

omit [Fintype P] [DecidableEq P] [Fintype K] in
/-- **Good pairs of the first kind.** In a good pair the mass is bounded by `φ π * γ π`. -/
theorem mass_le_first (hβ : ∀ π s, 0 ≤ β π s) (hφ : ∀ π, 0 ≤ φ π)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR₁ : R₁.Nonempty) {π : K} {s : Finset P}
    (h1 : α π s tstar = φ π) (hM : MGood α δ π s) (hU : UGood β γ δ π s) :
    (1 - δ) ^ 2 * mass R₁ α β π s ≤ (1 + δ) ^ 2 * (φ π * γ π) := by
  refine mass_le_of_forall hR₁ fun t _ => ?_
  have e1 := hM.ratio hδ0 hδ1 tstar t
  rw [h1] at e1
  have e2 := hU.ratio
  have e3 := mul_le_mul e1 e2 (mul_nonneg (by linarith) (hβ π s))
    (mul_nonneg (by linarith) (hφ π))
  calc (1 - δ) ^ 2 * (α π s t * β π s) = (1 - δ) * α π s t * ((1 - δ) * β π s) := by ring
    _ ≤ (1 + δ) * φ π * ((1 + δ) * γ π) := e3
    _ = (1 + δ) ^ 2 * (φ π * γ π) := by ring

omit [Fintype P] [DecidableEq P] [Fintype K] in
/-- **Good pairs of the second kind.** If `(π, s)` and `(π, s')` are good and `ψ π a b` is one
of the numbers `α π s' t`, the mass of `(π, s)` is bounded by `ψ π a b * β π s`. -/
theorem mass_le_second (hβ : ∀ π s, 0 ≤ β π s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hR₁ : R₁.Nonempty) {π : K} {s s' : Finset P} {a b : P} {t₀ : R}
    (h1 : α π s tstar = φ π) (h1' : α π s' tstar = φ π) (h2 : α π s' t₀ = ψ π a b)
    (hM : MGood α δ π s) (hM' : MGood α δ π s') :
    (1 - δ) ^ 2 * mass R₁ α β π s ≤ (1 + δ) ^ 2 * (ψ π a b * β π s) := by
  refine mass_le_of_forall hR₁ fun t _ => ?_
  have e1 := hM.ratio hδ0 hδ1 tstar t
  rw [h1] at e1
  have e2 := hM'.ratio hδ0 hδ1 t₀ tstar
  rw [h1', h2] at e2
  have e3 : (1 - δ) ^ 2 * α π s t ≤ (1 + δ) ^ 2 * ψ π a b := by
    calc (1 - δ) ^ 2 * α π s t = (1 - δ) * ((1 - δ) * α π s t) := by ring
      _ ≤ (1 - δ) * ((1 + δ) * φ π) := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ = (1 + δ) * ((1 - δ) * φ π) := by ring
      _ ≤ (1 + δ) * ((1 + δ) * ψ π a b) := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (1 + δ) ^ 2 * ψ π a b := by ring
  calc (1 - δ) ^ 2 * (α π s t * β π s) = (1 - δ) ^ 2 * α π s t * β π s := by ring
    _ ≤ (1 + δ) ^ 2 * ψ π a b * β π s := mul_le_mul_of_nonneg_right e3 (hβ π s)
    _ = (1 + δ) ^ 2 * (ψ π a b * β π s) := by ring

omit [Fintype K] in
open Classical in
/-- **The good pairs of one seed.** For a fixed seed, the total mass of the good pairs is
bounded by `k - 2` times `φ π * γ π` plus the sum of the numbers `ψ π a b * β π s` over the
two-element subsets `{a, b}` of all `s`. -/
theorem good_mass_le (hβ : ∀ π s, 0 ≤ β π s) (hγ : ∀ π, 0 ≤ γ π)
    (hφ : ∀ π, 0 ≤ φ π) (hψ : ∀ π a b, 0 ≤ ψ π a b) (hsym : ∀ π a b, ψ π a b = ψ π b a)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR₁ : R₁.Nonempty) (hk : 6 ≤ Fintype.card P)
    (h1 : ∀ π s, s.card = 3 → α π s tstar = φ π)
    (h2 : ∀ a b s', s'.card = 3 → a ≠ b → a ∉ s' → b ∉ s' → ∃ t, ∀ π, α π s' t = ψ π a b)
    (π : K) :
    (1 - δ) ^ 2 * ∑ s ∈ (powersetCard 3 (univ : Finset P)).filter
        (fun s => MGood α δ π s ∧ UGood β γ δ π s), mass R₁ α β π s ≤
      (1 + δ) ^ 2 * ((Fintype.card P - 2 : ℝ) * (φ π * γ π) +
        ∑ s ∈ powersetCard 3 (univ : Finset P),
          1 / 2 * ∑ p ∈ s.offDiag, ψ π p.1 p.2 * β π s) := by
  set G := (powersetCard 3 (univ : Finset P)).filter
    (fun s => MGood α δ π s ∧ UGood β γ δ π s) with hG
  have hG3 : ∀ s ∈ G, s.card = 3 := fun s hs =>
    (mem_powersetCard.mp (mem_filter.mp hs).1).2
  set G₁ := G.filter (fun s => ∀ s' ∈ G, s' ≠ s → 2 ≤ (s ∩ s').card) with hG₁
  have hcard : (G₁.card : ℝ) ≤ (Fintype.card P : ℝ) - 2 := by
    have h := card_le_of_two_intersecting hk G₁ (fun s hs => hG3 s (mem_filter.mp hs).1)
      (fun s hs s' hs' hne => (mem_filter.mp hs).2 s' (mem_filter.mp hs').1 hne)
    have h' : (G₁.card : ℝ) ≤ ((Fintype.card P - 2 : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at h'
  have hoff : ∀ s : Finset P, 0 ≤ 1 / 2 * ∑ p ∈ s.offDiag, ψ π p.1 p.2 * β π s := fun s =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (hψ π _ _) (hβ π s))
  -- the first kind
  have hfirst : ∑ s ∈ G₁, (1 - δ) ^ 2 * mass R₁ α β π s ≤
      (1 + δ) ^ 2 * ((Fintype.card P - 2 : ℝ) * (φ π * γ π)) := by
    calc ∑ s ∈ G₁, (1 - δ) ^ 2 * mass R₁ α β π s
        ≤ ∑ _s ∈ G₁, (1 + δ) ^ 2 * (φ π * γ π) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsG := (mem_filter.mp hs).1
          have hgood := (mem_filter.mp hsG).2
          exact mass_le_first R₁ tstar α β γ φ δ hβ hφ hδ0 hδ1 hR₁ (h1 π s (hG3 s hsG))
            hgood.1 hgood.2
      _ = G₁.card * ((1 + δ) ^ 2 * (φ π * γ π)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card P : ℝ) - 2) * ((1 + δ) ^ 2 * (φ π * γ π)) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (sq_nonneg _) (mul_nonneg (hφ π) (hγ π)))
      _ = _ := by ring
  -- the second kind
  have hsecond : ∑ s ∈ G.filter (fun s => ¬∀ s' ∈ G, s' ≠ s → 2 ≤ (s ∩ s').card),
      (1 - δ) ^ 2 * mass R₁ α β π s ≤
      (1 + δ) ^ 2 * ∑ s ∈ powersetCard 3 (univ : Finset P),
        1 / 2 * ∑ p ∈ s.offDiag, ψ π p.1 p.2 * β π s := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun s hs => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        ((filter_subset _ _).trans (filter_subset _ _)) fun s _ _ =>
          mul_nonneg (sq_nonneg _) (hoff s))
    have hsG := (mem_filter.mp hs).1
    have hgood := (mem_filter.mp hsG).2
    have hn := (mem_filter.mp hs).2
    push Not at hn
    obtain ⟨s', hs'G, hne, hlt⟩ := hn
    have hgood' := (mem_filter.mp hs'G).2
    have hd : 1 < (s \ s').card := by
      have e := card_sdiff_add_card_inter s s'
      have := hG3 s hsG
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hd
    rw [mem_sdiff] at ha hb
    obtain ⟨t₀, ht₀⟩ := h2 a b s' (hG3 s' hs'G) hab ha.2 hb.2
    have h5 := mass_le_second R₁ tstar α β φ ψ δ hβ hδ0 hδ1 hR₁ (h1 π s (hG3 s hsG))
      (h1 π s' (hG3 s' hs'G)) (ht₀ π) hgood.1 hgood'.1
    refine le_trans h5 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hpair : ({(a, b), (b, a)} : Finset (P × P)) ⊆ s.offDiag := by
      intro p hp
      rw [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_offDiag.mpr ⟨ha.1, hb.1, hab⟩
      · exact mem_offDiag.mpr ⟨hb.1, ha.1, Ne.symm hab⟩
    have hne' : (a, b) ≠ (b, a) := fun h => hab (Prod.ext_iff.mp h).1
    have h6 := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun p : P × P => ψ π p.1 p.2 * β π s)
      fun p _ _ => mul_nonneg (hψ π _ _) (hβ π s)
    rw [Finset.sum_pair hne'] at h6
    have h7 : ψ π b a = ψ π a b := hsym π b a
    simp only [h7] at h6
    linarith
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not G
    (fun s => ∀ s' ∈ G, s' ≠ s → 2 ≤ (s ∩ s').card), mul_add]
  exact add_le_add hfirst hsecond

end Good

section Bad

variable (R₁ : Finset R) (tstar : R) (α : K → Finset P → R → ℝ) (β : K → Finset P → ℝ)
  (γ φ : K → ℝ) (ψ : K → P → P → ℝ) (κ ε δ θ : ℝ)

omit [Fintype P] [DecidableEq P] [Fintype R] in
/-- The total mass of the pairs with a fixed `s`. -/
theorem sum_mass (hR₁ : R₁.Nonempty) (s : Finset P) {lam : ℝ}
    (h3 : ∀ t ∈ R₁, ∑ π, α π s t * β π s = lam) : ∑ π, mass R₁ α β π s = lam := by
  have hr : (R₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hR₁).ne'
  have e : ∑ π, (∑ t ∈ R₁, α π s t) * β π s = R₁.card * lam := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
  unfold mass
  rw [← Finset.sum_div, e]
  field_simp

omit [Fintype P] [DecidableEq P] [Fintype K] [Fintype R] in
/-- The mass is nonnegative. -/
theorem mass_nonneg (hα : ∀ π s t, 0 ≤ α π s t) (hβ : ∀ π s, 0 ≤ β π s) (π : K)
    (s : Finset P) : 0 ≤ mass R₁ α β π s :=
  div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => hα _ _ _) (hβ _ _)) (Nat.cast_nonneg _)

open Classical in
/-- **The bad pairs carry mass.** If `δ` is small enough, the bad pairs have at least the
fraction `θ / (2 + ε)` of the total mass. -/
theorem bad_mass_ge (hβ : ∀ π s, 0 ≤ β π s) (hγ : ∀ π, 0 ≤ γ π)
    (hφ : ∀ π, 0 ≤ φ π) (hψ : ∀ π a b, 0 ≤ ψ π a b) (hsym : ∀ π a b, ψ π a b = ψ π b a)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hR₁ : R₁.Nonempty) (hk : 6 ≤ Fintype.card P)
    (h1 : ∀ π s, s.card = 3 → α π s tstar = φ π)
    (h2 : ∀ a b s', s'.card = 3 → a ≠ b → a ∉ s' → b ∉ s' → ∃ t, ∀ π, α π s' t = ψ π a b)
    (h3 : ∀ s t, s.card = 3 → t ∈ R₁ → ∑ π, α π s t * β π s = κ * (2 + ε))
    (h5 : ∑ π, φ π * γ π = κ * (Fintype.card P - 1 + ε))
    (h6 : ∀ a b s, s.card = 3 → a ∈ s → b ∈ s → a ≠ b → ∑ π, ψ π a b * β π s = κ * ε)
    (hkey : (1 + δ) ^ 2 * ((Fintype.card P - 2 : ℝ) * (Fintype.card P - 1 + ε) +
        3 * ε * (Fintype.card P).choose 3) ≤
      (1 - δ) ^ 2 * ((2 + ε - θ) * (Fintype.card P).choose 3)) :
    κ * θ * (Fintype.card P).choose 3 ≤
      ∑ s ∈ powersetCard 3 (univ : Finset P),
        ∑ π ∈ univ.filter (fun π => ¬(MGood α δ π s ∧ UGood β γ δ π s)), mass R₁ α β π s := by
  set S := powersetCard 3 (univ : Finset P) with hS
  have hScard : (S.card : ℝ) = (Fintype.card P).choose 3 := by
    rw [hS, card_powersetCard, card_univ]
  have hS3 : ∀ s ∈ S, s.card = 3 := fun s hs => (mem_powersetCard.mp hs).2
  -- the total mass
  have htot : ∑ s ∈ S, ∑ π, mass R₁ α β π s = (Fintype.card P).choose 3 * (κ * (2 + ε)) := by
    rw [Finset.sum_congr rfl fun s hs => sum_mass R₁ α β hR₁ s fun t ht => h3 s t (hS3 s hs) ht,
      Finset.sum_const, nsmul_eq_mul, hScard]
  -- the good part
  have hgood : (1 - δ) ^ 2 * ∑ s ∈ S,
      ∑ π ∈ univ.filter (fun π => MGood α δ π s ∧ UGood β γ δ π s), mass R₁ α β π s ≤
      (1 + δ) ^ 2 * (κ * ((Fintype.card P - 2 : ℝ) * (Fintype.card P - 1 + ε) +
        3 * ε * (Fintype.card P).choose 3)) := by
    have e1 : ∑ s ∈ S, ∑ π ∈ univ.filter (fun π => MGood α δ π s ∧ UGood β γ δ π s),
        mass R₁ α β π s =
        ∑ π, ∑ s ∈ S.filter (fun s => MGood α δ π s ∧ UGood β γ δ π s), mass R₁ α β π s := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [e1, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun π _ =>
      good_mass_le R₁ tstar α β γ φ ψ δ hβ hγ hφ hψ hsym hδ0 hδ1.le hR₁ hk h1 h2 π) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h5]
    have e2 : ∑ π, ∑ s ∈ S, 1 / 2 * ∑ p ∈ s.offDiag, ψ π p.1 p.2 * β π s =
        ∑ s ∈ S, 3 * (κ * ε) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have e3 : ∀ p ∈ s.offDiag, ∑ π, ψ π p.1 p.2 * β π s = κ * ε := fun p hp => by
        obtain ⟨hp1, hp2, hp3⟩ := mem_offDiag.mp hp
        exact h6 p.1 p.2 s (hS3 s hs) hp1 hp2 hp3
      rw [Finset.sum_congr rfl e3, Finset.sum_const, offDiag_card, hS3 s hs, nsmul_eq_mul]
      norm_num
      ring
    rw [e2, Finset.sum_const, nsmul_eq_mul, hScard]
    refine le_of_eq ?_
    ring
  -- the bad part is the rest
  have hsplit : ∑ s ∈ S, ∑ π, mass R₁ α β π s =
      ∑ s ∈ S, ∑ π ∈ univ.filter (fun π => MGood α δ π s ∧ UGood β γ δ π s),
        mass R₁ α β π s +
      ∑ s ∈ S, ∑ π ∈ univ.filter (fun π => ¬(MGood α δ π s ∧ UGood β γ δ π s)),
        mass R₁ α β π s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hd : 0 < (1 - δ) ^ 2 := pow_pos (by linarith) 2
  have h7 := mul_le_mul_of_nonneg_left hkey hκ
  rw [htot] at hsplit
  have h8 : (1 - δ) ^ 2 * (κ * θ * (Fintype.card P).choose 3) ≤ (1 - δ) ^ 2 *
      ∑ s ∈ S, ∑ π ∈ univ.filter (fun π => ¬(MGood α δ π s ∧ UGood β γ δ π s)),
        mass R₁ α β π s := by
    nlinarith
  exact le_of_mul_le_mul_left h8 hd

end Bad

section Information

variable (R₁ : Finset R) (tstar : R) (α : K → Finset P → R → ℝ) (β : K → Finset P → ℝ)
  (γ φ : K → ℝ) (ψ : K → P → P → ℝ) (κ ε δ θ : ℝ)

omit [Fintype P] [DecidableEq P] in
open Classical in
/-- **Bad pairs for the matchings carry information.** When the coin shows `0`, the mutual
information of the matching and the seed is at least a multiple of the mass of the pairs that
are bad for the matchings. -/
theorem weightInfo_zero_ge (hα : ∀ π s t, 0 ≤ α π s t) (hβ : ∀ π s, 0 ≤ β π s) {lam : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR₁ : R₁.Nonempty) (s : Finset P)
    (h3 : ∀ t, ∑ π, α π s t * β π s = lam) :
    δ ^ 2 * R₁.card / (9 * Fintype.card R * lam) *
        ∑ π ∈ univ.filter (fun π => ¬MGood α δ π s), mass R₁ α β π s ≤
      Fintype.card R * weightInfo (weightZero α β s) := by
  obtain ⟨t₁, ht₁⟩ := hR₁
  have : Nonempty R := ⟨t₁⟩
  have hR : 0 < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr₁ : 0 < (R₁.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨t₁, ht₁⟩)
  have hw0 : ∀ p, 0 ≤ weightZero α β s p := fun p => by
    unfold weightZero
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hα _ _ _) (hβ _ _)
  have hrow : ∀ t, ∑ π, weightZero α β s ((t, false), π) = lam := fun t => by
    simpa [weightZero] using h3 t
  have hcol : ∀ π, ∑ a, weightZero α β s (a, π) = (∑ t, α π s t) * β π s := fun π => by
    simp [weightZero, Fintype.sum_prod_type, Finset.sum_mul]
  have htot : ∑ p, weightZero α β s p = Fintype.card R * lam := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [hcol, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ => h3 t, Finset.sum_const, card_univ,
      nsmul_eq_mul]
  have hsum0 : ∀ π, 0 ≤ ∑ t, α π s t := fun π => Finset.sum_nonneg fun _ _ => hα _ _ _
  -- a matching at which the deviation occurs
  have hex : ∀ π, ¬MGood α δ π s → ∃ t, δ * ((∑ t', α π s t') / Fintype.card R) ≤
      |α π s t - (∑ t', α π s t') / Fintype.card R| := by
    intro π h
    unfold MGood at h
    push Not at h
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    have havg : 0 ≤ (∑ t', α π s t') / Fintype.card R := div_nonneg (hsum0 π) hR.le
    by_cases h1 : (1 - δ) * ((∑ t', α π s t') / Fintype.card R) ≤ α π s t
    · have h2 := ht h1
      rw [abs_of_nonneg (by nlinarith)]
      linarith
    · push Not at h1
      rw [abs_of_nonpos (by nlinarith)]
      linarith
  choose! tw htw using hex
  have hmain := weightInfo_ge_of_deviation (weightZero α β s) hw0
    (by rw [htot]; exact mul_pos hR hlam) hδ0 hδ1 (univ.filter fun π => ¬MGood α δ π s)
    (fun π => (tw π, false)) (by
      intro π hπ
      have hbad := (mem_filter.mp hπ).2
      rw [hrow, hcol, htot]
      have e : lam * ((∑ t, α π s t) * β π s) / (Fintype.card R * lam) =
          (∑ t, α π s t) / Fintype.card R * β π s := by
        field_simp
      have e2 : weightZero α β s ((tw π, false), π) = α π s (tw π) * β π s := by
        simp [weightZero]
      rw [e, e2, ← sub_mul, abs_mul, abs_of_nonneg (hβ π s), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (htw π hbad) (hβ π s))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain hR.le)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  rw [hrow, hcol, htot]
  have hle : (∑ t ∈ R₁, α π s t) * β π s ≤ (∑ t, α π s t) * β π s :=
    mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun t _ _ => hα _ _ _) (hβ π s)
  unfold mass
  have e3 : δ ^ 2 * R₁.card / (9 * Fintype.card R * lam) *
      ((∑ t ∈ R₁, α π s t) * β π s / R₁.card) =
      δ ^ 2 / (9 * Fintype.card R * lam) * ((∑ t ∈ R₁, α π s t) * β π s) := by
    field_simp
  have e4 : (Fintype.card R : ℝ) * (δ ^ 2 / 9 *
      (lam * ((∑ t, α π s t) * β π s) / (Fintype.card R * lam) ^ 2)) =
      δ ^ 2 / (9 * Fintype.card R * lam) * ((∑ t, α π s t) * β π s) := by
    field_simp
  rw [e3, e4]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

variable [DecidableEq R]

omit [Fintype P] [DecidableEq P] in
open Classical in
/-- **Bad pairs for the sets carry information.** When the coin shows `1`, the mutual
information of the pair and the seed is at least a multiple of the mass of the pairs that are
bad for the sets. -/
theorem weightInfo_one_ge (hα : ∀ π s t, 0 ≤ α π s t) (hβ : ∀ π s, 0 ≤ β π s)
    (hγ : ∀ π, 0 ≤ γ π) {lam : ℝ} (hlam : 0 < lam) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hR₁ : R₁.Nonempty) (s : Finset P) (h3 : ∀ t ∈ R₁, ∑ π, α π s t * β π s = lam)
    (h4 : ∀ t ∈ R₁, ∑ π, α π s t * γ π = lam) :
    δ ^ 2 * R₁.card / (18 * lam) *
        ∑ π ∈ univ.filter (fun π => ¬UGood β γ δ π s), mass R₁ α β π s ≤
      2 * R₁.card * weightInfo (weightOne R₁ α β γ s) := by
  have hr₁ : 0 < (R₁.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hR₁)
  have hw0 : ∀ p, 0 ≤ weightOne R₁ α β γ s p := fun p => by
    unfold weightOne
    split_ifs
    · exact mul_nonneg (hα _ _ _) (hγ _)
    · exact mul_nonneg (hα _ _ _) (hβ _ _)
    · exact le_rfl
  have hA0 : ∀ π, 0 ≤ ∑ t ∈ R₁, α π s t := fun π => Finset.sum_nonneg fun _ _ => hα _ _ _
  have hsumβ : ∑ π, (∑ t ∈ R₁, α π s t) * β π s = R₁.card * lam := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
  have hsumγ : ∑ π, (∑ t ∈ R₁, α π s t) * γ π = R₁.card * lam := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul]
  -- the weights of the set alone
  set w' : Bool × K → ℝ := fun p =>
    ∑ a : R × Bool, if Prod.snd a = p.1 then weightOne R₁ α β γ s (a, p.2) else 0 with hw'
  have hval : ∀ y π, w' (y, π) = (∑ t ∈ R₁, α π s t) * (if y then γ π else β π s) := by
    intro y π
    have e : ∀ c : ℝ, ∑ t, (if t ∈ R₁ then α π s t * c else 0) = (∑ t ∈ R₁, α π s t) * c := by
      intro c
      rw [Finset.sum_ite_mem, univ_inter, Finset.sum_mul]
    cases y
    · simpa [hw', weightOne, Fintype.sum_prod_type] using e (β π s)
    · simpa [hw', weightOne, Fintype.sum_prod_type] using e (γ π)
  have hmap := weightInfo_map_le (weightOne R₁ α β γ s) hw0 ?_ (Prod.snd : R × Bool → Bool)
  swap
  · have e : ∑ p, weightOne R₁ α β γ s p = ∑ p, w' p := by
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [hw']
      simp only
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun a _ => ?_).symm
      simp
    rw [e, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hval, Bool.false_eq_true, ↓reduceIte]
    rw [hsumβ, hsumγ]
    positivity
  have hrow : ∑ π, w' (false, π) = R₁.card * lam := by
    simp only [hval, Bool.false_eq_true, ↓reduceIte]
    exact hsumβ
  have hcol : ∀ π, ∑ y, w' (y, π) =
      (∑ t ∈ R₁, α π s t) * γ π + (∑ t ∈ R₁, α π s t) * β π s := fun π => by
    simp [hval]
  have htot : ∑ p, w' p = 2 * (R₁.card * lam) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hval, Bool.false_eq_true, ↓reduceIte]
    rw [hsumβ, hsumγ]
    ring
  have hw'0 : ∀ p, 0 ≤ w' p := by
    rintro ⟨y, π⟩
    rw [hval]
    refine mul_nonneg (hA0 π) ?_
    split_ifs
    · exact hγ π
    · exact hβ π s
  have hmain := weightInfo_ge_of_deviation w' hw'0
    (by rw [htot]; positivity) hδ0 hδ1 (univ.filter fun π => ¬UGood β γ δ π s)
    (fun _ => false) (by
      intro π hπ
      have hbad := (mem_filter.mp hπ).2
      rw [hrow, hcol, htot]
      have e : (R₁.card : ℝ) * lam * ((∑ t ∈ R₁, α π s t) * γ π + (∑ t ∈ R₁, α π s t) * β π s) /
          (2 * (R₁.card * lam)) = (∑ t ∈ R₁, α π s t) * ((β π s + γ π) / 2) := by
        field_simp
        ring
      have e2 : w' (false, π) = (∑ t ∈ R₁, α π s t) * β π s := by
        rw [hval]
        simp
      rw [e, e2, ← mul_sub, abs_mul, abs_of_nonneg (hA0 π), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hA0 π)
      unfold UGood at hbad
      push Not at hbad
      have hbg : 0 ≤ (β π s + γ π) / 2 := by
        have := hβ π s
        have := hγ π
        linarith
      by_cases h1 : (1 - δ) * ((β π s + γ π) / 2) ≤ β π s
      · have h2 := hbad h1
        rw [abs_of_nonneg (by nlinarith)]
        linarith
      · push Not at h1
        rw [abs_of_nonpos (by nlinarith)]
        linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmain.trans hmap) (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  rw [hrow, hcol, htot]
  unfold mass
  have e3 : δ ^ 2 * R₁.card / (18 * lam) * ((∑ t ∈ R₁, α π s t) * β π s / R₁.card) =
      δ ^ 2 / (18 * lam) * ((∑ t ∈ R₁, α π s t) * β π s) := by
    field_simp
  have e4 : 2 * (R₁.card : ℝ) * (δ ^ 2 / 9 * ((R₁.card : ℝ) * lam *
      ((∑ t ∈ R₁, α π s t) * γ π + (∑ t ∈ R₁, α π s t) * β π s) /
        (2 * (R₁.card * lam)) ^ 2)) =
      δ ^ 2 / (18 * lam) * ((∑ t ∈ R₁, α π s t) * γ π + (∑ t ∈ R₁, α π s t) * β π s) := by
    field_simp
    ring
  rw [e3, e4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_nonneg (hA0 π) (hγ π)
  linarith

open Classical in
/-- **The local case.** Under the identities satisfied by the conditional probabilities of a
seed, the mutual information between the pair and the seed, summed over the three-element
sets `s` with the weights of the two values of the coin, is at least a positive multiple of the
number of these sets. -/
theorem local_bound (hα : ∀ π s t, 0 ≤ α π s t) (hβ : ∀ π s, 0 ≤ β π s) (hγ : ∀ π, 0 ≤ γ π)
    (hφ : ∀ π, 0 ≤ φ π) (hψ : ∀ π a b, 0 ≤ ψ π a b) (hsym : ∀ π a b, ψ π a b = ψ π b a)
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR₁ : R₁.Nonempty)
    (hk : 6 ≤ Fintype.card P)
    (h1 : ∀ π s, s.card = 3 → α π s tstar = φ π)
    (h2 : ∀ a b s', s'.card = 3 → a ≠ b → a ∉ s' → b ∉ s' → ∃ t, ∀ π, α π s' t = ψ π a b)
    (h3 : ∀ s t, s.card = 3 → ∑ π, α π s t * β π s = κ * (2 + ε))
    (h4 : ∀ s t, s.card = 3 → t ∈ R₁ → ∑ π, α π s t * γ π = κ * (2 + ε))
    (h5 : ∑ π, φ π * γ π = κ * (Fintype.card P - 1 + ε))
    (h6 : ∀ a b s, s.card = 3 → a ∈ s → b ∈ s → a ≠ b → ∑ π, ψ π a b * β π s = κ * ε)
    (hkey : (1 + δ) ^ 2 * ((Fintype.card P - 2 : ℝ) * (Fintype.card P - 1 + ε) +
        3 * ε * (Fintype.card P).choose 3) ≤
      (1 - δ) ^ 2 * ((2 + ε - θ) * (Fintype.card P).choose 3)) :
    δ ^ 2 * R₁.card * θ / (18 * Fintype.card R * (2 + ε)) * (Fintype.card P).choose 3 ≤
      ∑ s ∈ powersetCard 3 (univ : Finset P),
        (Fintype.card R * weightInfo (weightZero α β s) +
          2 * R₁.card * weightInfo (weightOne R₁ α β γ s)) := by
  obtain ⟨t₁, ht₁⟩ := hR₁
  have hR₁ : R₁.Nonempty := ⟨t₁, ht₁⟩
  have : Nonempty R := ⟨t₁⟩
  have hR : 1 ≤ (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  have hr₁ : 0 < (R₁.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hR₁)
  have hlam : 0 < κ * (2 + ε) := mul_pos hκ (by linarith)
  have hbad := bad_mass_ge R₁ tstar α β γ φ ψ κ ε δ θ hβ hγ hφ hψ hsym hκ.le hδ0.le hδ1 hR₁
    hk h1 h2 (fun s t hs _ => h3 s t hs) h5 h6 hkey
  set c := δ ^ 2 * R₁.card / (18 * Fintype.card R * (κ * (2 + ε))) with hc
  have hc0 : 0 ≤ c := by positivity
  have hstep : ∀ s ∈ powersetCard 3 (univ : Finset P),
      c * ∑ π ∈ univ.filter (fun π => ¬(MGood α δ π s ∧ UGood β γ δ π s)), mass R₁ α β π s ≤
        Fintype.card R * weightInfo (weightZero α β s) +
          2 * R₁.card * weightInfo (weightOne R₁ α β γ s) := by
    intro s hs
    have hs3 := (mem_powersetCard.mp hs).2
    have e0 := weightInfo_zero_ge R₁ α β δ hα hβ hlam hδ0.le hδ1.le hR₁ s (fun t => h3 s t hs3)
    have e1 := weightInfo_one_ge R₁ α β γ δ hα hβ hγ hlam hδ0.le hδ1.le hR₁ s
      (fun t _ => h3 s t hs3) (fun t ht => h4 s t hs3 ht)
    have hm0 : ∀ (B : Finset K), 0 ≤ ∑ π ∈ B, mass R₁ α β π s := fun B =>
      Finset.sum_nonneg fun π _ => mass_nonneg R₁ α β hα hβ π s
    have hsplit : ∑ π ∈ univ.filter (fun π => ¬(MGood α δ π s ∧ UGood β γ δ π s)),
        mass R₁ α β π s ≤
        ∑ π ∈ univ.filter (fun π => ¬MGood α δ π s), mass R₁ α β π s +
          ∑ π ∈ univ.filter (fun π => ¬UGood β γ δ π s), mass R₁ α β π s := by
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun π _ => ?_
      have hm := mass_nonneg R₁ α β hα hβ π s
      by_cases hM : MGood α δ π s <;> by_cases hU : UGood β γ δ π s <;> simp [hM, hU, hm]
    have hc1 : c ≤ δ ^ 2 * R₁.card / (9 * Fintype.card R * (κ * (2 + ε))) := by
      rw [hc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hc2 : c ≤ δ ^ 2 * R₁.card / (18 * (κ * (2 + ε))) := by
      rw [hc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    calc c * ∑ π ∈ univ.filter (fun π => ¬(MGood α δ π s ∧ UGood β γ δ π s)), mass R₁ α β π s
        ≤ c * (∑ π ∈ univ.filter (fun π => ¬MGood α δ π s), mass R₁ α β π s +
          ∑ π ∈ univ.filter (fun π => ¬UGood β γ δ π s), mass R₁ α β π s) :=
          mul_le_mul_of_nonneg_left hsplit hc0
      _ = c * ∑ π ∈ univ.filter (fun π => ¬MGood α δ π s), mass R₁ α β π s +
          c * ∑ π ∈ univ.filter (fun π => ¬UGood β γ δ π s), mass R₁ α β π s := by ring
      _ ≤ _ := add_le_add
          ((mul_le_mul_of_nonneg_right hc1 (hm0 _)).trans e0)
          ((mul_le_mul_of_nonneg_right hc2 (hm0 _)).trans e1)
  refine le_trans ?_ (Finset.sum_le_sum hstep)
  rw [← Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hbad hc0)
  rw [hc]
  field_simp

end Information

end Lemmata.MatchingSchemes

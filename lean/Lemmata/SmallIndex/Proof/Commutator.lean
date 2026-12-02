module

public import Lemmata.SmallIndex.Defs

@[expose] public section

/-!
# The commutator of two permutations whose supports meet in one point

If exactly one point is moved by both `x` and `y`, then the commutator `x⁻¹ y⁻¹ x y` is a
three-cycle. This is the step behind Bochert's bound.
-/

namespace Lemmata.SmallIndex.Proof

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two permutations that both move `δ` and move no other point in common have a commutator
that is a three-cycle. -/
theorem isThreeCycle_commutator {x y : Perm α} {δ : α}
    (h : ∀ z, x z ≠ z → y z ≠ z → z = δ) (hx : x δ ≠ δ) (hy : y δ ≠ δ) :
    (x⁻¹ * y⁻¹ * x * y).IsThreeCycle := by
  have fx : ∀ z, z ≠ δ → y z ≠ z → x z = z := fun z hz hyz => by
    by_contra hxz
    exact hz (h z hxz hyz)
  have fy : ∀ z, z ≠ δ → x z ≠ z → y z = z := fun z hz hxz => by
    by_contra hyz
    exact hz (h z hxz hyz)
  have inv_self : ∀ (f : Perm α) (z : α), f⁻¹ (f z) = z := fun f z => by simp
  have fx' : ∀ z, x z = z → x⁻¹ z = z := fun z hz => by
    rw [Perm.inv_eq_iff_eq, hz]
  have fy' : ∀ z, y z = z → y⁻¹ z = z := fun z hz => by
    rw [Perm.inv_eq_iff_eq, hz]
  set u := x⁻¹ δ with hu
  set p := y⁻¹ δ with hp
  have hxu : x u = δ := by simp [hu]
  have huδ : u ≠ δ := fun h' => hx (by rw [← h', hxu, h'])
  set c := x⁻¹ * y⁻¹ * x * y with hc
  have hcδ : c δ = u := by
    have h2 : y (y δ) ≠ y δ := fun h' => hy (y.injective h')
    have h3 : x (y δ) = y δ := fx (y δ) hy h2
    simp only [hc, Perm.mul_apply, h3, inv_self, hu]
  have hne : c ≠ 1 := fun h' => by
    rw [h', Perm.one_apply] at hcδ
    exact huδ hcδ.symm
  have hfix : ∀ z, z ≠ δ → z ≠ u → z ≠ p → c z = z := by
    intro z hzδ hzu hzp
    simp only [hc, Perm.mul_apply]
    by_cases hyz : y z = z
    · rw [hyz]
      by_cases hxz : x z = z
      · rw [hxz, fy' z hyz, fx' z hxz]
      · have h1 : x (x z) ≠ x z := fun h' => hxz (x.injective h')
        have h2 : x z ≠ δ := fun h' => hzu (by rw [hu, ← h', inv_self])
        rw [fy' (x z) (fy (x z) h2 h1), inv_self]
    · have h1 : y (y z) ≠ y z := fun h' => hyz (y.injective h')
      have h2 : y z ≠ δ := fun h' => hzp (by rw [hp, ← h', inv_self])
      rw [fx (y z) h2 h1, inv_self, fx' z (fx z hzδ hyz)]
  have hsupp : c.support ⊆ {δ, u, p} := by
    intro z hz
    rw [Perm.mem_support] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    push Not at hcon
    exact hz (hfix z hcon.1 hcon.2.1 hcon.2.2)
  have hcard : c.support.card ≤ 3 := (Finset.card_le_card hsupp).trans Finset.card_le_three
  have hsign : Perm.sign c = 1 := by
    have h1 : ∀ f : Perm α, Perm.sign f * Perm.sign f = 1 := fun f => by
      rcases Int.units_eq_one_or (Perm.sign f) with h' | h' <;> rw [h'] <;> decide
    rw [hc, map_mul, map_mul, map_mul, Perm.sign_inv, Perm.sign_inv]
    calc Perm.sign x * Perm.sign y * Perm.sign x * Perm.sign y
        = (Perm.sign x * Perm.sign x) * (Perm.sign y * Perm.sign y) := by
          simp only [mul_comm, mul_left_comm]
      _ = 1 := by rw [h1, h1, mul_one]
  rw [← card_support_eq_three_iff]
  have h2 : c.support.card ≠ 2 := fun h' => by
    have := Perm.card_support_eq_two.mp h'
    rw [this.sign_eq] at hsign
    exact absurd hsign (by decide)
  have h1 : c.support.card ≠ 1 := Perm.card_support_ne_one c
  have h0 : c.support.card ≠ 0 := fun h' => hne (by
    rwa [Finset.card_eq_zero, Perm.support_eq_empty_iff] at h')
  omega

end Lemmata.SmallIndex.Proof

module

public import Lemmata.MatchingSymmetricSDP.Proof.Substitution
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
# The matching problem has no small symmetric SDP

A small symmetric SDP formulation gives a sum of squares certificate of low degree for the slack
of every odd set, over the perfect matchings. By the theorem on low-degree derivations it is a
polynomial identity with a derivation of low degree. The substitution to an odd clique turns it
into a sum of squares refutation of the matching constraints of the odd clique, of low degree.
A lower bound on the degree of such refutations therefore bounds the size of the formulation.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **From a small symmetric SDP to a refutation.** A symmetric SDP formulation of the perfect
matching problem on `n` vertices of size `d` with `(d + 1 choose 2) < C(n, k)` gives a sum of
squares refutation of degree `4 k - 5` of the matching constraints of the odd clique on `m`
vertices, for every odd `m` with `2 m ≤ n`. -/
theorem exists_refutation_of_sdp {F κ : Type*} [AddCommGroup F] [Module ℝ F]
    [Fintype κ] [MulAction (alternatingGroup V) κ]
    (ε : ℝ) (k m : ℕ) (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F))
    (hε : ε < 1) (hn : 10 ≤ Fintype.card V) (hV : Even (Fintype.card V)) (hm : Odd m)
    (hmn : 2 * m ≤ Fintype.card V) (hk2 : 2 ≤ k) (hk : 4 * k ≤ Fintype.card V)
    (hlt : (Fintype.card κ + 1).choose 2 < (Fintype.card V).choose k)
    (hsdp : IsSymmetricMatchingSDP ε L P p w ρ) :
    ∃ (N : ℕ) (G : Fin N → MvPolynomial (Edge (Fin m)) ℝ) (c : ℝ), 0 < c ∧
      C c + ∑ i, G i ^ 2 ∈ derivations (Finset.univ : Finset (Fin m)) (4 * k - 5) := by
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card V = 2 * m + 2 * r := by
    obtain ⟨s, hs⟩ := hV
    exact ⟨s - m, by omega⟩
  have hcard : Fintype.card V = Fintype.card (Label m r) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : V ≃ Label m r := Fintype.equivOfCardEq hcard
  let emb : Fin m ↪ V := ⟨fun i => e.symm (Sum.inl (Sum.inl i)), fun i j h => by
    simpa using e.symm.injective h⟩
  let U : Finset V := Finset.univ.map emb
  have hU : U.card = m := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨q, c, hc, hq, hrep⟩ :=
    sumOfSquares_juntas ε k L P p w ρ hn hk hlt hsdp U (hU ▸ hm)
  choose Q hQdeg hQeval using fun a b => exists_poly_of_mem_span (hq a b)
  -- the polynomial of the certificate
  obtain ⟨Fp, hFp⟩ : ∃ Fp : MvPolynomial (Edge V) ℝ, Fp =
      C (((m : ℝ) - 1 + ε) / 2) - insidePoly U - ∑ a, ∑ b, Q a b ^ 2 - C c := ⟨_, rfl⟩
  have hvan : ∀ μ : V → V, IsPerfectMatching μ → eval (edgeIndicator μ) Fp = 0 := by
    intro μ hμ
    have h1 := hrep ⟨μ, hμ⟩
    rw [hU] at h1
    have h2 : eval (edgeIndicator μ) (∑ a, ∑ b, Q a b ^ 2) = ∑ a, ∑ b, q a b ⟨μ, hμ⟩ ^ 2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_pow, hQeval a b ⟨μ, hμ⟩]
    rw [hFp, map_sub, map_sub, map_sub, eval_C, eval_C, eval_insidePoly hμ, h2]
    linarith
  have hdeg : Fp.totalDegree ≤ 2 * (k - 1) := by
    rw [hFp]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [totalDegree_C]
      exact Nat.zero_le _
    · exact (totalDegree_insidePoly_le U).trans (by omega)
    · refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ => ?_
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hQdeg a b))
    · rw [totalDegree_C]
      exact Nat.zero_le _
  have hder : Fp ∈ derivations (Finset.univ : Finset V) (4 * k - 5) :=
    derivations_mono _ (by omega) (mem_derivations_univ_of_eval_eq_zero hV Fp hvan)
  have hsub := subst_mem_derivations e hder
  -- the image of the linear part
  have hinside : subst e (insidePoly U) =
      C (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i : Fin m, edgeVar j i := by
    rw [insidePoly, map_mul, subst_C, map_sum, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subst_edgeVar]
    change labelVar (e (e.symm (Sum.inl (Sum.inl j)))) (e (e.symm (Sum.inl (Sum.inl i)))) = _
    rw [apply_symm_apply, apply_symm_apply]
    rfl
  have hlin : ∑ j : Fin m, ∑ i : Fin m, edgeVar j i - C (m : ℝ) ∈
      derivations (Finset.univ : Finset (Fin m)) 1 := by
    have e1 : ∑ j : Fin m, ∑ i : Fin m, edgeVar j i - C (m : ℝ) =
        ∑ j : Fin m, 1 * (∑ i : Fin m, edgeVar i j - 1) := by
      simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, map_natCast]
      congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => edgeVar_comm j i
    rw [e1]
    exact Submodule.sum_mem _ fun j _ =>
      mul_sum_sub_one_mem (Finset.mem_univ j) (by rw [totalDegree_one])
  -- the refutation
  have hc' : 0 < (1 - ε) / 2 + c := by linarith
  have href : C ((1 - ε) / 2 + c) + ∑ a, ∑ b, subst e (Q a b) ^ 2 ∈
      derivations (Finset.univ : Finset (Fin m)) (4 * k - 5) := by
    have hC : (C ((1 - ε) / 2 + c) : MvPolynomial (Edge (Fin m)) ℝ) =
        C c - C (((m : ℝ) - 1 + ε) / 2) + C (1 / 2 : ℝ) * C (m : ℝ) := by
      rw [← C_mul, ← C_sub, ← C_add]
      congr 1
      ring
    have hsq : subst e (∑ a, ∑ b, Q a b ^ 2) = ∑ a, ∑ b, subst e (Q a b) ^ 2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => map_pow _ _ _
    have e1 : C ((1 - ε) / 2 + c) + ∑ a, ∑ b, subst e (Q a b) ^ 2 =
        -(subst e Fp) - C (1 / 2 : ℝ) * (∑ j : Fin m, ∑ i : Fin m, edgeVar j i - C (m : ℝ)) := by
      rw [hFp, map_sub, map_sub, map_sub, hinside, hsq, subst_C, subst_C, hC]
      ring
    rw [e1]
    refine Submodule.sub_mem _ (Submodule.neg_mem _ hsub) ?_
    have h1 := mul_mem_derivations hlin (q := C (1 / 2 : ℝ)) (e := 0) (totalDegree_C _).le
    exact derivations_mono _ (by omega) h1
  -- reindexing the squares
  let eq := Fintype.equivFin (κ × κ)
  have hsum : ∑ i : Fin (Fintype.card (κ × κ)),
      (subst e (Q (eq.symm i).1 (eq.symm i).2)) ^ 2 = ∑ a, ∑ b, subst e (Q a b) ^ 2 := by
    rw [Equiv.sum_comp eq.symm fun x : κ × κ => subst e (Q x.1 x.2) ^ 2, Fintype.sum_prod_type]
  exact ⟨_, fun i => subst e (Q (eq.symm i).1 (eq.symm i).2), _, hc', by rw [hsum]; exact href⟩

/-- **The main theorem, with the degree bound for odd cliques as a hypothesis.** -/
theorem choose_le_of_oddCliqueDegreeBound {F κ : Type*} [AddCommGroup F] [Module ℝ F]
    [Fintype κ] [MulAction (alternatingGroup V) κ] (lb : ℕ → ℕ) (hlb : OddCliqueDegreeBound lb)
    (ε : ℝ) (k m : ℕ) (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F))
    (hε : ε < 1) (hn : 10 ≤ Fintype.card V) (hV : Even (Fintype.card V)) (hm : Odd m)
    (hmn : 2 * m ≤ Fintype.card V) (hk2 : 2 ≤ k) (hk : 4 * k ≤ Fintype.card V)
    (hkm : 4 * k - 5 < lb m) (hsdp : IsSymmetricMatchingSDP ε L P p w ρ) :
    (Fintype.card V).choose k ≤ (Fintype.card κ + 1).choose 2 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨N, G, c, hc, href⟩ :=
    exists_refutation_of_sdp ε k m L P p w ρ hε hn hV hm hmn hk2 hk hlt hsdp
  have hfinal := hlb m hm N G c (4 * k - 5) hc href
  omega

/-! ### The exponential form -/

theorem two_pow_le_centralBinom (k : ℕ) : 2 ^ k ≤ Nat.centralBinom k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h1 : (k + 1) * (2 * Nat.centralBinom k) ≤ (k + 1) * Nat.centralBinom (k + 1) := by
      rw [h]
      nlinarith [Nat.centralBinom_pos k]
    have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * Nat.centralBinom k := Nat.mul_le_mul_left 2 ih
      _ ≤ Nat.centralBinom (k + 1) := h2

theorem two_pow_le_choose {n k : ℕ} (h : 2 * k ≤ n) : 2 ^ k ≤ n.choose k :=
  (two_pow_le_centralBinom k).trans (by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_choose k h)

/-- **Exponential size.** If sum of squares refutations for the odd clique on `m` vertices need
degree at least `m / t`, a symmetric SDP formulation of the perfect matching problem on `n`
vertices of size `d` has `2 ^ (n / (8 t)) ≤ (d + 1)²`. -/
theorem two_pow_le_of_oddCliqueDegreeBound {F κ : Type*} [AddCommGroup F] [Module ℝ F]
    [Fintype κ] [MulAction (alternatingGroup V) κ] (t : ℕ) (ht : 1 ≤ t)
    (hlb : OddCliqueDegreeBound fun m => m / t) (ε : ℝ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F))
    (hε : ε < 1) (hn : 10 ≤ Fintype.card V) (hV : Even (Fintype.card V))
    (hnt : 8 * t + 2 ≤ Fintype.card V) (hsdp : IsSymmetricMatchingSDP ε L P p w ρ) :
    2 ^ (Fintype.card V / (8 * t)) ≤ (Fintype.card κ + 1) ^ 2 := by
  obtain ⟨h, hh⟩ := hV
  -- an odd number `m` of vertices with `2 m ≤ n` and `n / 2 ≤ m + 1`
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m, Odd m ∧ 2 * m ≤ Fintype.card V ∧ h ≤ m + 1 := by
    rcases Nat.even_or_odd h with he | ho
    · refine ⟨h - 1, ?_, by omega, by omega⟩
      obtain ⟨j, hj⟩ := he
      exact ⟨j - 1, by omega⟩
    · exact ⟨h, ho, by omega, by omega⟩
  have hs4 : 4 ≤ m / t := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have hsm : m / t ≤ m := Nat.div_le_self m t
  have hmain := choose_le_of_oddCliqueDegreeBound (fun m => m / t) hlb ε (m / t / 4 + 1) m
    L P p w ρ hε hn ⟨h, hh⟩ hm hm1 (by omega) (by omega) (by omega) hsdp
  have hexp : Fintype.card V / (8 * t) ≤ m / t / 4 + 1 := by
    have e1 : Fintype.card V / (8 * t) = h / t / 4 := by
      rw [Nat.div_div_eq_div_mul, show 8 * t = 2 * (t * 4) by ring, ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    have e2 : h / t ≤ m / t + 1 := by
      calc h / t ≤ (m + t) / t := Nat.div_le_div_right (by omega)
        _ = m / t + 1 := Nat.add_div_right m ht
    rw [e1]
    omega
  calc 2 ^ (Fintype.card V / (8 * t)) ≤ 2 ^ (m / t / 4 + 1) :=
        Nat.pow_le_pow_right (by norm_num) hexp
    _ ≤ (Fintype.card V).choose (m / t / 4 + 1) := two_pow_le_choose (by omega)
    _ ≤ (Fintype.card κ + 1).choose 2 := hmain
    _ ≤ (Fintype.card κ + 1) ^ 2 := Nat.choose_le_pow _ _

end Lemmata.MatchingSymmetricSDP

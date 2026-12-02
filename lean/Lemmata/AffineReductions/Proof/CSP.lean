module

public import Lemmata.AffineReductions.Proof.Count

@[expose] public section

/-!
# Reductions between constraint satisfaction problems

MaxCUT reduces to Max-2-XOR, Max-2-CSP, Max-2-CONJSAT, Max-`k`-SAT, MaxDICUT and to the minimum
problems Min-2-CNF deletion and MinUnCUT. Every edge or clause is replaced by one or two
constraints of the target problem, and the solutions are not changed.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

variable {n : ℕ}

/-! ### The maps of constraints -/

/-- The edge `{i, j}` as the constraint `x_i ⊕ x_j = 1`. -/
def edgeXor : Edge n ↪ Edge n × Bool :=
  ⟨fun e => (e, true), by
    intro a b h
    exact (Prod.ext_iff.mp h).1⟩

theorem edgeXor_apply (e : Edge n) : edgeXor e = (e, true) :=
  rfl

/-- The constraint `x_i ⊕ x_j = b` as a constraint that depends on two variables. -/
def xorBinary : Edge n × Bool → BinaryConstraint n :=
  fun c => ⟨xorHolds c, {c.1.1.1, c.1.1.2}, Finset.card_le_two, fun s t h => by
    simp only [xorHolds]
    rw [h _ (by simp), h _ (by simp)]⟩

theorem xorBinary_injective : Function.Injective (xorBinary (n := n)) := by
  rintro ⟨⟨⟨i, j⟩, hij⟩, b⟩ ⟨⟨⟨i', j'⟩, hij'⟩, b'⟩ h
  have hf : ∀ s : Assignment n, ((s i != s j) == b) = ((s i' != s j') == b') := fun s =>
    congrFun (congrArg Subtype.val h) s
  simp only at hij hij'
  have hb : b = b' := by
    have := hf fun _ => false
    revert this
    cases b <;> cases b' <;> simp
  subst hb
  have hx : ∀ s : Assignment n, (s i != s j) = (s i' != s j') := fun s => by
    have h0 := hf s
    generalize (s i != s j) = x at h0 ⊢
    generalize (s i' != s j') = y at h0 ⊢
    cases x <;> cases y <;> cases b <;> first | rfl | simp at h0
  have hne : i ≠ j := ne_of_lt hij
  have hne' : i' ≠ j' := ne_of_lt hij'
  have h1 := hx fun k => decide (k = i)
  have h2 := hx fun k => decide (k = j)
  have hi : i = i' := by
    by_contra hcon
    have hcon' : ¬i' = i := fun h => hcon h.symm
    by_cases hji : j' = i
    · have h3 : ¬i' = j := fun h => by
        rw [h, hji] at hij'
        exact lt_asymm hij hij'
      have h4 : ¬j' = j := fun h => hne (hji.symm.trans h)
      simp [hne, h3, h4] at h2
    · simp [hne.symm, hcon', hji] at h1
  subst hi
  have hj : j = j' := by
    by_contra hcon
    have hcon' : ¬j' = j := fun h => hcon h.symm
    simp [hne, hcon'] at h2
  subst hj
  rfl

/-- The constraint `x_i ⊕ x_j = b` as a constraint that depends on two variables. -/
def xorBinaryEmb : Edge n × Bool ↪ BinaryConstraint n :=
  ⟨xorBinary, xorBinary_injective⟩

/-- The first conjunction of `x_i ⊕ x_j = b`: `x_i ∧ ¬x_j` for `b = 1` and `x_i ∧ x_j` for
`b = 0`. -/
def conjFst : Edge n × Bool ↪ Literal n × Literal n :=
  ⟨fun c => ((c.1.1.1, true), (c.1.1.2, !c.2)), by
    rintro ⟨⟨⟨i, j⟩, hij⟩, b⟩ ⟨⟨⟨i', j'⟩, hij'⟩, b'⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl, hb⟩ := h
    have hb' : b = b' := by
      revert hb
      cases b <;> cases b' <;> simp
    subst hb'
    rfl⟩

/-- The second conjunction of `x_i ⊕ x_j = b`: `¬x_i ∧ x_j` for `b = 1` and `¬x_i ∧ ¬x_j` for
`b = 0`. -/
def conjSnd : Edge n × Bool ↪ Literal n × Literal n :=
  ⟨fun c => ((c.1.1.1, false), (c.1.1.2, c.2)), by
    rintro ⟨⟨⟨i, j⟩, hij⟩, b⟩ ⟨⟨⟨i', j'⟩, hij'⟩, b'⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl⟩

/-- Two pairs `a < b` and `a' < b'` with the same elements are equal. -/
theorem pair_eq_of_lt {a b a' b' : Fin n} (h : a < b) (h' : a' < b')
    (hs : ({a, b} : Finset (Fin n)) = {a', b'}) : a = a' ∧ b = b' := by
  have ha : a = a' ∨ a = b' := by
    have : a ∈ ({a', b'} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self a _
    simpa using this
  have hb : b = a' ∨ b = b' := by
    have : b ∈ ({a', b'} : Finset (Fin n)) := hs ▸ by simp
    simpa using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd h (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (h.trans h') (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

/-- The clause with the two literals `(i, b)` and `(j, b)` of an edge: `x_i ∨ x_j` for `b` true
and `¬x_i ∨ ¬x_j` for `b` false. -/
def edgeClause (b : Bool) : Edge n ↪ Clause n 2 :=
  ⟨fun e => ⟨{(e.1.1, b), (e.1.2, b)}, Finset.card_le_two⟩, by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨i', j'⟩, hij'⟩ h
    have h1 : ({(i, b), (j, b)} : Finset (Literal n)) = {(i', b), (j', b)} :=
      congrArg Subtype.val h
    have h2 := congrArg (Finset.image Prod.fst) h1
    simp only [Finset.image_insert, Finset.image_singleton] at h2
    obtain ⟨rfl, rfl⟩ := pair_eq_of_lt hij hij' h2
    rfl⟩

theorem edgeClause_ne (e e' : Edge n) : edgeClause true e ≠ edgeClause false e' := by
  intro h
  have h1 : ((e.1.1, true) : Literal n) ∈ ({(e'.1.1, false), (e'.1.2, false)} :
      Finset (Literal n)) := by
    have h2 : ({(e.1.1, true), (e.1.2, true)} : Finset (Literal n)) =
        {(e'.1.1, false), (e'.1.2, false)} := congrArg Subtype.val h
    rw [← h2]
    simp
  simp at h1

/-- A clause with at most `k` literals is a clause with at most `k'` literals for `k ≤ k'`. -/
def clauseLift {k k' : ℕ} (h : k ≤ k') : Clause n k ↪ Clause n k' :=
  ⟨fun c => ⟨c.1, c.2.trans h⟩, fun a b hab => by
    simpa [Subtype.ext_iff] using hab⟩

/-- The arc from the smaller to the larger end point of an edge. -/
def arcUp : Edge n ↪ Arc n :=
  ⟨fun e => ⟨(e.1.1, e.1.2), ne_of_lt e.2⟩, by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨i', j'⟩, hij'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩

/-- The arc from the larger to the smaller end point of an edge. -/
def arcDown : Edge n ↪ Arc n :=
  ⟨fun e => ⟨(e.1.2, e.1.1), (ne_of_lt e.2).symm⟩, by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨i', j'⟩, hij'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl⟩

theorem arcUp_ne (e e' : Edge n) : arcUp e ≠ arcDown e' := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  obtain ⟨⟨i', j'⟩, hij'⟩ := e'
  intro h
  simp only [arcUp, arcDown, Function.Embedding.coeFn_mk, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact lt_asymm hij hij'

namespace Proof

/-! ### The values of the new constraints -/

theorem xorHolds_edgeXor (e : Edge n) (s : Assignment n) :
    xorHolds (edgeXor e) s = cutHolds e s := by
  simp [xorHolds, edgeXor_apply, cutHolds]

theorem satHolds_clauseLift {k k' : ℕ} (hk : k ≤ k') (c : Clause n k) (s : Assignment n) :
    satHolds (clauseLift hk c) s = satHolds c s :=
  rfl

theorem ind_conj (c : Edge n × Bool) (s : Assignment n) :
    ind (conjHolds (conjFst c) s) + ind (conjHolds (conjSnd c) s) = ind (xorHolds c s) := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := c
  simp only [conjHolds, conjFst, conjSnd, litHolds, xorHolds, Function.Embedding.coeFn_mk]
  cases s i <;> cases s j <;> cases b <;> simp

theorem ind_edgeClause (e : Edge n) (s : Assignment n) :
    ind (satHolds (edgeClause true e) s) + ind (satHolds (edgeClause false e) s) =
      ind (cutHolds e s) + 1 := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  simp only [satHolds, edgeClause, litHolds, cutHolds, Function.Embedding.coeFn_mk,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  cases s i <;> cases s j <;> simp

theorem ind_arc (e : Edge n) (s : Assignment n) :
    ind (dicutHolds (arcUp e) s) + ind (dicutHolds (arcDown e) s) = ind (cutHolds e s) := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  simp only [dicutHolds, arcUp, arcDown, cutHolds, Function.Embedding.coeFn_mk]
  cases s i <;> cases s j <;> simp

/-! ### The reductions -/

/-- MaxCUT is a subproblem of Max-2-XOR. -/
theorem maxCut_le_maxXor (τ σ : ℝ) :
    fcMax (cutHolds (n := n)) τ σ ≤ fcMax (xorHolds (n := n)) τ σ ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤ fcMaxSDP (xorHolds (n := n)) τ σ := by
  have h := fcMax_le_fcMax (cutHolds (n := n)) (xorHolds (n := n)) (fun L => L.map edgeXor)
    1 0 1 one_pos one_ne_zero (fun L s => by
      rw [satCount_map, satCount_eq_sum]
      simp [xorHolds_edgeXor]) (fun L => by simp) τ σ
  simpa using h

/-- Max-2-XOR is a subproblem of Max-2-CSP. -/
theorem maxXor_le_maxBinary (τ σ : ℝ) :
    fcMax (xorHolds (n := n)) τ σ ≤ fcMax (binaryHolds (n := n)) τ σ ∧
      fcMaxSDP (xorHolds (n := n)) τ σ ≤ fcMaxSDP (binaryHolds (n := n)) τ σ := by
  have h := fcMax_le_fcMax (xorHolds (n := n)) (binaryHolds (n := n))
    (fun L => L.map xorBinaryEmb) 1 0 1 one_pos one_ne_zero (fun L s => by
      rw [satCount_map, satCount_eq_sum]
      simp [xorBinaryEmb, xorBinary, binaryHolds]) (fun L => by simp) τ σ
  simpa using h

/-- Max-2-XOR reduces to Max-2-CONJSAT: every constraint is replaced by the two conjunctions of
its disjunctive normal form. -/
theorem maxXor_le_maxConj (τ σ : ℝ) :
    fcMax (xorHolds (n := n)) τ σ ≤ fcMax (conjHolds (n := n)) (τ / 2) (σ / 2) ∧
      fcMaxSDP (xorHolds (n := n)) τ σ ≤ fcMaxSDP (conjHolds (n := n)) (τ / 2) (σ / 2) := by
  have hd : ∀ c c' : Edge n × Bool, conjFst c ≠ conjSnd c' := fun c c' h => by
    simp [conjFst, conjSnd] at h
  have h := fcMax_le_fcMax (xorHolds (n := n)) (conjHolds (n := n))
    (fun L => L.map conjFst ∪ L.map conjSnd) 1 0 2 one_pos two_ne_zero (fun L s => by
      rw [satCount_double _ _ _ hd, satCount_eq_sum]
      simp [ind_conj]) (fun L => card_double _ _ hd L) τ σ
  simpa using h

/-- MaxCUT reduces to Max-2-SAT: the edge `{i, j}` is replaced by the clauses `x_i ∨ x_j` and
`¬x_i ∨ ¬x_j`. -/
theorem maxCut_le_maxSat (τ σ : ℝ) :
    fcMax (cutHolds (n := n)) τ σ ≤
        fcMax (satHolds (n := n) (k := 2)) ((1 + τ) / 2) ((1 + σ) / 2) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤
        fcMaxSDP (satHolds (n := n) (k := 2)) ((1 + τ) / 2) ((1 + σ) / 2) := by
  have h := fcMax_le_fcMax (cutHolds (n := n)) (satHolds (n := n) (k := 2))
    (fun L => L.map (edgeClause true) ∪ L.map (edgeClause false)) 1 1 2 one_pos two_ne_zero
    (fun L s => by
      rw [satCount_double _ _ _ edgeClause_ne, satCount_eq_sum]
      simp [ind_edgeClause, Finset.sum_add_distrib])
    (fun L => card_double _ _ edgeClause_ne L) τ σ
  have e1 : (1 * τ + 1) / 2 = (1 + τ) / 2 := by ring
  have e2 : (1 * σ + 1) / 2 = (1 + σ) / 2 := by ring
  rw [e1, e2] at h
  exact h

/-- Max-`k`-SAT is a subproblem of Max-`k'`-SAT for `k ≤ k'`. -/
theorem maxSat_mono {k k' : ℕ} (hk : k ≤ k') (τ σ : ℝ) :
    fcMax (satHolds (n := n) (k := k)) τ σ ≤ fcMax (satHolds (n := n) (k := k')) τ σ ∧
      fcMaxSDP (satHolds (n := n) (k := k)) τ σ ≤
        fcMaxSDP (satHolds (n := n) (k := k')) τ σ := by
  have h := fcMax_le_fcMax (satHolds (n := n) (k := k)) (satHolds (n := n) (k := k'))
    (fun L => L.map (clauseLift hk)) 1 0 1 one_pos one_ne_zero (fun L s => by
      rw [satCount_map, satCount_eq_sum]
      simp [satHolds_clauseLift]) (fun L => by simp) τ σ
  simpa using h

/-- MaxCUT reduces to MaxDICUT: every edge is replaced by its two orientations. -/
theorem maxCut_le_maxDicut (τ σ : ℝ) :
    fcMax (cutHolds (n := n)) τ σ ≤ fcMax (dicutHolds (n := n)) (τ / 2) (σ / 2) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤ fcMaxSDP (dicutHolds (n := n)) (τ / 2) (σ / 2) := by
  have h := fcMax_le_fcMax (cutHolds (n := n)) (dicutHolds (n := n))
    (fun L => L.map arcUp ∪ L.map arcDown) 1 0 2 one_pos two_ne_zero (fun L s => by
      rw [satCount_double _ _ _ arcUp_ne, satCount_eq_sum]
      simp [ind_arc]) (fun L => card_double _ _ arcUp_ne L) τ σ
  simpa using h

/-- MaxCUT reduces to Min-2-CNF deletion: the edge `{i, j}` is replaced by the clauses
`x_i ∨ x_j` and `¬x_i ∨ ¬x_j`, of which exactly one is violated if the edge is not cut. -/
theorem maxCut_le_minCnf (τ σ : ℝ) :
    fcMax (cutHolds (n := n)) τ σ ≤
        fcMin (satHolds (n := n) (k := 2)) ((1 - τ) / 2) ((1 - σ) / 2) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤
        fcMinSDP (satHolds (n := n) (k := 2)) ((1 - τ) / 2) ((1 - σ) / 2) := by
  have h := fcMax_le_fcMin (cutHolds (n := n)) (satHolds (n := n) (k := 2))
    (fun L => L.map (edgeClause true) ∪ L.map (edgeClause false)) 1 1 2 one_pos two_ne_zero
    (fun L s => by
      rw [unsatCount_eq, card_double _ _ edgeClause_ne, satCount_double _ _ _ edgeClause_ne,
        satCount_eq_sum]
      simp only [ind_edgeClause, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      ring)
    (fun L => card_double _ _ edgeClause_ne L) τ σ
  have e1 : (-1 * τ + 1) / 2 = (1 - τ) / 2 := by ring
  have e2 : (-1 * σ + 1) / 2 = (1 - σ) / 2 := by ring
  rw [e1, e2] at h
  exact h

/-- MaxCUT reduces to MinUnCUT: the uncut edges are the violated constraints. -/
theorem maxCut_le_minUncut (τ σ : ℝ) :
    fcMax (cutHolds (n := n)) τ σ ≤ fcMin (xorHolds (n := n)) (1 - τ) (1 - σ) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤ fcMinSDP (xorHolds (n := n)) (1 - τ) (1 - σ) := by
  have h := fcMax_le_fcMin (cutHolds (n := n)) (xorHolds (n := n)) (fun L => L.map edgeXor)
    1 1 1 one_pos one_ne_zero (fun L s => by
      rw [unsatCount_eq, satCount_map, satCount_eq_sum, Finset.card_map]
      simp only [xorHolds_edgeXor]
      ring) (fun L => by simp) τ σ
  have e1 : (-1 * τ + 1) / 1 = 1 - τ := by ring
  have e2 : (-1 * σ + 1) / 1 = 1 - σ := by ring
  rw [e1, e2] at h
  exact h

end Proof

end Lemmata.AffineReductions

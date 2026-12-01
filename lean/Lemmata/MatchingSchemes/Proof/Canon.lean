module

public import Lemmata.MatchingSchemes.Proof.LocalMatching

@[expose] public section

/-!
# The blocks

The vertices of the canonical instance are pairs of a position and a side. There are `m` blocks
of `q` positions each and three positions of the root. Every block together with the root is a
copy of the local case. A matching of the local case and matchings of the other blocks combine to
a matching of all vertices, and a set of positions of the local case combines with whole blocks
to a set on the side `C`. Frames of the local case act on the positions of one block and the
root.
-/

namespace Lemmata.MatchingSchemes

open Finset

variable {m q : ℕ}

/-- The positions: `m` blocks of `q` positions and three positions of the root. -/
abbrev Pos (m q : ℕ) := (Fin m × Fin q) ⊕ Fin 3

/-- The positions of the local case as the positions of the block `i` and the root. -/
def embP (i : Fin m) : LPos q → Pos m q
  | Sum.inl a => Sum.inl (i, a)
  | Sum.inr r => Sum.inr r

/-- The vertices of the local case as the vertices of the block `i` and the root. -/
def emb (i : Fin m) (w : LPos q × Bool) : Pos m q × Bool := (embP i w.1, w.2)

theorem embP_injective (i : Fin m) : Function.Injective (embP (q := q) i) := by
  intro y y' h
  rcases y with a | r <;> rcases y' with a' | r' <;> simp_all [embP]

theorem emb_injective (i : Fin m) : Function.Injective (emb (q := q) i) := by
  intro w w' h
  simp only [emb, Prod.mk.injEq] at h
  exact Prod.ext (embP_injective i h.1) h.2

theorem embP_ne {i j : Fin m} (hj : j ≠ i) (y : LPos q) (a : Fin q) :
    embP i y ≠ Sum.inl (j, a) := by
  rcases y with a' | r
  · simp only [embP, ne_eq, Sum.inl.injEq, Prod.mk.injEq, not_and]
    exact fun h => absurd h.symm hj
  · simp [embP]

/-- A position belongs to the block `i` or the root, or to another block. -/
theorem pos_cases (i : Fin m) (p : Pos m q) :
    (∃ y, p = embP i y) ∨ ∃ j a, j ≠ i ∧ p = Sum.inl (j, a) := by
  rcases p with ⟨j, a⟩ | r
  · by_cases hj : j = i
    · exact Or.inl ⟨Sum.inl a, by rw [hj]; rfl⟩
    · exact Or.inr ⟨j, a, hj, rfl⟩
  · exact Or.inl ⟨Sum.inr r, rfl⟩

/-- A vertex belongs to the block `i` or the root, or to another block. -/
theorem vtx_cases (i : Fin m) (v : Pos m q × Bool) :
    (∃ w, v = emb i w) ∨ ∃ j a c, j ≠ i ∧ v = (Sum.inl (j, a), c) := by
  obtain ⟨p, c⟩ := v
  rcases pos_cases i p with ⟨y, rfl⟩ | ⟨j, a, hj, rfl⟩
  · exact Or.inl ⟨(y, c), rfl⟩
  · exact Or.inr ⟨j, a, c, hj, rfl⟩

/-! ### Frames of one block -/

/-- A map of the positions of the local case, acting on the block `i` and the root. -/
def liftFun (i : Fin m) (τ : LPos q → LPos q) : Pos m q → Pos m q
  | Sum.inl (j, a) => if j = i then embP i (τ (Sum.inl a)) else Sum.inl (j, a)
  | Sum.inr r => embP i (τ (Sum.inr r))

theorem liftFun_embP (i : Fin m) (τ : LPos q → LPos q) (y : LPos q) :
    liftFun i τ (embP i y) = embP i (τ y) := by
  rcases y with a | r <;> simp [liftFun, embP]

theorem liftFun_of_ne {i j : Fin m} (hj : j ≠ i) (τ : LPos q → LPos q) (a : Fin q) :
    liftFun i τ (Sum.inl (j, a)) = Sum.inl (j, a) := by
  simp [liftFun, hj]

/-- A frame of the local case as a frame of all positions: it permutes the positions of the
block `i` and the root and fixes the other positions. -/
def lift (i : Fin m) (τ : Equiv.Perm (LPos q)) : Equiv.Perm (Pos m q) where
  toFun := liftFun i τ
  invFun := liftFun i τ.symm
  left_inv p := by
    rcases pos_cases i p with ⟨y, rfl⟩ | ⟨j, a, hj, rfl⟩
    · simp [liftFun_embP]
    · simp [liftFun_of_ne hj]
  right_inv p := by
    rcases pos_cases i p with ⟨y, rfl⟩ | ⟨j, a, hj, rfl⟩
    · simp [liftFun_embP]
    · simp [liftFun_of_ne hj]

theorem lift_embP (i : Fin m) (τ : Equiv.Perm (LPos q)) (y : LPos q) :
    lift i τ (embP i y) = embP i (τ y) := liftFun_embP i τ y

theorem lift_of_ne {i j : Fin m} (hj : j ≠ i) (τ : Equiv.Perm (LPos q)) (a : Fin q) :
    lift i τ (Sum.inl (j, a)) = Sum.inl (j, a) := liftFun_of_ne hj τ a

theorem lift_symm_embP (i : Fin m) (τ : Equiv.Perm (LPos q)) (y : LPos q) :
    (lift i τ).symm (embP i y) = embP i (τ.symm y) := liftFun_embP i τ.symm y

theorem lift_symm_of_ne {i j : Fin m} (hj : j ≠ i) (τ : Equiv.Perm (LPos q)) (a : Fin q) :
    (lift i τ).symm (Sum.inl (j, a)) = Sum.inl (j, a) := liftFun_of_ne hj τ.symm a

/-! ### Matchings -/

/-- The matching that consists of the three edges of the root and a matching of every block. -/
def asm (t : Fin m → Fin q × Bool → Fin q × Bool) : Pos m q × Bool → Pos m q × Bool
  | (Sum.inl (j, a), c) => (Sum.inl (j, (t j (a, c)).1), (t j (a, c)).2)
  | (Sum.inr r, c) => (Sum.inr r, !c)

/-- The matching that consists of a matching `μ` of the local case, on the block `i` and the
root, and the matchings `t j` of the other blocks. -/
def asmLoc (i : Fin m) (μ : LPos q × Bool → LPos q × Bool)
    (t : Fin m → Fin q × Bool → Fin q × Bool) : Pos m q × Bool → Pos m q × Bool
  | (Sum.inl (j, a), c) =>
      if j = i then emb i (μ (Sum.inl a, c)) else (Sum.inl (j, (t j (a, c)).1), (t j (a, c)).2)
  | (Sum.inr r, c) => emb i (μ (Sum.inr r, c))

theorem asmLoc_emb (i : Fin m) (μ : LPos q × Bool → LPos q × Bool)
    (t : Fin m → Fin q × Bool → Fin q × Bool) (w : LPos q × Bool) :
    asmLoc i μ t (emb i w) = emb i (μ w) := by
  obtain ⟨y, c⟩ := w
  rcases y with a | r <;> simp [asmLoc, emb, embP]

theorem asmLoc_of_ne {i j : Fin m} (hj : j ≠ i) (μ : LPos q × Bool → LPos q × Bool)
    (t : Fin m → Fin q × Bool → Fin q × Bool) (a : Fin q) (c : Bool) :
    asmLoc i μ t (Sum.inl (j, a), c) = (Sum.inl (j, (t j (a, c)).1), (t j (a, c)).2) := by
  simp [asmLoc, hj]

/-- The matching of the other blocks is all that `asmLoc` uses of `t`. -/
theorem asmLoc_congr (i : Fin m) (μ : LPos q × Bool → LPos q × Bool)
    {t t₂ : Fin m → Fin q × Bool → Fin q × Bool} (h : ∀ j, j ≠ i → t j = t₂ j) :
    asmLoc i μ t = asmLoc i μ t₂ := by
  funext v
  rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
  · rw [asmLoc_emb, asmLoc_emb]
  · rw [asmLoc_of_ne hj, asmLoc_of_ne hj, h j hj]

/-- Every block together with the root is a copy of the local case. -/
theorem asm_eq_asmLoc (i : Fin m) (t : Fin m → Fin q × Bool → Fin q × Bool) :
    asm t = asmLoc i (hroot (t i)) t := by
  funext v
  rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
  · rw [asmLoc_emb]
    obtain ⟨y, c⟩ := w
    rcases y with a | r <;> simp [asm, emb, embP, hroot]
  · rw [asmLoc_of_ne hj]
    rfl

theorem isPerfectMatching_asmLoc {i : Fin m} {μ : LPos q × Bool → LPos q × Bool}
    {t : Fin m → Fin q × Bool → Fin q × Bool} (hμ : IsPerfectMatching μ)
    (ht : ∀ j, j ≠ i → IsPerfectMatching (t j)) : IsPerfectMatching (asmLoc i μ t) := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
    · rw [asmLoc_emb, asmLoc_emb, hμ.1]
    · rw [asmLoc_of_ne hj, asmLoc_of_ne hj]
      simp [(ht j hj).1]
  · rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
    · rw [asmLoc_emb] at hv
      exact hμ.2 w (emb_injective i hv)
    · rw [asmLoc_of_ne hj] at hv
      simp only [Prod.mk.injEq, Sum.inl.injEq, true_and] at hv
      exact (ht j hj).2 (a, c) (Prod.ext hv.1 hv.2)

/-- A frame of the block `i` acts on the matching of the local case. -/
theorem pull_lift_asmLoc (i : Fin m) (τ : Equiv.Perm (LPos q))
    (μ : LPos q × Bool → LPos q × Bool) (t : Fin m → Fin q × Bool → Fin q × Bool) :
    pull (lift i τ) (asmLoc i μ t) = asmLoc i (pull τ μ) t := by
  funext v
  rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
  · rw [asmLoc_emb]
    have e1 : (lift i τ (emb i w).1, (emb i w).2) = emb i (τ w.1, w.2) := by
      simp [emb, lift_embP]
    simp only [pull]
    rw [e1, asmLoc_emb]
    simp [emb, lift_symm_embP]
  · rw [asmLoc_of_ne hj]
    simp only [pull]
    rw [lift_of_ne hj, asmLoc_of_ne hj, lift_symm_of_ne hj]

/-! ### Sets -/

/-- The positions of the set that consists of the positions `u` of the local case, in the block
`i` and the root, and the blocks `j` with `t' j = true`. -/
def inLoc (i : Fin m) (u : Finset (LPos q)) (t' : Fin m → Bool) : Pos m q → Bool
  | Sum.inl (j, a) => if j = i then decide (Sum.inl a ∈ u) else t' j
  | Sum.inr r => decide (Sum.inr r ∈ u)

/-- The set on the side `C` that consists of the positions `u` of the local case, in the block
`i` and the root, and the blocks `j` with `t' j = true`. -/
def colLoc (i : Fin m) (u : Finset (LPos q)) (t' : Fin m → Bool) : Finset (Pos m q × Bool) :=
  univ.filter fun v => v.2 = false ∧ inLoc i u t' v.1 = true

theorem inLoc_embP (i : Fin m) (u : Finset (LPos q)) (t' : Fin m → Bool) (y : LPos q) :
    inLoc i u t' (embP i y) = decide (y ∈ u) := by
  rcases y with a | r <;> simp [inLoc, embP]

theorem inLoc_of_ne {i j : Fin m} (hj : j ≠ i) (u : Finset (LPos q)) (t' : Fin m → Bool)
    (a : Fin q) : inLoc i u t' (Sum.inl (j, a)) = t' j := by
  simp [inLoc, hj]

theorem mem_colLoc_emb {i : Fin m} {u : Finset (LPos q)} {t' : Fin m → Bool}
    {w : LPos q × Bool} : emb i w ∈ colLoc i u t' ↔ w ∈ u ×ˢ ({false} : Finset Bool) := by
  rw [colLoc, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, emb, inLoc_embP, decide_eq_true_eq]
  exact and_comm

theorem mem_colLoc_of_ne {i j : Fin m} (hj : j ≠ i) {u : Finset (LPos q)} {t' : Fin m → Bool}
    {a : Fin q} {c : Bool} :
    (Sum.inl (j, a), c) ∈ colLoc i u t' ↔ c = false ∧ t' j = true := by
  rw [colLoc, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, inLoc_of_ne hj]

/-- The blocks other than `i` are all that `colLoc` uses of `t'`. -/
theorem colLoc_congr (i : Fin m) (u : Finset (LPos q)) {t' t₂ : Fin m → Bool}
    (h : ∀ j, j ≠ i → t' j = t₂ j) : colLoc i u t' = colLoc i u t₂ := by
  ext v
  rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
  · rw [mem_colLoc_emb, mem_colLoc_emb]
  · rw [mem_colLoc_of_ne hj, mem_colLoc_of_ne hj, h j hj]

/-- A frame of the block `i` acts on the positions of the local case. -/
theorem pullSet_lift_colLoc (i : Fin m) (τ : Equiv.Perm (LPos q)) (u : Finset (LPos q))
    (t' : Fin m → Bool) :
    pullSet (lift i τ) (colLoc i u t') = colLoc i (u.map τ.symm.toEmbedding) t' := by
  ext v
  rw [mem_pullSet]
  rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
  · have e1 : (lift i τ (emb i w).1, (emb i w).2) = emb i (τ w.1, w.2) := by
      simp [emb, lift_embP]
    rw [e1, mem_colLoc_emb, mem_colLoc_emb, Finset.mem_product, Finset.mem_product,
      Finset.mem_map_equiv]
    simp
  · simp only
    rw [lift_of_ne hj, mem_colLoc_of_ne hj, mem_colLoc_of_ne hj]

/-- **Crossing edges.** If the matchings of the blocks that belong to the set keep the sides, the
crossing edges are those of the local case. -/
theorem crossing_asmLoc (i : Fin m) (μ : LPos q × Bool → LPos q × Bool)
    (t : Fin m → Fin q × Bool → Fin q × Bool) (u : Finset (LPos q)) (t' : Fin m → Bool)
    (hc : ∀ j, j ≠ i → t' j = true → SidePres (t j)) :
    crossing (asmLoc i μ t) (colLoc i u t') = crossing μ (u ×ˢ ({false} : Finset Bool)) := by
  unfold crossing
  have e : (colLoc i u t').filter (fun v => asmLoc i μ t v ∉ colLoc i u t') =
      ((u ×ˢ ({false} : Finset Bool)).filter
        fun w => μ w ∉ u ×ˢ ({false} : Finset Bool)).map ⟨emb i, emb_injective i⟩ := by
    ext v
    rcases vtx_cases i v with ⟨w, rfl⟩ | ⟨j, a, c, hj, rfl⟩
    · rw [Finset.mem_filter, asmLoc_emb, mem_colLoc_emb, mem_colLoc_emb]
      change _ ↔ (⟨emb i, emb_injective i⟩ : LPos q × Bool ↪ Pos m q × Bool) w ∈ _
      rw [Finset.mem_map', Finset.mem_filter]
    · have h1 : ((Sum.inl (j, a), c) : Pos m q × Bool) ∉
          ((u ×ˢ ({false} : Finset Bool)).filter
            fun w => μ w ∉ u ×ˢ ({false} : Finset Bool)).map ⟨emb i, emb_injective i⟩ := by
        rw [Finset.mem_map]
        rintro ⟨w, _, hw⟩
        exact embP_ne hj w.1 a (Prod.ext_iff.mp hw).1
      rw [Finset.mem_filter, asmLoc_of_ne hj, mem_colLoc_of_ne hj, mem_colLoc_of_ne hj]
      refine iff_of_false ?_ h1
      rintro ⟨⟨rfl, ht'⟩, h⟩
      exact h ⟨hc j hj ht' (a, false), ht'⟩
  rw [e, Finset.card_map]

/-- The set has an odd number of elements if `u` has and the blocks have an even number of
positions. -/
theorem odd_card_colLoc (hq : Even q) (i : Fin m) {u : Finset (LPos q)} (hu : Odd u.card)
    (t' : Fin m → Bool) : Odd (colLoc i u t').card := by
  obtain ⟨x₁, hx₁⟩ := sideMatchings_nonempty hq
  have hside : SidePres x₁.1 := (mem_filter.mp hx₁).2
  have hM : IsPerfectMatching (asmLoc i (vertM (Q := LPos q)) fun _ : Fin m => x₁.1) :=
    isPerfectMatching_asmLoc isPerfectMatching_vertM fun _ _ => x₁.2
  rw [← odd_crossing_iff hM, crossing_asmLoc i _ _ u t' fun _ _ _ => hside, crossing_vertM]
  exact hu

/-! ### The canonical sets -/

/-- The positions of the local case that belong to a canonical set: the root, and the block if
`y = true`. -/
def uOf (q : ℕ) (y : Bool) : Finset (LPos q) := if y then univ else rootS q

theorem odd_card_uOf (hq : Even q) (y : Bool) : Odd (uOf q y).card := by
  cases y
  · simp only [uOf, Bool.false_eq_true, ↓reduceIte, card_rootS]
    decide
  · simp only [uOf, ↓reduceIte, card_univ, Fintype.card_sum, Fintype.card_fin]
    exact hq.add_odd (by decide)

/-- The positions of a canonical set: the root and the blocks `j` with `t' j = true`. -/
def inC (t' : Fin m → Bool) : Pos m q → Bool
  | Sum.inl (j, _) => t' j
  | Sum.inr _ => true

/-- The canonical set on the side `C`: the root and the blocks `j` with `t' j = true`. -/
def colC (t' : Fin m → Bool) : Finset (Pos m q × Bool) :=
  univ.filter fun v => v.2 = false ∧ inC t' v.1 = true

theorem inC_eq_inLoc (i : Fin m) (t' : Fin m → Bool) (p : Pos m q) :
    inC t' p = inLoc i (uOf q (t' i)) t' p := by
  rcases p with ⟨j, a⟩ | r
  · by_cases hj : j = i
    · subst hj
      cases h : t' j <;> simp [inC, inLoc, uOf, h, rootS]
    · simp [inC, inLoc, hj]
  · cases h : t' i <;> simp [inC, inLoc, uOf, rootS]

theorem colC_eq_colLoc (i : Fin m) (t' : Fin m → Bool) :
    colC (q := q) t' = colLoc i (uOf q (t' i)) t' := by
  ext v
  rw [colC, colLoc, Finset.mem_filter, Finset.mem_filter, inC_eq_inLoc i]

end Lemmata.MatchingSchemes

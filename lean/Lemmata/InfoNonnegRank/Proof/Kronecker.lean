module

public import Lemmata.InfoNonnegRank.Proof.Product
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Seeds of Kronecker products: the product factorization

The Kronecker product of two nonnegative factorizations is a nonnegative factorization of the
Kronecker product of the matrices. Its seed distribution is the product of the two seed
distributions, so its information is the sum of the informations of the two seeds.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations
open scoped Kronecker

variable {I J K I' J' K' : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype I'] [Fintype J']
  [Fintype K']

/-- The total weight of the seed distribution without condition is the sum of the entries of
the matrix. -/
theorem sum_seedWeight_trivial {M : Matrix I J ℝ} {T : Matrix I K ℝ}
    {U : Matrix K J ℝ} (h : IsNonnegFactorization M T U) :
    ∑ x, seedWeight (trivialCondition (I := I) (J := J)) T U x = ∑ a, ∑ b, M a b := by
  rw [sum_seedWeight_of_factorization _ h]
  simp [trivialCondition]

/-- The sum of the entries of a Kronecker product. -/
theorem sum_kronecker (M : Matrix I J ℝ) (N : Matrix I' J' ℝ) :
    ∑ p, ∑ q, (M ⊗ₖ N) p q = (∑ a, ∑ b, M a b) * ∑ a', ∑ b', N a' b' := by
  simp only [Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_mul_sum]

/-- Regrouping the points of the seed distribution of a Kronecker product. -/
def kronEquiv : Unit × (I × I') × (J × J') × (K × K') ≃
    (Unit × I × J × K) × (Unit × I' × J' × K') where
  toFun x := ((x.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1), (x.1, x.2.1.2, x.2.2.1.2, x.2.2.2.2))
  invFun w := ((), (w.1.2.1, w.2.2.1), (w.1.2.2.1, w.2.2.2.1), (w.1.2.2.2, w.2.2.2.2))
  left_inv x := by
    rcases x with ⟨⟨⟩, ⟨a, a'⟩, ⟨b, b'⟩, ⟨k, k'⟩⟩
    rfl
  right_inv w := by
    rcases w with ⟨⟨⟨⟩, a, b, k⟩, ⟨⟨⟩, a', b', k'⟩⟩
    rfl

variable {M : Matrix I J ℝ} {N : Matrix I' J' ℝ} {T : Matrix I K ℝ} {U : Matrix K J ℝ}
  {T' : Matrix I' K' ℝ} {U' : Matrix K' J' ℝ}

/-- The seed distribution of the product factorization is the product of the seed
distributions. -/
theorem seedLaw_kronecker (h : IsNonnegFactorization M T U) (h' : IsNonnegFactorization N T' U') :
    seedLaw (trivialCondition (I := I × I') (J := J × J')) (T ⊗ₖ T') (U ⊗ₖ U') =
      prodLaw (seedLaw (trivialCondition (I := I) (J := J)) T U)
        (seedLaw (trivialCondition (I := I') (J := J')) T' U') ∘ kronEquiv := by
  funext x
  rcases x with ⟨⟨⟩, ⟨a, a'⟩, ⟨b, b'⟩, ⟨k, k'⟩⟩
  simp only [seedLaw, Function.comp_apply, prodLaw, kronEquiv, Equiv.coe_fn_mk]
  rw [sum_seedWeight_trivial h, sum_seedWeight_trivial h',
    sum_seedWeight_trivial (h.kronecker h'), sum_kronecker]
  simp only [seedWeight, trivialCondition, Matrix.kroneckerMap_apply, one_mul]
  rw [div_mul_div_comm]
  congr 1
  ring

/-- **The information of the product factorization** of two nonzero matrices is the sum of the
informations of the two seeds. -/
theorem seedInfo_kronecker (h : IsNonnegFactorization M T U) (h' : IsNonnegFactorization N T' U')
    (hM : 0 < ∑ a, ∑ b, M a b) (hN : 0 < ∑ a', ∑ b', N a' b') :
    seedInfo (trivialCondition (I := I × I') (J := J × J')) (T ⊗ₖ T') (U ⊗ₖ U') =
      seedInfo (trivialCondition (I := I) (J := J)) T U +
        seedInfo (trivialCondition (I := I') (J := J')) T' U' := by
  have hω : ∀ (z : Unit) (a : I) (b : J), 0 ≤ trivialCondition z a b := fun _ _ _ => zero_le_one
  have hω' : ∀ (z : Unit) (a : I') (b : J'), 0 ≤ trivialCondition z a b :=
    fun _ _ _ => zero_le_one
  set P := seedLaw (trivialCondition (I := I) (J := J)) T U with hPdef
  set P' := seedLaw (trivialCondition (I := I') (J := J')) T' U' with hP'def
  have hP : IsDistribution P :=
    isDistribution_seedLaw hω h.1 h.2.1 (by rw [sum_seedWeight_trivial h]; exact hM.ne')
  have hP' : IsDistribution P' :=
    isDistribution_seedLaw hω' h'.1 h'.2.1 (by rw [sum_seedWeight_trivial h']; exact hN.ne')
  have h0 : ∀ x, 0 ≤ (prodLaw P P' ∘ kronEquiv) x := fun x =>
    prodLaw_nonneg hP.1 hP'.1 _
  unfold seedInfo
  rw [seedLaw_kronecker h h', ← hPdef, ← hP'def,
    ← condMutualInfo_prodLaw hP hP' (fun y => (y.2.1, y.2.2.1)) (fun y => y.2.2.2) (fun y => y.1)
      (fun y => (y.2.1, y.2.2.1)) (fun y => y.2.2.2) (fun y => y.1),
    ← condMutualInfo_equiv kronEquiv (prodLaw P P')]
  have e1 := condMutualInfo_congr_left h0
    (X := fun x : Unit × (I × I') × (J × J') × (K × K') => (x.2.1, x.2.2.1))
    (X' := (fun w : (Unit × I × J × K) × (Unit × I' × J' × K') =>
      ((w.1.2.1, w.1.2.2.1), (w.2.2.1, w.2.2.2.1))) ∘ kronEquiv)
    (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    (fun _ => rfl) (fun _ => rfl)
    ((fun w : (Unit × I × J × K) × (Unit × I' × J' × K') => (w.1.2.2.2, w.2.2.2.2)) ∘ kronEquiv)
    ((fun w : (Unit × I × J × K) × (Unit × I' × J' × K') => (w.1.1, w.2.1)) ∘ kronEquiv)
  have e2 := Lemmata.CommonInfoUDISJ.condMutualInfo_congr_cond h0
    (Z := fun x : Unit × (I × I') × (J × J') × (K × K') => x.1)
    (Z' := (fun w : (Unit × I × J × K) × (Unit × I' × J' × K') => (w.1.1, w.2.1)) ∘ kronEquiv)
    (fun u => (u, u)) Prod.fst (fun _ => rfl) (fun _ => rfl)
    (fun x : Unit × (I × I') × (J × J') × (K × K') => (x.2.1, x.2.2.1))
    ((fun w : (Unit × I × J × K) × (Unit × I' × J' × K') => (w.1.2.2.2, w.2.2.2.2)) ∘ kronEquiv)
  exact (e1.trans e2).symm

end Lemmata.InfoNonnegRank

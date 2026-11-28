module

public import Lemmata.FWDualPrices.Proof

@[expose] public section

/-!
# Dual prices for Frank–Wolfe algorithms

Each theorem proves the statement of the result named in its docstring, in the numbering of
arXiv:2101.02087.
-/

namespace Lemmata.FWDualPrices

-- DOCS_BEGIN_MAIN
/-- (2.1): dual prices certify optimality, and `g v = -λb` is complementary slackness. -/
theorem dual_certificate : DualCertificate := Proof.dual_certificate

/-- (2.2): the Frank–Wolfe gap equals the complementarity gap `λ(b - Ax)`. -/
theorem gap_complementarity : GapComplementarity := Proof.gap_complementarity

/-- Observation 2.1: dual prices measure the change of the optimal value under a change of `b`, up
to the Frank–Wolfe gap and the smoothness term `L‖v' - v‖²/2`. -/
theorem dual_price_sensitivity : DualPriceSensitivity := Proof.dual_price_sensitivity

/-- The translated point `x - v + v'` is feasible for `b'` when the tight constraints at `x` are
tight at `v` and the slack constraints have enough slack. -/
theorem translate_feasible : TranslateFeasible := Proof.translate_feasible
-- DOCS_END_MAIN

end Lemmata.FWDualPrices

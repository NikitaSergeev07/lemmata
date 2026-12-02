module

public import Lemmata.ZeroOnePSD.Statement
public import Lemmata.ZeroOnePSD.Proof.Cube
public import Lemmata.ZeroOnePSD.Proof.Polygon

public section

namespace Lemmata.ZeroOnePSD

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
/-- Trace normalization of PSD factorizations. -/
theorem trace_normalization : TraceNormalization := fun _ _ _ h => by
  obtain ⟨A', B', hf, h1, htr⟩ := exists_normalized h
  exact ⟨A', B', hf, h1,
    fun i k l => abs_apply_le_one (hf.1 i) (one_sub_posSemidef hf.1 h1 i) k l, htr⟩

/-- A generating subfamily with multipliers in `[-1, 1]`. -/
theorem bounded_multipliers : BoundedMultipliers := fun w => exists_bounded_multipliers w

/-- Separated points are in convex position. -/
theorem convex_position : ConvexPosition := fun _ _ _ _ hsep i X hi =>
  notMem_convexHull_of_isSeparated hsep i X hi

/-- The counting theorem. -/
theorem counting_theorem : CountingTheorem := fun p a b Δ r 𝒳 hsep h𝒳 =>
  card_le_countingBound p a b Δ r hsep 𝒳 h𝒳

/-- The points of the cube are separated. -/
theorem cube_separated : CubeSeparated := fun n => ⟨cubeNormal, cubeConst, isSeparated_cube n⟩

/-- The points of the parabola are separated. -/
theorem parabola_separated : ParabolaSeparated := fun d =>
  ⟨polyNormal, polyConst, isSeparated_polygon d⟩

/-- Theorem 7: 0/1 polytopes with high semidefinite extension complexity. -/
theorem zeroOne_polytopes : ZeroOnePolytopes := fun n hn => Proof.zeroOne_polytopes_all n hn

/-- 0/1 polytopes with high extension complexity. -/
theorem zeroOne_polytopes_linear : ZeroOnePolytopesLinear := fun n hn => by
  obtain ⟨X, hX, hr⟩ := Proof.zeroOne_polytopes_all n hn
  exact ⟨X, hX, fun r h => (hr r h).trans (xcPSD_le_xc _)⟩

/-- Theorem 8: polygons with integral vertices and high semidefinite extension complexity. -/
theorem integral_polygons : IntegralPolygons := fun d => Proof.integral_polygons_all d
-- DOCS_END_MAIN

end Lemmata.ZeroOnePSD

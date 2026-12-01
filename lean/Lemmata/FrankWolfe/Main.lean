module

public import Lemmata.FrankWolfe.Polytope.Faces
public import Lemmata.FrankWolfe.Statement
public import Lemmata.FrankWolfe.Proof.Interfaces
public import Lemmata.FrankWolfe.Proof.Run
public import Lemmata.FrankWolfe.Proof.StepRules
public import Lemmata.FrankWolfe.Proof.Sequences
public import Lemmata.FrankWolfe.Proof.Scaling
public import Lemmata.FrankWolfe.Proof.UniformlyConvex
public import Lemmata.FrankWolfe.Proof.DualBound
public import Lemmata.FrankWolfe.Proof.Quadratic
public import Lemmata.FrankWolfe.Lp.Dual
public import Lemmata.FrankWolfe.Polytope.ActiveSet

@[expose] public section

/-!
# Frank–Wolfe: the core

Each theorem proves the proposition of the same name in `Statement.lean`. The proofs are in
`Proof/`.
-/

namespace Lemmata.FrankWolfe

-- DOCS_BEGIN_MAIN
/-- The gap inequalities: primal gap ≤ dual gap ≤ Frank–Wolfe gap. -/
theorem gap_inequalities : GapInequalities := Proof.gap_inequalities

/-- The descent lemma for an `L`-smooth function. -/
theorem descent_lemma : DescentLemma := Proof.descent_lemma

/-- Primal progress from smoothness. -/
theorem progress_lemma : ProgressLemma := Proof.progress_lemma

/-- `O(1/t)` convergence for open-loop steps, short steps and exact line search. -/
theorem standard_rate : StandardRate := Proof.standard_rate

/-- `O(1/t)` convergence in a Hilbert space, in the language of gradients. -/
theorem standard_rate_hilbert : StandardRateHilbert := Proof.standard_rate_hilbert

/-- The Farkas lemma for finitely generated cones. -/
theorem farkas_lemma : FarkasLemma := fun G _ hx => farkas G hx

/-- The minimal face of a point of a polytope: exposed, containing the point, and pushable. -/
theorem minimal_face : MinimalFace := fun _ _ hy =>
  ⟨minFace_exposed hy, mem_convexHull_minFace hy, fun _ hv => push_away hy hv⟩
/-- The iterates of a Frank–Wolfe run on a convex set stay in it. -/
theorem fw_run_mem : FWRunMem := Proof.fw_run_mem

/-- The iterates `fwIterates` of an oracle form a Frank–Wolfe run. -/
theorem fwIterates_isFWRun : FWIteratesIsRun := Proof.fwIterates_isFWRun

/-- An `L`-smooth function is `L`-smooth over every set. -/
theorem smoothOn_of_smooth : SmoothOnOfSmooth := Proof.smoothOn_of_smooth

/-- Primal progress of a Frank–Wolfe run for a function that is smooth over the feasible set. -/
theorem run_progress : RunProgress := Proof.run_progress

/-- Scaling from a Hölderian error bound: `h^{1-θ} ‖x - y‖ ≤ μ f'(x)(x - y)` for a nearest
minimizer `y`. -/
theorem heb_scaling : HEBScaling := Proof.heb_scaling

/-- First-order strong convexity on a set. -/
theorem strongConvex_first_order : StrongConvexFirstOrder := Proof.strongConvex_first_order

/-- Strong convexity gives quadratic growth and a `(√(2/μ), 1/2)`-Hölderian error bound. -/
theorem strongConvex_heb : StrongConvexHEB := Proof.strongConvex_heb

/-- Runs with exact line search are short-step runs. -/
theorem els_run_is_short_step_run : ELSRunIsShortStepRun := Proof.els_run_is_short_step_run

/-- Runs with the short step are short-step runs. -/
theorem short_step_is_short_step_run : ShortStepIsShortStepRun :=
  Proof.short_step_is_short_step_run

/-- A weighted active set lies in the hull of its active set, between a Frank–Wolfe vertex and an
away vertex. -/
theorem weighted_state_bounds : WeightedStateBounds := fun _ _ _ _ h =>
  ⟨h.mem_convexHull, h.mem_hull, fun g _ _ hv ha => ⟨h.le_apply g hv, h.apply_le g ha⟩⟩

/-- The Frank–Wolfe step keeps a weighted active set. -/
theorem weighted_state_fw_step : WeightedStateFWStep := fun _ _ _ _ _ _ h hw hγ => h.fw_step hw hγ

/-- The away step keeps a weighted active set. -/
theorem weighted_state_away_step : WeightedStateAwayStep := fun _ _ _ _ _ _ h ha hlt hγ =>
  h.away_step ha hlt hγ

/-- The pairwise step between active vertices keeps a weighted active set. -/
theorem weighted_state_pairwise_step : WeightedStatePairwiseStep := fun _ _ _ _ _ _ _ h ha hs hγ =>
  h.local_step ha hs hγ

/-- Drop-step accounting: at least half of the steps of an active-set method contract. -/
theorem drop_step_accounting : DropStepAccounting := fun _ _ _ hq hstep =>
  ⟨drop_step_count hq hstep, fun hq1 h0 hc => drop_step_geometric hq hq1 h0 hc hstep⟩

/-- One step of a run: progress, primal gap ≤ Frank–Wolfe gap, and step length ≤ diameter. -/
theorem run_step : RunStep := fun _ _ _ _ _ _ hC hconv hdiff hsm hrun _ hxs t =>
  let h := basic_step hC hconv hdiff hsm hrun hxs t
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The open-loop recursion `h_{t+1} ≤ (1 - a/(t + ℓ)) h_t + B/(t + ℓ)²` gives `h_t ≤ M/(t + ℓ)`. -/
theorem openLoop_recursion : OpenLoopRecursion := fun _ _ _ _ _ _ ha haℓ hM hBM hbase hrec =>
  rate_of_openLoop_recursion ha haℓ hM hBM hbase hrec

/-- Co-coercivity of the derivative of a convex smooth function. -/
theorem cocoercivity : Cocoercivity := fun _ _ hconv hsm hL x y => cocoercive hconv hsm hL x y

/-- Scaling from a ball inside the feasible region. -/
theorem ball_scaling_bound : BallScaling := fun _ _ _ _ _ hr hball hv =>
  ⟨ball_scaling hr hball hv, fun _ hx => interior_scaling hr hball hv hx⟩

/-- Scaling over a uniformly convex set. -/
theorem uniformlyConvexSet_scaling : UniformlyConvexSetScaling :=
  fun _ _ _ hUC ψ _ hv hmin _ hx => uniformlyConvex_scaling hUC ψ hv hmin hx

/-- Rules for uniformly convex sets: intersections and scaling. -/
theorem uniformlyConvexSet_rules : UniformlyConvexSetRules :=
  fun _ _ => ⟨fun _ h => isUniformlyConvexSet_sInter h, fun _ _ h hc => h.smul hc⟩

/-- Closed balls of inner product spaces are uniformly convex. -/
theorem innerProduct_ball_uniformlyConvex : InnerProductBallUniformlyConvex :=
  fun c _ hr => uniformlyConvex_closedBall c hr

/-- For convex sets, uniform convexity of order two is strong convexity. -/
theorem uniformlyConvex_ball_inclusion : UniformlyConvexBallInclusion :=
  fun _ _ hC hα => isUniformlyConvexSet_two_iff hC hα

/-- Scaling at relatively interior minimizers under a Hölderian error bound. -/
theorem interior_errorBound_scaling : InteriorErrorBoundScaling :=
  fun _ _ _ _ _ hC hconv hdiff heb hμ hθ hβ hball _ hxs _ hx _ hp =>
    interior_gap hC hconv hdiff heb hμ hθ hβ hball hxs hx hp

/-- Restarts and contractions: the value after the last restart, contracted since. -/
theorem restart_product_bound : RestartProduct := fun _ _ _ S hc hstep t ht => by
  obtain ⟨R, hSR, hRt, hR⟩ := restart_product hc hstep t ht
  by_cases h : R = S
  · subst h
    exact Or.inl (by simpa using hR)
  · exact Or.inr ⟨R, lt_of_le_of_ne hSR (Ne.symm h), hRt, by simpa [h] using hR⟩

/-- Dual-bound accounting for lazy methods: the sublinear rate. -/
theorem dualBound_sublinear : DualBoundSublinear :=
  fun _ _ _ _ _ hQ hh0 h0 hQ0 hc hstep _ hε _ ht =>
    dualBound_sublinear_rate hQ hh0 h0 hQ0 hc hstep hε ht

/-- Dual-bound accounting for lazy methods: the linear rate. -/
theorem dualBound_linear : DualBoundLinear :=
  fun _ _ _ _ _ _ hQ hm hh0 h0 hc hstep _ hε _ ht =>
    dualBound_linear_rate hQ hm hh0 h0 hc hstep hε ht
-- DOCS_END_MAIN

end Lemmata.FrankWolfe

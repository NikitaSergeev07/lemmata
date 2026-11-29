module

public import Lemmata.NesterovExactRate.NAGRelativeAnalyticBase
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Cauchy bounds and Arzela-Ascoli supply holomorphic subsequence extraction on
the prescribed half-strip. The function-space compactness is in the compact-open
topology, NOT the global supremum norm on an unbounded domain. No normal-family
principle is added to the classical interface. -/
noncomputable section
open Filter Set Topology
open scoped Topology
namespace NAGRelative
open FocusedLower

theorem strip_convex (δ : ℝ) : Convex ℝ (strip δ) := by
  simpa only [strip, Set.preimage, Set.mem_Ioo, ← abs_lt] using!
    (convex_Ioo (-δ) δ).linear_preimage Complex.imLm

/-- One closed Cauchy disk at every point of the SAME half-strip. -/
theorem half_strip_closedBall_subset (δ : ℝ) (ζ : ℂ) (hζ : ζ ∈ strip (δ/2)) :
    Metric.closedBall ζ (δ/2) ⊆ strip δ := by
  intro w hw
  have hn : ‖w-ζ‖ ≤ δ/2 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hi : |w.im-ζ.im| ≤ ‖w-ζ‖ := by
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w-ζ)
  have ha : |w.im| ≤ |w.im-ζ.im|+|ζ.im| := by
    simpa only [sub_add_cancel] using abs_add_le (w.im-ζ.im) ζ.im
  change |w.im| < δ
  have hz : |ζ.im| < δ/2 := hζ
  linarith

/-- Uniform complex derivative estimate from the existing full-strip bound. -/
theorem holomorphic_strip_deriv_bound (δ M : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (strip δ)) (hb : ∀ ζ ∈ strip δ, ‖f ζ‖ ≤ M)
    (ζ : ℂ) (hζ : ζ ∈ strip (δ/2)) : ‖deriv f ζ‖ ≤ M/(δ/2) := by
  have hd := half_strip_closedBall_subset δ ζ hζ
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hf.diffContOnCl_ball hd) (fun w hw ↦ hb w (hd (Metric.sphere_subset_closedBall hw)))

theorem holomorphic_strip_lipschitz (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (strip δ))
    (hb : ∀ ζ ∈ strip δ, ‖f ζ‖ ≤ M) :
    LipschitzOnWith ⟨M/(δ/2), by positivity⟩ f (strip (δ/2)) := by
  apply (strip_convex (δ/2)).lipschitzOnWith_of_nnnorm_deriv_le
  · intro ζ hζ
    exact hf.differentiableAt ((strip_geometry_topology δ hδ).1.mem_nhds
      (by have hz : |ζ.im| < δ/2 := hζ; change |ζ.im| < δ; linarith))
  · intro ζ hζ
    exact holomorphic_strip_deriv_bound δ M hδ f hf hb ζ hζ

/-- Locally uniform subsequences for bounded, uniformly Lipschitz continuous maps.
Compactness alone is not used to infer a subsequence: the domain hypotheses
supply a second-countable compact-open function space. -/
theorem bounded_lipschitz_continuousMap_subsequence {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X]
    (F : ℕ → C(X, ℂ)) (K : NNReal) (M : ℝ)
    (hLip : ∀ n, LipschitzWith K (F n)) (hb : ∀ n x, ‖F n x‖ ≤ M) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ f : C(X, ℂ),
      Tendsto (fun n ↦ F (sub n)) atTop (nhds f) := by
  let _ : T2Space (UniformOnFun X ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      ext x
      simp only [mem_sUnion, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨{x}, isCompact_singleton, mem_singleton x⟩)
  have hemb := (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
    (α := X) (β := ℂ)).isClosedEmbedding
  have heq : Equicontinuous (fun g : Set.range F ↦ (g.val : X → ℂ)) := by
    apply (LipschitzWith.uniformEquicontinuous _ K ?_).equicontinuous
    rintro ⟨g, n, rfl⟩
    exact hLip n
  have hc : IsCompact (closure (Set.range F)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ h ↦ h) hemb
      (fun A _ ↦ heq.equicontinuousOn A)
      (fun A _ x _ ↦ ⟨Metric.closedBall 0 M, isCompact_closedBall _ _, by
        rintro g ⟨n, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using hb n x⟩)
  obtain ⟨f, _, sub, hs, ht⟩ := hc.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  exact ⟨sub, hs, f, ht⟩

/-- A proved normal-family implication on the original half-strip. The limit is
only claimed holomorphic there; its extension outside the strip is arbitrary. -/
theorem bounded_holomorphic_strip_subsequence (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (F : ℕ → ℂ → ℂ) (hhol : ∀ n, DifferentiableOn ℂ (F n) (strip δ))
    (hb : ∀ n ζ, ζ ∈ strip δ → ‖F n ζ‖ ≤ M) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (strip (δ/2)) ∧
      TendstoLocallyUniformlyOn (fun n ζ ↦ F (sub n) ζ) Φ atTop (strip (δ/2)) := by
  classical
  let U := strip (δ/2)
  have ho : IsOpen U := (strip_geometry_topology (δ/2) (by positivity)).1
  let _ : LocallyCompactSpace U := ho.locallyCompactSpace
  have hU : U ⊆ strip δ := by
    intro ζ hζ
    have hz : |ζ.im| < δ/2 := hζ
    change |ζ.im| < δ
    linarith
  let C : ℕ → C(U, ℂ) := fun n ↦ ⟨fun ζ ↦ F n ζ, ((hhol n).continuousOn.mono hU).domRestrict⟩
  obtain ⟨sub, hsub, f, ht⟩ := bounded_lipschitz_continuousMap_subsequence C
    ⟨M/(δ/2), by positivity⟩ M
    (fun n ↦ lipschitzOnWith_iff_restrict.mp
      (holomorphic_strip_lipschitz δ M hδ hM (F n) (hhol n) (hb n)))
    (fun n ζ ↦ hb n ζ (hU ζ.property))
  let Φ : ℂ → ℂ := fun ζ ↦ if h : ζ ∈ U then f ⟨ζ, h⟩ else 0
  have hext : (fun ζ : U ↦ Φ ζ) = f := by ext ζ; simp [Φ, ζ.property]
  have hlim : TendstoLocallyUniformlyOn (fun n ζ ↦ F (sub n) ζ) Φ atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simp only [Function.comp_def]
    rw [hext]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  exact ⟨sub, hsub, Φ, hlim.differentiableOn (Eventually.of_forall (fun n ↦
    (hhol (sub n)).mono hU)) ho, hlim⟩

end NAGRelative

end

end Lemmata.NesterovExactRate

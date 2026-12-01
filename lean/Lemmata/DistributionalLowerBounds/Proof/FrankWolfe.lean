module

public import Lemmata.DistributionalLowerBounds.Proof.Bounds
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

/-!
# Frank–Wolfe as a method of the model

Frank–Wolfe asks one paired query per iteration: at the iterate `x_t` it asks `(x_t, ∇f̃(x_t))`,
with the gradient computed from the known objective, and the next iterate is the queried point
moved toward the answer of the linear minimization oracle. Stopping after exactly `T` calls, the
method returns `x_T`. The iterates are convex combinations of feasible points, so they are
feasible, and the fixed-instance bound applies with a trivial seed.
-/

namespace Lemmata.DistributionalLowerBounds

open MeasureTheory Lemmata.FrankWolfe
open scoped Gradient InnerProductSpace

namespace Proof

open DeterministicAdaptiveStrategy

variable {T : ℕ}

/-- The gradient of `f̃` in coordinates. -/
noncomputable def gradCoord (T : ℕ) (L alpha : ℝ) (x : Fin (dim T) → ℝ) : Fin (dim T) → ℝ :=
  WithLp.ofLp (∇ (hardObjective T L alpha) (WithLp.toLp 2 x))

theorem gradCoord_eq (L alpha : ℝ) :
    gradCoord T L alpha = fun x => L • (x - WithLp.ofLp (hardCenter T alpha)) := by
  funext x
  rw [gradCoord, gradient_hardObjective]
  rfl

/-- The next iterate after a recorded call `(q, a)`: the queried point moved toward the answer of
the linear minimization oracle. -/
noncomputable def fwNext (Γ : ℕ → Space T → Space T → ℝ) (t : ℕ)
    (c : PairedQuery (dim T) × PairedAnswer (dim T)) : Fin (dim T) → ℝ :=
  c.1.1 + Γ t (WithLp.toLp 2 c.1.1) (WithLp.toLp 2 c.2.2.2) • (c.2.2.2 - c.1.1)

/-- The iterate after a history of `t` recorded calls. -/
noncomputable def fwIterate (Γ : ℕ → Space T → Space T → ℝ) (t : ℕ)
    (h : List (PairedQuery (dim T) × PairedAnswer (dim T))) : Fin (dim T) → ℝ :=
  match h.getLast? with
  | none => 0
  | some c => fwNext Γ (t - 1) c

/-- Frank–Wolfe in the full-history model. -/
noncomputable def fwStrategy (L alpha : ℝ) (Γ : ℕ → Space T → Space T → ℝ) :
    FullFamilyStrategy (dim T) where
  nextQuery t h := (fwIterate Γ t h, gradCoord T L alpha (fwIterate Γ t h))
  output h := fwIterate Γ h.length h

theorem fwStrategy_nextQuery (L alpha : ℝ) (Γ : ℕ → Space T → Space T → ℝ) (t : ℕ)
    (h : List (PairedQuery (dim T) × PairedAnswer (dim T))) :
    (fwStrategy L alpha Γ).nextQuery t h = (fwIterate Γ t h, gradCoord T L alpha (fwIterate Γ t h)) :=
  rfl

theorem fwStrategy_output (L alpha : ℝ) (Γ : ℕ → Space T → Space T → ℝ)
    (h : List (PairedQuery (dim T) × PairedAnswer (dim T))) :
    (fwStrategy L alpha Γ).output h = fwIterate Γ h.length h :=
  rfl

/-- Stop after exactly `T` calls. -/
def stopAt (T : ℕ) : StopRule (PairedQuery (dim T) × PairedAnswer (dim T)) :=
  fun n _ => decide (n = T)

theorem measurable_fwNext {Γ : ℕ → Space T → Space T → ℝ}
    (hΓ : ∀ t, Measurable fun z : Space T × Space T => Γ t z.1 z.2) (t : ℕ) :
    Measurable (fwNext Γ t) := by
  have hg : Measurable fun c : PairedQuery (dim T) × PairedAnswer (dim T) =>
      Γ t (WithLp.toLp 2 c.1.1) (WithLp.toLp 2 c.2.2.2) :=
    (hΓ t).comp ((WithLp.measurable_toLp 2 _).comp (measurable_fst.comp measurable_fst) |>.prodMk
      ((WithLp.measurable_toLp 2 _).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  unfold fwNext
  exact (measurable_fst.comp measurable_fst).add (hg.smul
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
      (measurable_fst.comp measurable_fst)))

theorem measurable_fwIterate {Γ : ℕ → Space T → Space T → ℝ}
    (hΓ : ∀ t, Measurable fun z : Space T × Space T => Γ t z.1 z.2) (t m : ℕ) :
    Measurable fun z : Fin m → PairedQuery (dim T) × PairedAnswer (dim T) =>
      fwIterate Γ t (List.ofFn z) := by
  cases m with
  | zero =>
    have : (fun z : Fin 0 → PairedQuery (dim T) × PairedAnswer (dim T) =>
        fwIterate Γ t (List.ofFn z)) = fun _ => 0 := by
      funext z
      simp [fwIterate]
    rw [this]
    exact measurable_const
  | succ k =>
    have : (fun z : Fin (k + 1) → PairedQuery (dim T) × PairedAnswer (dim T) =>
        fwIterate Γ t (List.ofFn z)) = fun z => fwNext Γ (t - 1) (z (Fin.last k)) := by
      funext z
      rw [fwIterate, List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]
    rw [this]
    exact (measurable_fwNext hΓ (t - 1)).comp (measurable_pi_apply _)

theorem measurable_stopping {L alpha : ℝ} {Γ : ℕ → Space T → Space T → ℝ}
    (hΓ : ∀ t, Measurable fun z : Space T × Space T => Γ t z.1 z.2) (n : ℕ) :
    MeasurableStoppingStrategy (fun _ : Unit => fwStrategy L alpha Γ) (fun _ => stopAt T) n where
  controller m _ :=
    { query := fun t _ => by
        have hi : Measurable fun z : Unit × (Fin t → PairedQuery (dim T) × PairedAnswer (dim T)) =>
            fwIterate Γ t (List.ofFn z.2) :=
          (measurable_fwIterate hΓ t t).comp measurable_snd
        have hg : Measurable (gradCoord T L alpha) := by
          rw [gradCoord_eq]
          exact (measurable_id.sub measurable_const).const_smul L
        exact hi.prodMk (hg.comp hi)
      output := by
        have h : Measurable fun z : Unit × (Fin m → PairedQuery (dim T) × PairedAnswer (dim T)) =>
            fwIterate Γ m (List.ofFn z.2) :=
          (measurable_fwIterate hΓ m m).comp measurable_snd
        simpa only [fwStrategy_output, List.length_ofFn] using h }
  stop _ _ := measurable_const

/-- Along the transcript of an instance, the method's iterate is the Frank–Wolfe iterate. -/
theorem fwIterate_transcript {L alpha : ℝ} (ha : 0 < alpha) {Γ : ℕ → Space T → Space T → ℝ}
    {π : Equiv.Perm (Fin (dim T))} {x v : ℕ → Space T} (hx0 : x 0 = 0)
    (hv : ∀ t, v t = hardLMO T alpha π (∇ (hardObjective T L alpha) (x t)))
    (hx : ∀ t, x (t + 1) = x t + Γ t (x t) (v t) • (v t - x t)) (t : ℕ) :
    fwIterate Γ t ((fwStrategy L alpha Γ).transcript (recordedOracle (hardOracle T L alpha)) π t) =
      WithLp.ofLp (x t) := by
  induction t with
  | zero => simp [fwIterate, hx0]
  | succ t ih =>
    rw [transcript_succ, fwIterate, List.getLast?_concat]
    simp only [fwNext, recordedOracle, fwStrategy_nextQuery, Nat.add_sub_cancel]
    rw [ih, ((hard_oracle T L alpha ha π).2.2 _)]
    simp only [gradCoord, WithLp.toLp_ofLp]
    rw [← hv t, hx t]
    rfl

theorem frank_wolfe_bound : FrankWolfeLowerBound := by
  intro T L alpha hL ha Γ hΓ hΓ01 x v hx0 hv hx
  have hsets := hard_sets T alpha ha
  have horacle := hard_oracle T L alpha ha
  have hvmem : ∀ π t, v π t ∈ hardSet T alpha π := fun π t => by
    rw [hv]
    exact ((horacle π).1 _).1
  have hmem : ∀ π t, x π t ∈ hardSet T alpha π := by
    intro π t
    induction t with
    | zero =>
      rw [hx0, mem_hardSet_iff]
      simp only [WithLp.ofLp_zero, smul_zero, coordinateEnergy, Pi.zero_apply, abs_zero, mul_zero,
        add_zero]
      norm_num
      exact sq_nonneg _
    | succ t ih =>
      have h01 := hΓ01 t (x π t) (v π t)
      have hc := (hsets π).2.1 ih (hvmem π t) (sub_nonneg.2 h01.2) h01.1 (by ring)
      rw [hx]
      convert hc using 1
      module
  refine ⟨fun π => ⟨(hmem π 0), fun t => ⟨hvmem π t, fun y hy => ?_, hΓ01 _ _ _, hx π t⟩⟩,
    fun xStar hxStar => ?_⟩
  · -- the oracle answer minimizes the derivative
    have hlin := ((horacle π).1 (∇ (hardObjective T L alpha) (x π t))).2 y hy
    rw [← hv π t] at hlin
    have hd : ∀ w, fderiv ℝ (hardObjective T L alpha) (x π t) w =
        ⟪∇ (hardObjective T L alpha) (x π t), w⟫_ℝ := fun w => by
      rw [fderiv_hardObjective, gradient_hardObjective, real_inner_smul_left]
      simp [inner_sub_left]
    rw [hd, hd]
    exact hlin
  · -- the fixed-instance bound for the deterministic method
    have hrun : ∀ π, (fwStrategy L alpha Γ).stoppedRun (stopAt T)
        (recordedOracle (hardOracle T L alpha)) π = WithLp.ofLp (x π T) := fun π => by
      have hstop : FirstStop (stopAt T) T
          ((fwStrategy L alpha Γ).transcript (recordedOracle (hardOracle T L alpha)) π T) :=
        ⟨by simp [stopAt], fun k hk => by simp [stopAt, hk.ne]⟩
      rw [stoppedRun_of_firstStop _ _ _ _ T hstop, run]
      simp only [fwStrategy_output, transcript_length]
      exact fwIterate_transcript ha (hx0 π) (hv π) (hx π) T
    have hbudget : ∀ (seed : Unit) π, (fwStrategy L alpha Γ).callCount (stopAt T)
        (recordedOracle (hardOracle T L alpha)) π ≤ (T : WithTop ℕ) := fun _ π => by
      rw [callCount_le_iff]
      exact ⟨T, le_rfl, by simp [stopAt]⟩
    have hfeas : ∀ (seed : Unit) π, WithLp.toLp 2 ((fwStrategy L alpha Γ).stoppedRun (stopAt T)
        (recordedOracle (hardOracle T L alpha)) π) ∈ hardSet T alpha π := fun _ π => by
      rw [hrun]
      exact hmem π T
    have h := fixed_bounds (Measure.dirac ()) T L alpha hL ha (fun _ => fwStrategy L alpha Γ)
      (fun _ => stopAt T) (measurable_stopping hΓ T) hbudget hfeas xStar hxStar
    dsimp only at h
    obtain ⟨⟨π, hπ⟩, -⟩ := h
    refine ⟨π, ?_⟩
    rw [integral_dirac, hrun] at hπ
    simpa using hπ

end Proof

end Lemmata.DistributionalLowerBounds

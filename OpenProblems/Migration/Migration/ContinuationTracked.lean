import Migration.ContinuationHorizon
import Migration.ContinuationPhysical
import Migration.QuarterFirstPhysical

/-! The first verified trajectory has all spatial jets required for continuation.
Its initial phase uses the projected, rotated and translated reference immersion. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngularReality Weighted
set_option maxHeartbeats 1200000

private theorem tracked_re_jet (f : ℝ → ℂ) (s : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun u => (f u).re) = (fun u => (iteratedDeriv j f u).re) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext u
    have smoothJet (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k f) := by
      induction k with
      | zero => simpa using s
      | succ k step => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp step).2
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      (((smoothJet j).differentiable (by simp) u).hasDerivAt)).deriv

theorem Tracked.path {z : Spectrum width} (tr : Tracked z) : PhasePath width (θ z) := by
  let g := fun s => (phase s:ℂ)
  have pg : Function.Periodic g PhysicalModes.period :=
    fun s => congrArg Complex.ofReal (phase_periodic s)
  have sg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp phase_smooth
  let d := phaseData g pg (sg.of_le (by decide))
  let P := projIcc 0 width width_pos.le
  have cp : Continuous P := continuous_projIcc
  have mx := all_moments width_pos d z (smooth_data_moments g pg sg) tr.fixed
  have ma (j : ℕ) : HasMoment j (Field.angleSpectrum z) := (mx j).multiplier _ _
  obtain ⟨smooth,jets⟩ := field_jets ma
  have rep (t : Icc (0:ℝ) width) :
      Field.field (Field.angleSpectrum z) t = reconstructedAngle z t :=
    funext (Field.angle_field z t)
  simp only [rep] at smooth jets
  obtain ⟨_,realV,_,cs,_,_,_⟩ :=
    Field.real_on_interval width_pos phase phase_periodic phase_smooth z tr.fixed
  refine ⟨fun t => Complex.reCLM.contDiff.comp (smooth (P t)),
    fun t => (nativePhase_regular width_pos z realV cs t).2.2, ?_,
    tr.native.2.2.2.2.1.angleRate⟩
  intro j
  have c := Complex.continuous_re.comp
    ((jets j).comp ((cp.comp continuous_fst).prodMk continuous_snd))
  apply c.congr
  intro w
  exact (congrFun (tracked_re_jet _ (smooth (P w.1)) j) w.2).symm

theorem label_curve_periodic : Function.Periodic (curve ∘ label) PhysicalModes.period := by
  intro x
  simp only [Function.comp_apply,label_regular.2.2.2]
  exact ExactInitial.periodic _

theorem Tracked.velocity_start {z : Spectrum width} (tr : Tracked z) (s : ℝ) :
    HasDerivAt (curve ∘ label) ((launchRadius:ℂ) * direction (θ z 0 s)) s := by
  rw [tr.native.1]
  exact initial_tangent s

theorem Tracked.closedAngle {z : Spectrum width} (tr : Tracked z) :
    ClosedAngle launchRadius phase := by
  have hc := tr.path.closed_start label_curve_periodic tr.velocity_start
  simpa only [ClosedAngle,density,metric_launch,tr.native.1] using hc

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Tracked.path
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Tracked.closedAngle

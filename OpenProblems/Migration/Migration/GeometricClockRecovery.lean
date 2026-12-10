import Migration.MaterialClosedTimeOrbit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.OneSided.Realization
open Flow NativeGauge PhysicalModes GeometricRate

variable {a b:ℝ} {D:ClosedMaterial a b} {ab:a<b} {φ:ℝ→ℝ} (R:Realization D ab φ)

abbrev duration := Clock.elapsed (physicalRadius R.F a b) a b
def metricAt (τ:ℝ) := physicalRadius R.F a b (R.clock τ)
def positionAt (τ x:ℝ) := R.F.position (unfoldTime a b (R.clock τ)) x
def phaseAt (τ:ℝ) (x:ℝ) := ((R.c.extend R.positive τ) x).re

theorem radius_continuous : Continuous (physicalRadius R.F a b) := by
  have cr:Continuous (radius R.F):=continuousOn_univ.mp
    (show ContDiffOn ℝ ∞ (radius R.F) univ from joint_smooth_time_slice R.F.speed_joint_smooth 0).continuousOn
  exact cr.comp (unfold_continuous a b)

theorem metric_continuous : Continuous R.metricAt := R.radius_continuous.comp R.continuous_clock
theorem metric_positive (τ:ℝ) : 0<R.metricAt τ := radius_pos R.F (mem_univ _)

theorem position_continuous (x:ℝ) : Continuous (fun τ=>R.positionAt τ x) := by
  have ct:Continuous (fun u=>R.F.position u x):=continuousOn_univ.mp
    (joint_smooth_time_slice R.F.joint_smooth x).continuousOn
  exact ct.comp ((unfold_continuous a b).comp R.continuous_clock)

theorem inside {τ:ℝ} (ht:τ∈Ioo 0 R.duration) : R.clock τ∈Ioo a b := by
  obtain ⟨bounds,i⟩:=R.inverse_clock τ (Ioo_subset_Icc_self ht)
  constructor
  · refine lt_of_le_of_ne bounds.1 (fun e=>ht.1.ne ?_)
    calc 0=Clock.elapsed (physicalRadius R.F a b) a a := by simp [Clock.elapsed]
         _=_ := (congrArg (Clock.elapsed (physicalRadius R.F a b) a) e).trans i
  · exact lt_of_le_of_ne bounds.2 (fun e=>ht.2.ne (i.symm.trans (congrArg (Clock.elapsed _ a) e)))

/-- The inverse-clock field in the geometric realization determines its
own derivative on the open native interval. -/
theorem clock_rate {τ:ℝ} (ht:τ∈Ioo 0 R.duration) :
    HasDerivAt R.clock (R.metricAt τ^4) τ := by
  let r:=physicalRadius R.F a b
  have pos (t:ℝ):0<r t:=radius_pos R.F (mem_univ _)
  have inv : ∀ᶠ y in 𝓝 τ,Clock.elapsed r a (R.clock y)=y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact (R.inverse_clock _ (Ioo_subset_Icc_self hy)).2
  change HasDerivAt R.clock (r (R.clock τ)^4) τ
  simpa only [inv_inv] using HasDerivAt.of_local_left_inverse R.continuous_clock.continuousAt
    (Clock.elapsed_deriv r R.radius_continuous pos a (R.clock τ))
    (inv_ne_zero (pow_ne_zero 4 (pos _).ne')) inv

theorem phase_eq {τ:ℝ} (ht:τ∈Icc 0 R.duration) (x:ℝ) :
    R.phaseAt τ x=(R.c.angle ⟨τ,ht⟩ x).re := by
  simp only [phaseAt,SmoothSlab.extend,projIcc_of_mem R.positive.le ht]

theorem phase_smooth {τ:ℝ} (ht:τ∈Icc 0 R.duration) : ContDiff ℝ 4 (R.phaseAt τ) := by
  rw [show R.phaseAt τ=fun x=>(R.c.angle ⟨τ,ht⟩ x).re from funext (R.phase_eq ht)]
  exact Complex.reCLM.contDiff.comp (R.c.smooth _)

theorem lift_at {τ:ℝ} (ht:τ∈Icc 0 R.duration) (x:ℝ) :
    tangent ((physical R.F ab).position (R.clock τ)) x=direction (R.phaseAt τ x) := by
  rw [R.phase_eq ht]
  exact R.actual_tangent ⟨τ,ht⟩ x

theorem physical_uniform : Uniform (physical R.F ab) :=
  fun t _=>R.uniform (unfoldTime a b t) (mem_univ _)

end MigrationGeometry.RestartDuhamel.OneSided.Realization
#print axioms MigrationGeometry.RestartDuhamel.OneSided.Realization.clock_rate

import Migration.MaterialAngleSampling
import Migration.MaterialInitialAngle
import Migration.MaterialNativeClock

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialAngle
open Flow PhysicalModes GeometricRate

/-- The initial periodic tangent angle of a uniformly parametrized elastic immersion
determines a closed native-time slab satisfying the Fourier Picard equation. -/
theorem fixed_from_clock {J:Set ℝ} (D:SmoothPeriodicImmersion J) (conn:OrdConnected J)
    {a b:ℝ} (ha:a∈J) (hb:b∈J) (ab:a<b)
    (flow:D.HasElasticNormalVelocity) (uniform:NativeGauge.Uniform D) (perD:D.period=Field.period)
    (mean0:∀t∈J,NativeGauge.mean D (D.frameTangential t)=0) {φ:ℝ→ℝ}
    (diff:Differentiable ℝ φ) (lift:∀s,tangent (D.position a) s=direction (φ s))
    (per:Function.Periodic φ D.period) :
    let h:=MaterialClock.elapsed D a b
    ∃hh:0<h,∃clock:ℝ→ℝ,∃c:SmoothSlab h,Continuous clock ∧ clock 0=a ∧ clock h=b ∧
      (∀τ∈Icc 0 h,clock τ∈Icc a b ∧ MaterialClock.elapsed D a (clock τ)=τ) ∧
      (∀τ:Icc (0:ℝ) h,∀s,c.angle τ s=(angle D a (φ 0) (clock τ.val) s:ℂ)) ∧
      (∀s,c.angle ⟨0,le_rfl,hh.le⟩ s=(φ s:ℂ)) ∧ picard hh (c.initialData hh) c.spectrum=c.spectrum := by
  let h:=MaterialClock.elapsed D a b
  obtain ⟨hh,clock,cc,cl0,clb,samples,rate⟩ := MaterialClock.exists_inverse D conn ha hb ab
  have inside (τ:ℝ) (ht:τ∈Icc 0 h) : clock τ∈J :=
    conn.out ha hb (samples τ ht).1
  let θ:=angle D a (φ 0)
  have sm := angle_smooth D conn ha (φ 0)
  have tz := zero_of_initial_periodic D ha diff lift per
  have tp (r:ℝ) (hr:r∈J) : Function.Periodic (θ r) PhysicalModes.period := by
    change Function.Periodic (angle D a (φ 0) r) Field.period
    rw [←perD]
    exact angle_periodic D conn ha hr (φ 0) tz
  let c:SmoothSlab h := sampledSlab D.time_open θ sm tp clock cc inside
  have values (τ:Icc (0:ℝ) h) (s:ℝ) : c.angle τ s=(θ (clock τ.val) s:ℂ) := rfl
  have ts (r:ℝ) (hr:r∈J) : ContDiff ℝ ∞ (θ r) := by
    apply joint_smooth_space_slice (I:=J) (f:=θ) _ hr
    convert sm using 1
    funext ⟨u,s⟩
    rfl
  let G:NativeGauge.GaugedLaunch c hh := {
    J:=J, D:=D, flow:=flow, uniform:=uniform, period_eq:=perD, θ:=θ,
    lift:=fun _ hr s=>angle_lifts D conn ha (lift 0) hr s,
    clock:=clock, inside:=fun τ ht=>inside τ (Ioo_subset_Icc_self ht),
    values:=by
      intro τ ht
      funext s
      unfold SmoothSlab.extend
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      exact values _ _,
    angleTime:=fun τ ht s=>(angle_time D conn ha (inside τ (Ioo_subset_Icc_self ht)) (φ 0) s).differentiableAt,
    angleSpace:=fun τ ht=>(ts _ (inside τ (Ioo_subset_Icc_self ht))).of_le (m:=4) (by decide),
    clockRate:=rate, zeroTangential:=fun τ ht=>mean0 _ (inside τ (Ioo_subset_Icc_self ht)) }
  refine ⟨hh,clock,c,cc,cl0,clb,samples,values,?_,G.fixed⟩
  intro s
  rw [values]
  change (angle D a (φ 0) (clock 0) s:ℂ)=(φ s:ℂ)
  rw [cl0,angle_at_launch D ha diff lift]

end MigrationGeometry.RestartDuhamel.MaterialAngle
#print axioms MigrationGeometry.RestartDuhamel.MaterialAngle.fixed_from_clock

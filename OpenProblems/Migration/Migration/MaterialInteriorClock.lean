import Migration.MaterialFixedFromClock

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialAngle
open Flow PhysicalModes GeometricRate

/-- Restrict the smoothness and immersion witnesses to an open time subdomain,
retaining the same total position map and its ambient derivatives. -/
def onTime {J K:Set ℝ} (D:SmoothPeriodicImmersion J) (o:IsOpen K)
    (sub:K⊆J) : SmoothPeriodicImmersion K where
  time_open:=o
  period:=D.period
  period_pos:=D.period_pos
  position:=D.position
  joint_smooth:=D.joint_smooth.mono (fun _ hz=>⟨sub hz.1,hz.2⟩)
  periodic:=fun _ ht=>D.periodic _ (sub ht)
  immersion:=fun _ ht=>D.immersion _ (sub ht)

/-- On a closed physical interval with the elastic velocity law on its interior, the initial tangent angle
determines a closed native-time slab satisfying the Fourier Picard equation. -/
theorem fixed_from_clock_interior {J:Set ℝ} (D:SmoothPeriodicImmersion J) (conn:OrdConnected J)
    {a b:ℝ} (ha:a∈J) (hb:b∈J) (ab:a<b)
    (flow:∀t∈Ioo a b,∀s,D.frameNormal t s= -force (D.position t) s)
    (uniform:∀t∈Ioo a b,∀s,speed (D.position t) s=NativeGauge.radius D t) (perD:D.period=Field.period)
    (mean0:∀t∈Ioo a b,NativeGauge.mean D (D.frameTangential t)=0) {φ:ℝ→ℝ}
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
  let E := onTime D isOpen_Ioo (show Ioo a b⊆J from fun _ ht=>conn.out ha hb (Ioo_subset_Icc_self ht))
  have interior (τ:ℝ) (ht:τ∈Ioo 0 h) : clock τ∈Ioo a b := by
    obtain ⟨bounds,inv⟩:=samples τ (Ioo_subset_Icc_self ht)
    constructor
    · refine lt_of_le_of_ne bounds.1 fun eq=>ht.1.ne ?_
      calc 0 = MaterialClock.elapsed D a a := by simp [MaterialClock.elapsed]
           _ = MaterialClock.elapsed D a (clock τ) := congrArg (MaterialClock.elapsed D a) eq
           _ = τ := inv
    · exact lt_of_le_of_ne bounds.2 fun eq=>ht.2.ne (inv.symm.trans (congrArg (MaterialClock.elapsed D a) eq))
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
    J:=Ioo a b, D:=E, flow:=flow, uniform:=uniform, period_eq:=perD, θ:=θ,
    lift:=fun _ hr s=>angle_lifts D conn ha (lift 0) (conn.out ha hb (Ioo_subset_Icc_self hr)) s,
    clock:=clock, inside:=interior,
    values:=by
      intro τ ht
      funext s
      unfold SmoothSlab.extend
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      exact values _ _,
    angleTime:=fun τ ht s=>(angle_time D conn ha (inside τ (Ioo_subset_Icc_self ht)) (φ 0) s).differentiableAt,
    angleSpace:=fun τ ht=>(ts _ (inside τ (Ioo_subset_Icc_self ht))).of_le (m:=4) (by decide),
    clockRate:=rate, zeroTangential:=fun τ ht=>mean0 _ (interior τ ht) }
  refine ⟨hh,clock,c,cc,cl0,clb,samples,values,?_,G.fixed⟩
  intro s
  rw [values]
  change (angle D a (φ 0) (clock 0) s:ℂ)=(φ s:ℂ)
  rw [cl0,angle_at_launch D ha diff lift]

end MigrationGeometry.RestartDuhamel.MaterialAngle
#print axioms MigrationGeometry.RestartDuhamel.MaterialAngle.fixed_from_clock_interior

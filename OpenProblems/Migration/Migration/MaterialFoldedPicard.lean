import Migration.MaterialUnfoldedCurve
import Migration.MaterialContinuousClock

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.OneSided
open Flow MaterialAngle PhysicalModes GeometricRate

def physicalRadius (F:SmoothPeriodicImmersion (univ:Set ℝ)) (a b t:ℝ) :=
  NativeGauge.radius F (unfoldTime a b t)

/-- The actual closed-interval spectrum of a folded, normalized material
family satisfies the native integral equation on the full time interval. -/
theorem folded_picard (F:SmoothPeriodicImmersion (univ:Set ℝ)) {a b:ℝ} (ab:a<b)
    (weighted:∀u∈Ioo 0 Real.pi,∀x,F.frameNormal u x=((b-a)*Real.sin u/2)*(-force (F.position u) x))
    (uniform:NativeGauge.Uniform F) (period_eq:F.period=Field.period)
    (zero:∀u,NativeGauge.mean F (F.frameTangential u)=0)
    {φ:ℝ→ℝ} (diff:Differentiable ℝ φ) (lift:∀s,tangent (F.position 0) s=direction (φ s))
    (per:Function.Periodic φ F.period) :
    let h:=Clock.elapsed (physicalRadius F a b) a b
    ∃hh:0<h,∃clock:ℝ→ℝ,∃c:SmoothSlab h,Continuous clock ∧ clock 0=a ∧ clock h=b ∧
      (∀τ∈Icc 0 h,clock τ∈Icc a b ∧ Clock.elapsed (physicalRadius F a b) a (clock τ)=τ) ∧
      (∀τ:Icc (0:ℝ) h,∀s,tangent (F.position (unfoldTime a b (clock τ.val))) s=direction ((c.angle τ s).re)) ∧
      (∀s,c.angle ⟨0,le_rfl,hh.le⟩ s=(φ s:ℂ)) ∧ picard hh (c.initialData hh) c.spectrum=c.spectrum := by
  let R:=physicalRadius F a b
  let h:=Clock.elapsed R a b
  have cr:Continuous (NativeGauge.radius F) := continuousOn_univ.mp
    (show ContDiffOn ℝ ∞ (NativeGauge.radius F) univ from joint_smooth_time_slice F.speed_joint_smooth 0).continuousOn
  have cR:Continuous R := cr.comp (unfold_continuous a b)
  obtain ⟨hh,clock,cc,cs,ce,inverse,rate⟩:=Clock.exists_inverse R cR
    (fun _=>NativeGauge.radius_pos F (mem_univ _)) ab
  have interior (τ:ℝ) (ht:τ∈Ioo 0 h) : clock τ∈Ioo a b := by
    obtain ⟨bounds,inv⟩:=inverse τ (Ioo_subset_Icc_self ht)
    constructor
    · refine lt_of_le_of_ne bounds.1 fun eq=>ht.1.ne ?_
      calc 0 = Clock.elapsed R a a := by simp [Clock.elapsed]
           _ = Clock.elapsed R a (clock τ) := congrArg (Clock.elapsed R a) eq
           _ = τ := inv
    · exact lt_of_le_of_ne bounds.2 fun eq=>ht.2.ne (inv.symm.trans (congrArg (Clock.elapsed R a) eq))
  let θ:=angle F 0 (φ 0)
  have sm:=angle_smooth F (inferInstance : OrdConnected (univ:Set ℝ)) (mem_univ 0) (φ 0)
  have tz:=zero_of_initial_periodic F (mem_univ 0) diff lift per
  have periodic (r:ℝ) (_hr:r∈(univ:Set ℝ)) : Function.Periodic (θ r) PhysicalModes.period := by
    change Function.Periodic (angle F 0 (φ 0) r) Field.period
    rw [←period_eq]
    exact angle_periodic F inferInstance (mem_univ 0) (mem_univ r) _ tz
  let q:=unfoldTime a b
  let c:SmoothSlab h:=sampledSlab isOpen_univ θ sm periodic (q ∘ clock)
    ((unfold_continuous a b).comp cc) (fun _ _=>mem_univ _)
  have values (τ:Icc (0:ℝ) h) (s:ℝ) : c.angle τ s=(θ (q (clock τ.val)) s:ℂ) := rfl
  let E:=physical F ab
  let G:NativeGauge.GaugedLaunch c hh := {
    J:=Ioo a b,D:=E,flow:=physical_elastic F ab weighted,
    uniform:=fun t _=>uniform (q t) (mem_univ _),period_eq:=period_eq,
    θ:=fun t=>θ (q t),
    lift:=fun t _ s=>angle_lifts F inferInstance (mem_univ 0) (lift 0) (mem_univ (q t)) s,
    clock:=clock,inside:=interior,values:=by
      intro τ ht
      funext s
      unfold SmoothSlab.extend
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      exact values _ _,
    angleTime:=by
      intro τ ht s
      have du:=((unfold_smooth ab).differentiableOn (by simp) _ (interior τ ht)).differentiableAt
        (isOpen_Ioo.mem_nhds (interior τ ht))
      exact (angle_time F inferInstance (mem_univ 0) (mem_univ (q (clock τ))) (φ 0) s).differentiableAt.comp _ du,
    angleSpace:=by
      intro τ _
      apply (joint_smooth_space_slice (I:=(univ:Set ℝ)) (f:=θ) _ (mem_univ (q (clock τ)))).of_le (m:=4) (by decide)
      convert sm using 1
      funext ⟨u,s⟩
      rfl,
    clockRate:=rate, zeroTangential:=fun τ ht=>physical_mean F ab zero (interior τ ht) }
  refine ⟨hh,clock,c,cc,cs,ce,inverse,?_,?_,G.fixed⟩
  · intro τ s
    rw [values,Complex.ofReal_re]
    exact angle_lifts F inferInstance (mem_univ 0) (lift 0) (mem_univ _) s
  · intro s
    rw [values]
    change (angle F 0 (φ 0) (unfoldTime a b (clock 0)) s:ℂ)=(φ s:ℂ)
    rw [cs,unfold_start ab,angle_at_launch F (mem_univ 0) diff lift]

end MigrationGeometry.RestartDuhamel.OneSided
#print axioms MigrationGeometry.RestartDuhamel.OneSided.folded_picard

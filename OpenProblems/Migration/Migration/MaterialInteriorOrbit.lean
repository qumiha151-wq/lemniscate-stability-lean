import Migration.MaterialInteriorGauge

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.MaterialOrbit.Forward
open Flow MaterialAngle MaterialGauge GeometricRate PhysicalModes
variable {J : Set ℝ} (D : SmoothPeriodicImmersion J)

/-- Physical and Fourier descriptions of the same moving curve on a closed
interval. The input angle is expressed in the original material labels. -/
structure Realization (a b : ℝ) (φ : ℝ→ℝ) where
  C : SmoothPeriodicImmersion J
  period_eq : C.period=PhysicalModes.period
  normalFlow : ∀t∈Ioo a b,∀x,C.frameNormal t x= -force (C.position t) x
  uniform : NativeGauge.Uniform C
  mean_zero : ∀t∈J,NativeGauge.mean C (C.frameTangential t)=0
  metric : ∀t,∀ht:t∈J,∀x,speed (C.position t) x=(D.materialSlice ht).length/PhysicalModes.period
  same_image : ∀t∈J,range (C.position t)=range (D.position t)
  initial_position : ∀x,C.position a x=D.position a (uniformLabel D PhysicalModes.period a x)
  positive : 0<MaterialClock.elapsed C a b
  clock : ℝ→ℝ
  continuous_clock : Continuous clock
  start : clock 0=a
  finish : clock (MaterialClock.elapsed C a b)=b
  inverse_clock : ∀τ∈Icc 0 (MaterialClock.elapsed C a b),
    clock τ∈Icc a b ∧ MaterialClock.elapsed C a (clock τ)=τ
  c : SmoothSlab (MaterialClock.elapsed C a b)
  actual_tangent : ∀τ:Icc 0 (MaterialClock.elapsed C a b),∀s,
    tangent (C.position (clock τ.val)) s=direction ((c.angle τ s).re)
  initial_angle : ∀s,c.angle ⟨0,le_rfl,positive.le⟩ s=
    (φ (uniformLabel D PhysicalModes.period a s):ℂ)
  fixed : picard positive (c.initialData positive) c.spectrum=c.spectrum

/-- Given a smooth immersion extension across both endpoints, a material
flow satisfying the normal law only on the open interval yields a native
Fourier solution, including its exact initial lift in the new labels. -/
theorem of_initial_angle (conn : OrdConnected J) {a b : ℝ} (ha : a∈J) (hb : b∈J)
    (ab : a<b) (flow : ∀t∈Ioo a b,∀x,D.frameNormal t x= -force (D.position t) x) {φ : ℝ→ℝ} (diff : Differentiable ℝ φ)
    (lift : ∀s,tangent (D.position a) s=direction (φ s)) (per : Function.Periodic φ D.period) :
    Nonempty (Realization D a b φ) := by
  obtain ⟨C,hp,fc,unif,zero,speedC,imageC,startC,_⟩:=
    normalized_interior D isOpen_Ioo (fun _ ht=>conn.out ha hb (Ioo_subset_Icc_self ht)) flow conn ha
  let Q:=uniformMap D PhysicalModes.period_pos
  let ψ:=φ ∘ (uniformLabel D PhysicalModes.period a)
  have initial : C.position a=Q.reparam.position a := funext startC
  have dp : Differentiable ℝ ψ := diff.comp (fun x=>
    (uniformLabel_deriv D ha PhysicalModes.period x).differentiableAt)
  have lifts (s : ℝ) : tangent (C.position a) s=direction (ψ s) := by
    rw [initial,Q.tangent_eq ha]
    exact lift _
  have peri : Function.Periodic ψ C.period := by
    intro s
    change φ (uniformLabel D PhysicalModes.period a (s+C.period))=φ _
    rw [hp,uniformLabel_period D ha PhysicalModes.period_pos,per]
  obtain ⟨hh,clock,c,cc,cs,ce,inv,ang,launch,fixed⟩:=
    fixed_from_clock_interior C conn ha hb ab fc
      (fun t ht=>unif t (conn.out ha hb (Ioo_subset_Icc_self ht))) hp
      (fun t ht=>zero t (conn.out ha hb (Ioo_subset_Icc_self ht))) dp lifts peri
  refine ⟨⟨C,hp,fc,unif,zero,speedC,imageC,startC,hh,clock,cc,cs,ce,inv,c,?_,launch,fixed⟩⟩
  intro τ s
  rw [ang,Complex.ofReal_re]
  exact angle_lifts C conn ha (lifts 0) ((conn.out ha hb) (inv _ τ.property).1) s

/-- Zero total signed turning on the initial slice suffices to construct
both the initial periodic angle and a Fourier realization. -/
theorem of_zero_turning (conn : OrdConnected J) {a b : ℝ} (ha : a∈J) (hb : b∈J)
    (ab : a<b) (flow : ∀t∈Ioo a b,∀x,D.frameNormal t x= -force (D.position t) x)
    (zero : (∫s in 0..D.period,density D a s)=0) :
    ∃φ:ℝ→ℝ,Function.Periodic φ D.period ∧
      (∀x,tangent (D.position a) x=direction (φ x)) ∧ Nonempty (Realization D a b φ) := by
  obtain ⟨θ,sm,pe,li⟩:=exists_periodic_lift D conn ha zero
  exact ⟨θ a,pe a ha,li a ha,of_initial_angle D conn ha hb ab flow
    ((joint_smooth_space_slice sm ha).differentiable (by simp)) (li a ha) (pe a ha)⟩

end MigrationGeometry.RestartDuhamel.MaterialOrbit.Forward
#print axioms MigrationGeometry.RestartDuhamel.MaterialOrbit.Forward.of_initial_angle
#print axioms MigrationGeometry.RestartDuhamel.MaterialOrbit.Forward.of_zero_turning

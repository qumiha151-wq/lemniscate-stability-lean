import Migration.MaterialFoldGauge
import Migration.MaterialFoldedPicard

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.OneSided
open Flow MaterialGauge MaterialAngle GeometricRate PhysicalModes

variable {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b)

/-- A Fourier solution on the full prescribed native slab, together with
the physical immersion that it represents, including both endpoint slices. -/
structure Realization (φ:ℝ→ℝ) where
  F : SmoothPeriodicImmersion (univ:Set ℝ)
  period_eq : F.period=PhysicalModes.period
  uniform : NativeGauge.Uniform F
  normal_law : (physical F ab).HasElasticNormalVelocity
  zero_mean : ∀t∈Ioo a b,NativeGauge.mean (physical F ab) ((physical F ab).frameTangential t)=0
  metric : ∀t∈Icc a b,∀x,speed (F.position (unfoldTime a b t)) x=
    (∫u in 0..D.period,speed (D.position t) u)/PhysicalModes.period
  same_image : ∀t∈Icc a b,range (F.position (unfoldTime a b t))=range (D.position t)
  initial_position : ∀x,F.position 0 x=D.position a (uniformLabel (folded D ab.le) PhysicalModes.period 0 x)
  positive : 0<Clock.elapsed (physicalRadius F a b) a b
  clock : ℝ→ℝ
  continuous_clock : Continuous clock
  start : clock 0=a
  finish : clock (Clock.elapsed (physicalRadius F a b) a b)=b
  inverse_clock : ∀τ∈Icc 0 (Clock.elapsed (physicalRadius F a b) a b),
    clock τ∈Icc a b ∧ Clock.elapsed (physicalRadius F a b) a (clock τ)=τ
  c : SmoothSlab (Clock.elapsed (physicalRadius F a b) a b)
  actual_tangent : ∀τ:Icc 0 (Clock.elapsed (physicalRadius F a b) a b),∀s,
    tangent (F.position (unfoldTime a b (clock τ.val))) s=direction ((c.angle τ s).re)
  initial_angle : ∀s,c.angle ⟨0,le_rfl,positive.le⟩ s=
    (φ (uniformLabel (folded D ab.le) PhysicalModes.period 0 s):ℂ)
  fixed : picard positive (c.initialData positive) c.spectrum=c.spectrum

/-- One-sided smoothness and the elastic normal velocity on the open
interval suffice. No extended physical flow or extended immersion is input. -/
theorem of_initial_angle (flow:D.Elastic) {φ:ℝ→ℝ} (diff:Differentiable ℝ φ)
    (lift:∀s,tangent (D.position a) s=direction (φ s)) (per:Function.Periodic φ D.period) :
    Nonempty (Realization D ab φ) := by
  let A:=folded D ab.le
  let w:=fun u:ℝ=>(b-a)*Real.sin u/2
  have startA : A.position 0=D.position a := by change D.position (foldTime a b 0)=_;rw [fold_start]
  obtain ⟨F,hp,wt,un,zero,metricF,image,launch,_⟩:=
    normalized_weighted A (K:=Ioo 0 Real.pi) (subset_univ _) w
      (fun _ hu=>folded_force D ab flow hu) inferInstance (mem_univ 0)
  let Q:=uniformMap A PhysicalModes.period_pos
  let ψ:=φ ∘ uniformLabel A PhysicalModes.period 0
  have init : F.position 0 = Q.reparam.position 0 := funext launch
  have dp:Differentiable ℝ ψ := diff.comp (fun x=>
    (uniformLabel_deriv A (mem_univ 0) PhysicalModes.period x).differentiableAt)
  have lifts (s:ℝ) : tangent (F.position 0) s=direction (ψ s) := by
    rw [init,Q.tangent_eq (mem_univ 0),Function.comp_apply,startA]
    exact lift _
  have pe : Function.Periodic ψ F.period := by
    intro s
    change φ (uniformLabel A PhysicalModes.period 0 (s+F.period))=φ _
    rw [hp,uniformLabel_period A (mem_univ 0) PhysicalModes.period_pos]
    exact per _
  obtain ⟨hh,clock,c,cc,cs,ce,inv,tan,angles,fixed⟩:=folded_picard F ab wt un hp
    (fun u=>zero u (mem_univ u)) dp lifts pe
  refine ⟨⟨F,hp,un,physical_elastic F ab wt,fun _ ht=>physical_mean F ab (fun u=>zero u (mem_univ u)) ht,
    ?_,?_,?_,hh,clock,cc,cs,ce,inv,c,tan,angles,fixed⟩⟩
  · intro t ht x
    have eq:=metricF (unfoldTime a b t) (mem_univ _) x
    change speed (F.position (unfoldTime a b t)) x=
      (∫u in 0..D.period,speed (D.position (foldTime a b (unfoldTime a b t))) u)/PhysicalModes.period at eq
    rwa [fold_unfold ab ht] at eq
  · intro t ht
    rw [image _ (mem_univ _)]
    change range (D.position (foldTime a b (unfoldTime a b t)))=_
    rw [fold_unfold ab ht]
  · intro x
    exact (launch x).trans (congrFun startA _)

/-- Vanishing signed curvature integral at launch generates the periodic
angle used by the one-sided physical realization. -/
theorem of_zero_turning (flow:D.Elastic)
    (zero:(∫s in 0..D.period,speed (D.position a) s*curvature (D.position a) s)=0) :
    ∃φ:ℝ→ℝ,Function.Periodic φ D.period ∧
      (∀x,tangent (D.position a) x=direction (φ x)) ∧ Nonempty (Realization D ab φ) := by
  let A:=folded D ab.le
  have startA : A.position 0=D.position a := by change D.position (foldTime a b 0)=_;rw [fold_start]
  have turn : (∫s in 0..A.period,density A 0 s)=0 := by
    unfold density
    rw [startA]
    exact zero
  obtain ⟨θ,sm,pe,li⟩:=exists_periodic_lift A inferInstance (mem_univ 0) turn
  have lifts:=li 0 (mem_univ 0)
  rw [startA] at lifts
  exact ⟨θ 0,pe 0 (mem_univ 0),lifts,of_initial_angle D ab flow
    ((joint_smooth_space_slice sm (mem_univ 0)).differentiable (by simp)) lifts (pe 0 (mem_univ 0))⟩

end MigrationGeometry.RestartDuhamel.OneSided
#print axioms MigrationGeometry.RestartDuhamel.OneSided.of_initial_angle
#print axioms MigrationGeometry.RestartDuhamel.OneSided.of_zero_turning

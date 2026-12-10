import Migration.GeometricTraceComparison
import Migration.RestartGlobalUnique
import Migration.ReferenceForward

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.OneSided
open Flow MaterialGauge PhysicalModes NativeGauge

private theorem equal_labels {a b:ℝ} {D E:ClosedMaterial a b} (ab:a<b)
    (per:D.period=E.period) (launch:D.position a=E.position a) (x:ℝ) :
    uniformLabel (folded D ab.le) PhysicalModes.period 0 x=
    uniformLabel (folded E ab.le) PhysicalModes.period 0 x := by
  let A:=folded D ab.le
  let B:=folded E ab.le
  have start:A.position 0=B.position 0:=by
    change D.position (foldTime a b 0)=E.position (foldTime a b 0)
    rwa [fold_start]
  have arcs (u:ℝ):arc A 0 u=arc B 0 u:=by
    change (∫s in 0..u,speed (A.position 0) s)=(∫s in 0..u,speed (B.position 0) s)
    rw [start]
  have r:uniformRadius A PhysicalModes.period 0=uniformRadius B PhysicalModes.period 0:=by
    unfold uniformRadius
    rw [arcs,show A.period=B.period from per]
  change invArc A 0 _=invArc B 0 _
  rw [r]
  let s:=uniformRadius B PhysicalModes.period 0*x
  calc invArc A 0 s = invArc A 0 (arc B 0 (invArc B 0 s)) := by rw [arc_invArc B (mem_univ _)]
       _ = invArc B 0 s := by rw [←arcs,invArc_arc A (mem_univ _)]

namespace Realization

/-- The initial material position and the period fix the normalized
    angular labels, the starting scale, and the absolute starting point. -/
theorem full_comparison {a b:ℝ} {D E:ClosedMaterial a b} {ab:a<b} {φ:ℝ→ℝ}
    (R:Realization D ab φ) (S:Realization E ab φ) (per:D.period=E.period)
    (launch:D.position a=E.position a) :
    R.duration=S.duration ∧ EqOn R.metricAt S.metricAt (Icc 0 R.duration) ∧
    EqOn R.clock S.clock (Icc 0 R.duration) ∧
    ∀t∈Icc 0 R.duration,∀x,R.positionAt t x=S.positionAt t x := by
  have o:(a:ℝ)∈Icc a b:=⟨le_rfl,ab.le⟩
  have r0:R.metricAt 0=S.metricAt 0:=by
    change speed (R.F.position (unfoldTime a b (R.clock 0))) 0=
      speed (S.F.position (unfoldTime a b (S.clock 0))) 0
    rw [R.start,S.start,R.metric a o,S.metric a o,per,launch]
  have p0 (x:ℝ):R.positionAt 0 x=S.positionAt 0 x:=by
    rw [positionAt,positionAt,R.start,S.start,unfold_start ab,R.initial_position,S.initial_position,
      launch,equal_labels ab per launch]
  have same:R.c.initialData R.positive=S.c.initialData S.positive:=by
    have ang:R.c.angle ⟨0,le_rfl,R.positive.le⟩=S.c.angle ⟨0,le_rfl,S.positive.le⟩:=by
      funext x; rw [R.initial_angle,S.initial_angle,equal_labels ab per launch]
    apply Subtype.ext; funext n
    change (1+(n:ℝ)^2:ℝ) • coeff (R.c.angle _) n=(1+(n:ℝ)^2:ℝ) • coeff (S.c.angle _) n
    rw [ang]
  let H:=min R.duration S.duration
  have hr:H≤R.duration:=min_le_left .. 
  have hs:H≤S.duration:=min_le_right ..
  have pos:0<H:=lt_min R.positive S.positive
  have phases (t:ℝ) (ht:t∈Icc 0 H):R.phaseAt t=S.phaseAt t:=by
    funext x
    rw [R.phase_eq ⟨ht.1,ht.2.trans hr⟩,S.phase_eq ⟨ht.1,ht.2.trans hs⟩]
    exact congrArg Complex.re (congrFun (SmoothSlab.common_angle_on pos hr hs R.c S.c same
      R.fixed S.fixed ⟨t,ht⟩) x)
  obtain ⟨metric,clock,place⟩:=R.recover_common S hr hs phases r0 p0
  have tip:=clock (show H∈Icc 0 H from ⟨pos.le,le_rfl⟩)
  have eq:R.duration=S.duration:=by
    rcases lt_trichotomy R.duration S.duration with h|h|h
    · rw [show H=R.duration from min_eq_left h.le,R.finish] at tip
      exact False.elim (((S.inside ⟨R.positive,h⟩).2).ne tip.symm)
    · exact h
    · rw [show H=S.duration from min_eq_right h.le,S.finish] at tip
      exact False.elim (((R.inside ⟨S.positive,h⟩).2).ne tip)
  have h:H=R.duration:=min_eq_left eq.le
  rw [h] at metric clock place
  exact ⟨eq,metric,clock,place⟩

theorem physical_images {a b:ℝ} {D E:ClosedMaterial a b} {ab:a<b} {φ:ℝ→ℝ}
    (R:Realization D ab φ) (S:Realization E ab φ) (per:D.period=E.period)
    (launch:D.position a=E.position a) (t:ℝ) (ht:t∈Icc a b) :
    range (D.position t)=range (E.position t) := by
  obtain ⟨_,_,clock,place⟩:=R.full_comparison S per launch
  have mem:t∈Icc (R.clock 0) (R.clock R.duration):=by rwa [R.start,R.finish]
  obtain ⟨τ,hτ,eq⟩:=intermediate_value_Icc R.positive.le R.continuous_clock.continuousOn mem
  have eqS:S.clock τ=t:=(clock hτ).symm.trans eq
  have pos:=funext (place τ hτ)
  change R.F.position (unfoldTime a b (R.clock τ))=S.F.position (unfoldTime a b (S.clock τ)) at pos
  rw [eq,eqS] at pos
  rw [←R.same_image t ht,←S.same_image t ht,pos]

end Realization

/-- Geometric uniqueness on a common closed time interval for every
    smooth zero-turning launch. Tangential material velocities may differ. -/
theorem zero_turn_image_unique {a b:ℝ} (D E:ClosedMaterial a b) (ab:a<b)
    (dflow:D.Elastic) (eflow:E.Elastic) (per:D.period=E.period)
    (launch:D.position a=E.position a)
    (zero:(∫s in 0..D.period,speed (D.position a) s*curvature (D.position a) s)=0)
    (t:ℝ) (ht:t∈Icc a b) : range (D.position t)=range (E.position t) := by
  let A:=folded D ab.le
  have start:A.position 0=D.position a:=by change D.position (foldTime a b 0)=_; rw [fold_start]
  have turn:(∫s in 0..A.period,MaterialAngle.density A 0 s)=0:=by
    unfold MaterialAngle.density
    rw [start]; exact zero
  obtain ⟨θ,sm,pe,li⟩:=MaterialAngle.exists_periodic_lift A inferInstance (mem_univ 0) turn
  have diff: Differentiable ℝ (θ 0):=(joint_smooth_space_slice sm (mem_univ 0)).differentiable (by simp)
  have lift:=li 0 (mem_univ 0)
  rw [start] at lift
  have period:Function.Periodic (θ 0) D.period:=pe 0 (mem_univ 0)
  obtain ⟨R⟩:=of_initial_angle D ab dflow diff lift period
  rw [launch] at lift
  rw [per] at period
  obtain ⟨S⟩:=of_initial_angle E ab eflow diff lift period
  exact R.physical_images S per launch t ht

end MigrationGeometry.RestartDuhamel.OneSided

namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Set OneSided

/-- For the exact closed 500-mode launch, every two smooth forward elastic
    flows have the same physical image at each time, endpoints included. -/
theorem forward_image_unique {a b:ℝ} (D E:ClosedMaterial a b) (ab:a<b)
    (dflow:D.Elastic) (eflow:E.Elastic) (pd:D.period=PhysicalModes.period)
    (pe:E.period=PhysicalModes.period) (sd:D.position a=curve) (se:E.position a=curve)
    (t:ℝ) (ht:t∈Icc a b) : range (D.position t)=range (E.position t) := by
  obtain ⟨R⟩:=forward_reference D ab dflow pd sd
  obtain ⟨S⟩:=forward_reference E ab eflow pe se
  exact R.physical_images S (pd.trans pe.symm) (sd.trans se.symm) t ht

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.forward_image_unique

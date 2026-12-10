import Migration.RestartMaterialUniform
import Migration.RestartGaugePhase

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

theorem uniformLabel_onto {P t:ℝ} (hP:0<P) (ht:t∈J) : Function.Surjective (uniformLabel D P t) := by
  intro u
  refine ⟨arc D t u/uniformRadius D P t,?_⟩
  unfold uniformLabel
  have nz:uniformRadius D P t≠0:=(uniformRadius_pos D ht hP).ne'
  rw [show uniformRadius D P t*(arc D t u/uniformRadius D P t)=arc D t u by field_simp]
  exact invArc_arc D ht u

/-- At an already uniformly labelled initial slice of the target period,
the canonical arclength change is precisely the identity. -/
theorem uniformLabel_eq_id {P t:ℝ} (hP:0<P) (ht:t∈J) (period_eq:D.period=P)
    (same:∀u,speed (D.position t) u=speed (D.position t) 0) (x:ℝ) :
    uniformLabel D P t x=x := by
  let g:=speed (D.position t) 0
  have const:speed (D.position t)=(fun _=>g):=funext same
  have arc_eq (u:ℝ) : arc D t u=g*u := by
    unfold arc spatialPrimitive
    simp only [const,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  have rho:uniformRadius D P t=g := by
    rw [uniformRadius,arc_eq,period_eq]
    field_simp
  rw [uniformLabel,rho,←arc_eq,invArc_arc D ht]

/-- Every smooth elastic immersion on an open time interval has a moving
period-`2π` realization in uniform arclength with zero mean tangential
velocity, describing exactly the same image at every time. At the anchor
the only change of labels is the canonical arclength conversion. -/
theorem normalized_immersion (flow:D.HasElasticNormalVelocity) (conn:OrdConnected J)
    {a:ℝ} (ha:a∈J) :
    ∃C:SmoothPeriodicImmersion J,C.period=2*Real.pi ∧ C.HasElasticNormalVelocity ∧
      NativeGauge.Uniform C ∧ (∀t∈J,NativeGauge.mean C (C.frameTangential t)=0) ∧
      (∀t,∀ht:t∈J,∀x,speed (C.position t) x=(D.materialSlice ht).length/(2*Real.pi)) ∧
      (∀t∈J,range (C.position t)=range (D.position t)) ∧
      (∀x,C.position a x=D.position a (uniformLabel D (2*Real.pi) a x)) ∧
      (D.period=2*Real.pi → (∀u,speed (D.position a) u=speed (D.position a) 0) →
        C.position a=D.position a) := by
  let P:=2*Real.pi
  have hP:0<P:=by dsimp [P];positivity
  let Q:=uniformMap D hP
  let B:=Q.reparam
  obtain ⟨φ,sm,start,flowC,uniformC,zero⟩:=NativeGauge.exists_zero_tangent_gauge B
    (uniformMap_elastic D hP flow) (uniformMap_uniform D hP) conn ha
  refine ⟨NativeGauge.shift B φ sm,rfl,flowC,uniformC,zero,?_,?_,?_,?_⟩
  · intro t ht x
    change speed (fun y=>B.position t (y+φ t)) x=_
    simpa only [speed,deriv_comp_add_const] using uniformMap_speed D hP ht (x+φ t)
  · intro t ht
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨uniformLabel D P t (x+φ t),rfl⟩
    · rintro _ ⟨u,rfl⟩
      obtain ⟨x,hx⟩:=uniformLabel_onto D hP ht u
      refine ⟨x-φ t,?_⟩
      change D.position t (uniformLabel D P t (x-φ t+φ t))=D.position t u
      rw [sub_add_cancel,hx]
  · intro x
    change D.position a (uniformLabel D P a (x+φ a))=_
    rw [start,add_zero]
  · intro hp same
    funext x
    change D.position a (uniformLabel D P a (x+φ a))=D.position a x
    rw [start,add_zero,uniformLabel_eq_id D hP ha hp same]

end MigrationGeometry.RestartDuhamel.MaterialGauge
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.normalized_immersion

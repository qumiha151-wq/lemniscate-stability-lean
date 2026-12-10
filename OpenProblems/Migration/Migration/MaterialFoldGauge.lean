import Migration.MaterialInteriorGauge

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.OneSided
open Flow MaterialGauge
variable {J:Set ℝ}

theorem preserve_weight {D:SmoothPeriodicImmersion J} (Q:LabelMap D)
    {K:Set ℝ} (sub:K⊆J) (w:ℝ→ℝ)
    (flow:∀t∈K,∀x,D.frameNormal t x=w t*(-force (D.position t) x)) :
    ∀t∈K,∀x,Q.reparam.frameNormal t x=w t*(-force (Q.reparam.position t) x) := by
  intro t ht x
  rw [Q.normal_eq (sub ht),flow t ht,Q.force_eq (sub ht)]
  rfl

variable (D:SmoothPeriodicImmersion J)
theorem normalized_weighted {K:Set ℝ} (sub:K⊆J) (w:ℝ→ℝ)
    (flow:∀t∈K,∀x,D.frameNormal t x=w t*(-force (D.position t) x)) (conn:OrdConnected J)
    {a:ℝ} (ha:a∈J) :
    ∃C:SmoothPeriodicImmersion J,C.period=2*Real.pi ∧ (∀t∈K,∀x,C.frameNormal t x=w t*(-force (C.position t) x)) ∧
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
  let φ:=NativeGauge.phase B a
  let sm:=NativeGauge.phase_smooth B conn ha
  have start : φ a=0 := by simp [φ,NativeGauge.phase]
  let shiftMap : LabelMap B := {
    period:=B.period, period_pos:=B.period_pos, q:=fun u x=>x+φ u,
    smooth:=contDiffOn_snd.add (sm.comp contDiffOn_fst (fun _ hz=>hz.1)),
    degreeOne:=fun u _ x=>by ring,
    positive:=fun u _ x=>by rw [show deriv (fun y:ℝ=>y+φ u) x=1 from ((hasDerivAt_id x).add_const (φ u)).deriv]; exact zero_lt_one }
  have flowB:=preserve_weight Q sub w flow
  have flowC:=preserve_weight shiftMap sub w flowB
  have uni:=uniformMap_uniform D hP
  refine ⟨NativeGauge.shift B φ sm,rfl,flowC,NativeGauge.shift_uniform B φ sm uni,
    fun _ ht=>NativeGauge.phase_zero_mean B uni conn ha ht,?_,?_,?_,?_⟩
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

end MigrationGeometry.RestartDuhamel.OneSided
#print axioms MigrationGeometry.RestartDuhamel.OneSided.normalized_weighted

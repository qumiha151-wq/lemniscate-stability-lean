import Migration.RestartGaugeShift

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open Flow
variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

private theorem integral_smooth (a b:ℝ) (o:IsOpen J) {F:ℝ→ℝ→ℝ}
    (hF:ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>F z.1 z.2) (J ×ˢ (univ:Set ℝ))) :
    ContDiffOn ℝ ∞ (fun t=>∫s in a..b,F t s) J := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro t ht
    exact (hasDerivAt_intervalIntegral_of_jointC1 o (hF.of_le (by simp)) ht).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen o]
    have derivInt (t:ℝ) (ht:t∈J) := hasDerivAt_intervalIntegral_of_jointC1
      (a:=a) (b:=b) o (hF.of_le (by simp)) ht
    refine ⟨fun t ht=>(derivInt t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih (joint_smooth_deriv_time o hF)).congr (fun t ht=>(derivInt t ht).deriv)

def phaseRate (t:ℝ) := -mean D (D.frameTangential t)/radius D t

theorem phaseRate_smooth : ContDiffOn ℝ ∞ (phaseRate D) J := by
  have A:ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>D.frameTangential z.1 z.2) (J ×ˢ (univ:Set ℝ)) :=
    D.velocity_joint_smooth.inner ℝ D.tangent_joint_smooth
  have m:ContDiffOn ℝ ∞ (fun t=>mean D (D.frameTangential t)) J :=
    (integral_smooth 0 D.period D.time_open A).div_const _
  have r : ContDiffOn ℝ ∞ (radius D) J := joint_smooth_time_slice D.speed_joint_smooth 0
  exact m.neg.div r (fun t ht=>(radius_pos D ht).ne')

/-- The phase is fixed to zero at the chosen launch. The time domain is an
open interval (possibly unbounded), so integration between two of its times
only uses the given smooth flow. -/
def phase (a t:ℝ) := ∫r in a..t,phaseRate D r

theorem phase_deriv (conn:OrdConnected J) {a t:ℝ} (ha:a∈J) (ht:t∈J) :
    HasDerivAt (phase D a) (phaseRate D t) t := by
  have c:ContinuousOn (phaseRate D) J := (phaseRate_smooth D).continuousOn
  have measurable:=c.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) D.time_open.measurableSet t
  rw [nhdsWithin_eq_nhds.mpr (D.time_open.mem_nhds ht)] at measurable
  exact intervalIntegral.integral_hasDerivAt_right
    ((c.mono (conn.uIcc_subset ha ht)).intervalIntegrable) measurable
    (c.continuousAt (D.time_open.mem_nhds ht))

theorem phase_smooth (conn:OrdConnected J) {a:ℝ} (ha:a∈J) : ContDiffOn ℝ ∞ (phase D a) J := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen D.time_open).mpr
  refine ⟨fun t ht=>(phase_deriv D conn ha ht).differentiableAt.differentiableWithinAt,?_⟩
  exact (phaseRate_smooth D).congr (fun t ht=>(phase_deriv D conn ha ht).deriv)

theorem shift_uniform (φ:ℝ→ℝ) (sm:ContDiffOn ℝ ∞ φ J) (uniform:Uniform D) :
    Uniform (shift D φ sm) := by
  intro t ht s
  change speed (fun x=>D.position t (x+φ t)) s=speed (fun x=>D.position t (x+φ t)) 0
  simpa only [speed,deriv_comp_add_const] using (uniform t ht (s+φ t)).trans (uniform t ht (0+φ t)).symm

private theorem mean_shift_tangent (φ:ℝ→ℝ) (sm:ContDiffOn ℝ ∞ φ J) (uniform:Uniform D)
    {t:ℝ} (ht:t∈J) :
    mean (shift D φ sm) ((shift D φ sm).frameTangential t)=mean D (D.frameTangential t)+deriv φ t*radius D t := by
  let A:=D.frameTangential t
  let v:=deriv φ t*radius D t
  have idA : (shift D φ sm).frameTangential t=(fun s=>A (s+φ t)+v) := by
    funext s
    simpa only [uniform t ht] using (shift_frame D φ sm ht s).1
  have ca : Continuous (fun s=>A (s+φ t)) := (D.frameTangential_smooth ht).continuous.comp
    (continuous_id.add continuous_const)
  have rot : (∫s in (0:ℝ)..D.period,A (s+φ t))=(∫s in (0:ℝ)..D.period,A s) := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm D.period (φ t)] using (tangent_speed_periodic D ht).intervalIntegral_add_eq (φ t) 0
  rw [idA]
  change (∫s in (0:ℝ)..D.period,A (s+φ t)+v)/D.period=(∫s in (0:ℝ)..D.period,A s)/D.period+v
  rw [intervalIntegral.integral_add (f:=fun s=>A (s+φ t)) (g:=fun _:ℝ=>v)
    (ca.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),rot,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [D.period_pos.ne']

/-- Every true uniform-arclength flow on an open interval admits a smooth
circular phase with unchanged launch labels, unchanged normal law and zero
mean tangential velocity at all times of the interval. -/
theorem exists_zero_tangent_gauge (flow:D.HasElasticNormalVelocity) (uniform:Uniform D)
    (conn:OrdConnected J) {a:ℝ} (ha:a∈J) :
    ∃φ:ℝ→ℝ, ∃sm:ContDiffOn ℝ ∞ φ J, φ a=0 ∧
      (shift D φ sm).HasElasticNormalVelocity ∧ Uniform (shift D φ sm) ∧
      ∀t∈J, mean (shift D φ sm) ((shift D φ sm).frameTangential t)=0 := by
  let φ:=phase D a
  let sm:=phase_smooth D conn ha
  refine ⟨φ,sm,by simp [φ,phase],shift_flow D φ sm flow,shift_uniform D φ sm uniform,?_⟩
  intro t ht
  rw [mean_shift_tangent D φ sm uniform ht,show deriv φ t=phaseRate D t from (phase_deriv D conn ha ht).deriv]
  unfold phaseRate
  field_simp [(radius_pos D ht).ne']
  ring

end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.exists_zero_tangent_gauge

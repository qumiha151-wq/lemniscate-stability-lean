import Migration.GeometricRateRecovery

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.OneSided.Realization
open Flow NativeGauge PhysicalModes

private theorem equal_on_prefix {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g v:ℝ→E} {H:ℝ} (cf:Continuous f) (cg:Continuous g) (init:f 0=g 0)
    (df:∀t∈Ioo 0 H,HasDerivAt f (v t) t) (dg:∀t∈Ioo 0 H,HasDerivAt g (v t) t) :
    EqOn f g (Icc 0 H) := by
  intro t ht
  have d (r:ℝ) (hr:r∈Ioo 0 t) : HasDerivAt (f-g) (0:E) r := by
    have inside:r∈Ioo 0 H:=⟨hr.1,hr.2.trans_le ht.2⟩
    simpa only [sub_self] using (df r inside).sub (dg r inside)
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (cf.sub cg).continuousOn d (intervalIntegrable_const (c:=(0:E)))
  simp only [intervalIntegral.integral_zero,Pi.sub_apply,init,sub_self,sub_zero] at eq
  exact sub_eq_zero.mp eq.symm

variable {a b e:ℝ} {D:ClosedMaterial a b} {E:ClosedMaterial a e}
  {ab:a<b} {ae:a<e} {φ ψ:ℝ→ℝ} (R:Realization D ab φ) (S:Realization E ae ψ)

/-- On any common native interval, equal actual angle fields, initial
scale and initial positions determine the metric, physical clock and
the complete parametrized curves, including absolute translation. -/
theorem recover_common {H:ℝ} (hR:H≤R.duration) (hS:H≤S.duration)
    (angles:∀t∈Icc 0 H,R.phaseAt t=S.phaseAt t)
    (r0:R.metricAt 0=S.metricAt 0) (p0:∀x,R.positionAt 0 x=S.positionAt 0 x) :
    EqOn R.metricAt S.metricAt (Icc 0 H) ∧ EqOn R.clock S.clock (Icc 0 H) ∧
    ∀t∈Icc 0 H,∀x,R.positionAt t x=S.positionAt t x := by
  have ir {t:ℝ} (ht:t∈Ioo 0 H) : t∈Ioo 0 R.duration:=⟨ht.1,ht.2.trans_le hR⟩
  have is' {t:ℝ} (ht:t∈Ioo 0 H) : t∈Ioo 0 S.duration:=⟨ht.1,ht.2.trans_le hS⟩
  have logs:=equal_on_prefix (R.metric_continuous.log (fun t=>(R.metric_positive t).ne'))
    (S.metric_continuous.log (fun t=>(S.metric_positive t).ne')) (congrArg Real.log r0)
    (fun t ht=>R.log_metric_rate (ir ht)) (fun t ht=>by
      rw [angles _ (Ioo_subset_Icc_self ht)]
      exact S.log_metric_rate (is' ht))
  have radii:EqOn R.metricAt S.metricAt (Icc 0 H):=by
    intro t ht
    exact (Real.log_injOn_pos (R.metric_positive t) (S.metric_positive t) (logs ht))
  have clocks:=equal_on_prefix R.continuous_clock S.continuous_clock (R.start.trans S.start.symm)
    (fun t ht=>R.clock_rate (ir ht)) (fun t ht=>by
      rw [radii (Ioo_subset_Icc_self ht)]
      exact S.clock_rate (is' ht))
  refine ⟨radii,clocks,?_⟩
  intro t ht x
  apply equal_on_prefix (R.position_continuous x) (S.position_continuous x) (p0 x)
    (fun u hu=>R.position_rate (ir hu) x) _ ht
  intro u hu
  rw [radii (Ioo_subset_Icc_self hu),angles u (Ioo_subset_Icc_self hu)]
  exact S.position_rate (is' hu) x

/-- The Fourier fixed point gives physical uniqueness on a positive
common prefix. The angle agreement is a conclusion from its initial data. -/
theorem common_physical_prefix
    (same:R.c.angle ⟨0,le_rfl,R.positive.le⟩=S.c.angle ⟨0,le_rfl,S.positive.le⟩)
    (r0:R.metricAt 0=S.metricAt 0) (p0:∀x,R.positionAt 0 x=S.positionAt 0 x) :
    ∃H:ℝ,0<H ∧ H≤R.duration ∧ H≤S.duration ∧ EqOn R.clock S.clock (Icc 0 H) ∧
      ∀t∈Icc 0 H,∀x,R.positionAt t x=S.positionAt t x := by
  have data:R.c.initialData R.positive=S.c.initialData S.positive:=by
    apply Subtype.ext
    funext n
    change (1+(n:ℝ)^2:ℝ) • coeff (R.c.angle ⟨0,le_rfl,R.positive.le⟩) n=
      (1+(n:ℝ)^2:ℝ) • coeff (S.c.angle ⟨0,le_rfl,S.positive.le⟩) n
    rw [same]
  obtain ⟨h,pos,hr,hs,ang⟩:=SmoothSlab.common_physical_angle R.positive S.positive R.c S.c data R.fixed S.fixed
  have phases (t:ℝ) (ht:t∈Icc 0 h) : R.phaseAt t=S.phaseAt t := by
    funext x
    rw [R.phase_eq ⟨ht.1,ht.2.trans hr⟩,S.phase_eq ⟨ht.1,ht.2.trans hs⟩]
    exact congrArg Complex.re (congrFun (ang ⟨t,ht⟩) x)
  exact ⟨h,pos,hr,hs,(R.recover_common S hr hs phases r0 p0).2⟩

end MigrationGeometry.RestartDuhamel.OneSided.Realization
#print axioms MigrationGeometry.RestartDuhamel.OneSided.Realization.common_physical_prefix

import Migration.RestartDuhamelMatched
import Migration.RestartDuhamelLiftedGauge

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab
open Flow GeometricRate

private theorem cast_jet {f:ℝ→ℝ} (hf:ContDiff ℝ 4 f) {m:ℕ} (hm:m≤4) :
    iteratedDeriv m (fun s:ℝ=>(f s:ℂ))=(fun s:ℝ=>Complex.ofReal (iteratedDeriv m f s)) := by
  induction m with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
    have hlt:m<4:=hm
    rw [iteratedDeriv_succ,ih (by omega)]
    funext s
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv m (by exact_mod_cast hlt) s).hasDerivAt.ofReal_comp).deriv

/-- A smooth elastic immersion in uniform arclength and the native tangential
gauge has the Picard trajectory of its initial tangent angle. It suffices
to give the geometric frame, clock and normalized primitive; the PDE and
all of its modal differential identities are derived. -/
theorem fixed_from_elastic_curve {h:ℝ} (c:SmoothSlab h) (hh:0<h)
    {J:Set ℝ} (D:SmoothPeriodicImmersion J) (flow:D.HasElasticNormalVelocity)
    (θ:ℝ→ℝ→ℝ) (lift:∀r∈J,∀x,tangent (D.position r) x=direction (θ r x))
    (clock ρ:ℝ→ℝ) (p:ℝ→ℝ→ℝ) (inside:∀t∈Ioo 0 h,clock t∈J)
    (values:∀t∈Ioo 0 h,c.extend hh t=fun s=>(θ (clock t) s:ℂ))
    (angleTime:∀t∈Ioo 0 h,∀s,DifferentiableAt ℝ (fun r=>θ r s) (clock t))
    (angleSpace:∀t∈Ioo 0 h,ContDiff ℝ 4 (θ (clock t)))
    (uniform:∀t∈Ioo 0 h,∀s,speed (D.position (clock t)) s=ρ t)
    (clockRate:∀t∈Ioo 0 h,HasDerivAt clock ((ρ t)^4) t)
    (gauge:∀t∈Ioo 0 h,∀s,D.frameTangential (clock t) s=
      (p t s-iteratedDeriv 1 (θ (clock t)) s*iteratedDeriv 2 (θ (clock t)) s)/(ρ t)^3)
    (primitive:∀t∈Ioo 0 h,∀s,HasDerivAt (fun y=>(p t y:ℂ))
      (angularStress (c.extend hh t) s-Field.spaceMean (angularStress (c.extend hh t))) s)
    (mean:∀t∈Ioo 0 h,Field.spaceMean (fun s=>(p t s:ℂ))=0)
    (cont:ContinuousOn (fun z:ℝ×ℝ=>angularNonlinearity (c.extend hh z.1)
      (fun s=>(p z.1 s:ℂ)) z.2) (Ioo 0 h ×ˢ Icc 0 period)) :
    picard hh (c.initialData hh) c.spectrum=c.spectrum := by
  apply c.fixed_of_classical_angle hh (fun t s=>(p t s:ℂ)) primitive mean cont
  intro t ht s _
  have d:=native_fourth_angle_rate D flow lift (inside t ht) s (angleTime t ht s)
    (angleSpace t ht) (uniform t ht) (clockRate t ht) (gauge t ht s)
  have same : (fun r=>c.extend hh r s) =ᶠ[𝓝 t] (fun r=>(θ (clock r) s:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using congrFun (values r hr) s
  have dg:=d.ofReal_comp.congr_of_eventuallyEq same
  apply dg.congr_deriv
  rw [values t ht]
  unfold angularNonlinearity
  have one:=cast_jet (angleSpace t ht) (m:=1) (by decide)
  have two:=cast_jet (angleSpace t ht) (m:=2) (by decide)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at one two
  rw [two,one,cast_jet (angleSpace t ht) (m:=4) (by decide)]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,Complex.ofReal_sub,Complex.ofReal_neg,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

end MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab.fixed_from_elastic_curve

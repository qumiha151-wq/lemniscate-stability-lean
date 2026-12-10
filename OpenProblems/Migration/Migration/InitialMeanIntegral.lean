import Migration.InitialMeanPrimitive

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open GeometricRate

theorem integral_primitive_identity {P:ℝ} (θ:ℝ→ℝ)
    (dθ:Differentiable ℝ θ) (θper:Function.Periodic θ P)
    (G:ℝ→ℂ) (dG:Differentiable ℝ G) (gper:Function.Periodic G P)
    (reg:Continuous (deriv G)) (regθ:Continuous (deriv θ)) :
    (∫x in 0..P,direction (θ x))=
      ∫x in 0..P,direction (θ x)*(1-deriv G x-Complex.I*((deriv θ x:ℝ):ℂ)*G x) := by
  let E:=fun x=>direction (θ x)
  let A:=fun x=>deriv G x+Complex.I*((deriv θ x:ℝ):ℂ)*G x
  have ce:Continuous E := by
    unfold E direction
    have cs:=dθ.continuous
    fun_prop
  have ca:Continuous A := reg.add ((continuous_const.mul
    (Complex.continuous_ofReal.comp regθ)).mul dG.continuous)
  have d (x:ℝ) : HasDerivAt (fun y=>E y*G y) (E x*A x) x := by
    have e:=((dθ x).hasDerivAt.ofReal_comp.mul_const Complex.I).cexp
    apply (e.mul (dG x).hasDerivAt).congr_deriv
    dsimp only [E,A,direction]
    ring
  have vanish := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun x _=>d x) ((ce.mul ca).intervalIntegrable ..)
  have θp : θ P=θ 0 := by simpa using θper 0
  have gp : G P=G 0 := by simpa using gper 0
  rw [show E P=E 0 from congrArg direction θp,gp,sub_self] at vanish
  have integral_eq : (∫x in 0..P,E x)=(∫x in 0..P,E x*(1-A x)) := by
    simp_rw [mul_sub,mul_one]
    rw [intervalIntegral.integral_sub (f:=E) (g:=fun x=>E x*A x)
      (ce.intervalIntegrable ..) ((ce.mul ca).intervalIntegrable ..),vanish,sub_zero]
  simpa only [E,A,sub_add_eq_sub_sub] using integral_eq

theorem discarded_eq_residual (G H:ℝ→ℂ) (dG:Differentiable ℝ G)
    (gper:Function.Periodic G PhysicalModes.period) (reg:Continuous (deriv G))
    (value:∀x,1-deriv G x-Complex.I*((deriv initialAngle x:ℝ):ℂ)*G x=H x) :
    discarded=average (fun x=>field x*H x) := by
  have sm:=raw_smooth referenceModes
  have eq:=integral_primitive_identity initialAngle (sm.differentiable (by simp))
    (raw_periodic referenceModes) G dG gper reg (sm.continuous_deriv (by simp))
  simp_rw [value] at eq
  exact congrArg (PhysicalModes.period⁻¹ • ·) eq

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.discarded_eq_residual
import Migration.ReferenceImmersion

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open GeometricRate

/-- A periodic trial primitive bounds the actual mean of a unit tangent
field by the error in its scalar first-order differential equation. -/
theorem mean_le_primitive_error {P:ℝ} (hP:0<P) (θ:ℝ→ℝ)
    (dθ:Differentiable ℝ θ) (θper:Function.Periodic θ P)
    (G:ℝ→ℂ) (dG:Differentiable ℝ G) (gper:Function.Periodic G P)
    {ε:ℝ} (err:∀x,‖1-deriv G x-Complex.I*((deriv θ x:ℝ):ℂ)*G x‖≤ε)
    (reg:Continuous (deriv G)) (regθ:Continuous (deriv θ)) :
    ‖P⁻¹ • (∫x in 0..P,direction (θ x))‖≤ε := by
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
  change ‖P⁻¹ • (∫x in 0..P,E x)‖≤ε
  rw [integral_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hP)]
  have bound:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=P)
    (f:=fun x=>E x*(1-A x)) (C:=ε) (fun x _=>by
      rw [norm_mul,show ‖E x‖=1 from ProjectedAngle.unit_direction _,one_mul]
      simpa only [A,sub_add_eq_sub_sub] using err x)
  rw [sub_zero,abs_of_pos hP] at bound
  calc P⁻¹ * ‖∫ x in 0..P, E x*(1-A x)‖ ≤ P⁻¹ * (ε*P) := by gcongr
       _ = ε := by field_simp

/-- This specializes the certificate to the exact 500-mode published integral,
including the two dyadic corrections to the seed table. -/
theorem discarded_le_primitive_error (G:ℝ→ℂ) (dG:Differentiable ℝ G)
    (periodic:Function.Periodic G PhysicalModes.period) (reg:Continuous (deriv G))
    {ε:ℝ} (err:∀x,‖1-deriv G x-Complex.I*((deriv initialAngle x:ℝ):ℂ)*G x‖≤ε) :
    ‖discarded‖≤ε := by
  have sm:=raw_smooth referenceModes
  exact mean_le_primitive_error PhysicalModes.period_pos initialAngle (sm.differentiable (by simp))
    (raw_periodic referenceModes) G dG periodic err reg (sm.continuous_deriv (by simp))

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.discarded_le_primitive_error

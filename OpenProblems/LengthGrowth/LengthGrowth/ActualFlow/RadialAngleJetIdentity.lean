import LengthGrowth.ActualFlow.RadialEndpointWindow

noncomputable section
open scoped ComplexConjugate
namespace LengthGrowth.RadialWiener

theorem phase_derivative_quotient {X:ℝ→ℂ} {θ:ℝ→ℝ} {u:ℝ} (nx:X u≠0)
    (dx:DifferentiableAt ℝ X u) (dθ:DifferentiableAt ℝ θ u)
    (rep:∀v,X v=(‖X v‖:ℂ)*axis (θ v)) :
    deriv θ u=radialCross (X u) (deriv X u)/‖X u‖^2 := by
  let A:=axis (θ u)
  let p:=deriv (fun v=>‖X v‖) u
  let b:=deriv θ u
  let r:=‖X u‖
  have da : HasDerivAt axis (A*Complex.I) (θ u) := by
    change HasDerivAt (fun x:ℝ=>Complex.exp ((x:ℂ)*Complex.I)) (Complex.exp ((θ u:ℂ)*Complex.I)*Complex.I) (θ u)
    simpa only [id_eq,one_mul,Complex.ofReal_one] using
      (((hasDerivAt_id (θ u)).ofReal_comp.mul_const Complex.I).cexp)
  have lift := (dx.norm ℝ nx).hasDerivAt.ofReal_comp.mul (da.scomp u dθ.hasDerivAt)
  have d : deriv X u=(p:ℂ)*A+(r:ℂ)*((b:ℂ)*(A*Complex.I)) := by
    calc
      deriv X u = deriv ((fun v=>(‖X v‖:ℂ)) * (axis ∘ θ)) u := congrArg (fun f:ℝ→ℂ=>deriv f u) (funext rep)
      _ = _ := by simpa only [Function.comp_apply,Complex.real_smul,p,r,b,A] using lift.deriv
  have unit : conj A*A=1 := by rw [Complex.conj_mul',axis_norm];norm_num
  have fact : conj ((r:ℂ)*A)*((p:ℂ)*A+(r:ℂ)*((b:ℂ)*(A*Complex.I))) =
      ((r*p:ℝ):ℂ)+((r^2*b:ℝ):ℂ)*Complex.I := by
    rw [map_mul,Complex.conj_ofReal]
    push_cast
    linear_combination ((r:ℂ)*(p:ℂ)+(r:ℂ)^2*(b:ℂ)*Complex.I)*unit
  apply (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr nx))).mpr
  change b*r^2=(conj (X u)*deriv X u).im
  rw [d,rep u]
  change b*r^2=(conj ((r:ℂ)*A)*((p:ℂ)*A+(r:ℂ)*((b:ℂ)*(A*Complex.I)))).im
  rw [fact]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add]
  ring

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.phase_derivative_quotient

import LengthGrowth.ActualFlow.ForceRateSpatial
import LengthGrowth.ActualFlow.MaterialForceInterpolation

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.RectangularSpectrum

/-- Density of the normal force linearization paired with a test normal field,
after arclength integration by parts. The curvature jets are k, j, l. -/
def jacobiDensity (k j l v p q : ℝ) : ℝ :=
  q^2-(5/2:ℝ)*k^2*p^2+(3*j^2+4*k*l+(3/2:ℝ)*k^4)*v^2

def curvatureForm (k : ℝ→ℝ) (P : ℝ) : ℝ :=
  ∫ x in 0..P, jacobiDensity (k x) (deriv k x) (deriv (deriv k) x)
    (k x) (deriv k x) (deriv (deriv k) x)

def forceResidual (k : ℝ→ℝ) (x : ℝ) : ℝ := deriv (deriv k) x + (k x)^3/2

def stressSquare (k : ℝ→ℝ) (x : ℝ) : ℝ := (deriv k x)^2+(k x)^4/4

private theorem flux_identity (k j l:ℝ) :
    jacobiDensity k j l k j l = -(2/5:ℝ)*(j^2+k^4/4)*k^2 +
      (l+k^3/2)^2+(27/10:ℝ)*k^3*(l+k^3/2)+(3/10:ℝ)*(3*k^2*j^2+k^3*l) := by
  unfold jacobiDensity
  ring

/-- Exact residual identity for every smooth periodic curvature function. -/
theorem curvature_form_residual {k : ℝ→ℝ} {P:ℝ} (sm : ContDiff ℝ ∞ k)
    (per : Function.Periodic k P) :
    curvatureForm k P = -(2/5:ℝ)*(∫ x in 0..P,stressSquare k x*k x^2) +
      (∫ x in 0..P,forceResidual k x^2) +
      (27/10:ℝ)*(∫ x in 0..P,k x^3*forceResidual k x) := by
  let j := deriv k
  let l := deriv j
  have cj : ContDiff ℝ ∞ j := (contDiff_infty_iff_deriv.mp sm).2
  have cl : ContDiff ℝ ∞ l := (contDiff_infty_iff_deriv.mp cj).2
  have pj := actual_deriv_periodic per (sm.differentiable (by simp))
  let f := fun x => k x^3*j x
  let g := fun x => 3*k x^2*(j x)^2+k x^3*l x
  have dg (x:ℝ) : HasDerivAt f (g x) x := by
    convert! (((sm.differentiable (by simp) x).hasDerivAt.pow 3).mul
      (cj.differentiable (by simp) x).hasDerivAt) using 1
    dsimp [g,j,l]
    ring
  have cg : Continuous g := ((continuous_const.mul (sm.continuous.pow 2)).mul
    (cj.continuous.pow 2)).add ((sm.continuous.pow 3).mul cl.continuous)
  have zero := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun x _ => dg x) (cg.intervalIntegrable ..)
  have ep : f P=f 0 := by
    dsimp [f,j]
    rw [show k P=k 0 by simpa using per 0,show deriv k P=deriv k 0 by simpa using pj 0]
  rw [ep,sub_self] at zero
  have cF : Continuous (forceResidual k) := cl.continuous.add ((sm.continuous.pow 3).div_const 2)
  have cS : Continuous (stressSquare k) := (cj.continuous.pow 2).add ((sm.continuous.pow 4).div_const 4)
  have c₁ := (cS.mul (sm.continuous.pow 2)).const_mul (-(2/5):ℝ)
  have c₂ := cF.pow 2
  have c₃ := ((sm.continuous.pow 3).mul cF).const_mul (27/10:ℝ)
  have c₄ := cg.const_mul (3/10:ℝ)
  let A := fun x => (-(2/5):ℝ)*(stressSquare k x*k x^2)
  let B := fun x => forceResidual k x^2
  let C := fun x => (27/10:ℝ)*(k x^3*forceResidual k x)
  let Z := fun x => (3/10:ℝ)*g x
  have id : curvatureForm k P = ∫ x in 0..P, (A x+B x+C x+Z x) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [A,B,C,Z,g,j,l,forceResidual,stressSquare]
    rw [flux_identity]
    ring
  rw [id,intervalIntegral.integral_add (f:=fun x=>A x+B x+C x) (g:=Z)
    ((c₁.add c₂|>.add c₃).intervalIntegrable ..) (c₄.intervalIntegrable ..),
    intervalIntegral.integral_add (f:=fun x=>A x+B x) (g:=C) ((c₁.add c₂).intervalIntegrable ..) (c₃.intervalIntegrable ..),
    intervalIntegral.integral_add (f:=A) (g:=B) (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..)]
  dsimp only [A,B,C,Z]
  simp_rw [intervalIntegral.integral_const_mul,zero,mul_zero,add_zero]

theorem rectangular_stress_constant {k : ℝ→ℝ} (sm : ContDiff ℝ ∞ k)
    (rect : ∀x, forceResidual k x=0) (x:ℝ) : stressSquare k x=stressSquare k 0 := by
  have cj := (contDiff_infty_iff_deriv.mp sm).2
  have d (u:ℝ) : HasDerivAt (stressSquare k) 0 u := by
    have du := ((cj.differentiable (by simp) u).hasDerivAt.pow 2).add
      (((sm.differentiable (by simp) u).hasDerivAt.pow 4).div_const 4)
    convert! du using 1
    have r := rect u
    unfold forceResidual at r
    linear_combination -2*deriv k u*r
  exact is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) x 0

/-- The curvature test field has the exact normalized Rayleigh quotient
minus two fifths of the constant squared stress on a rectangular elastica. -/
theorem curvature_form_rectangular {k : ℝ→ℝ} {P:ℝ} (sm : ContDiff ℝ ∞ k)
    (per : Function.Periodic k P) (rect : ∀x,forceResidual k x=0) :
    curvatureForm k P=-(2/5:ℝ)*stressSquare k 0*(∫ x in 0..P,k x^2) := by
  rw [curvature_form_residual sm per]
  simp_rw [rect,zero_pow (by decide : 2≠0),mul_zero,intervalIntegral.integral_zero,add_zero,
    rectangular_stress_constant sm rect,intervalIntegral.integral_const_mul]
  ring

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.curvature_form_residual
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.curvature_form_rectangular

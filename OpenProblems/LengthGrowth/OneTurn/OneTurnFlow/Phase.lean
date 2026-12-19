import OneTurnFlow.Recenter

/-! # Unit-length curves and the phase of the reference circle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


def rot (S x : ℝ) : ℂ := Complex.exp ((↑(S*x):ℂ)*Complex.I)
def unitCurve (p : ClosedFrenetCurve) (x : ℝ) := p.period⁻¹ • p.curve (p.period*x)
def unitT (p : ClosedFrenetCurve) (x : ℝ) := p.tangent (p.period*x)
def unitK (p : ClosedFrenetCurve) (x : ℝ) := p.period*p.curvature (p.period*x)
def circleT (p : ClosedFrenetCurve) (S x : ℝ) := p.tangent 0*rot S x
def circle (p : ClosedFrenetCurve) (S x : ℝ) := (-S⁻¹) • (Complex.I*circleT p S x)

variable (p : ClosedFrenetCurve) (S x : ℝ)

theorem rot_norm : ‖rot S x‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem rot_d : HasDerivAt (rot S) ((S:ℂ)*(Complex.I*rot S x)) x := by
  apply ((((hasDerivAt_id' x).const_mul S).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
  rw [rot,mul_one];ring

theorem unit_d : HasDerivAt (unitCurve p) (unitT p x) x := by
  apply (((p.curve_deriv (p.period*x)).scomp x
    ((hasDerivAt_id' x).const_mul p.period)).const_smul p.period⁻¹).congr_deriv
  rw [mul_one,inv_smul_smul₀ p.period_pos.ne'];rfl

theorem unitT_d :
    HasDerivAt (unitT p) ((unitK p x:ℂ)*(Complex.I*unitT p x)) x := by
  apply ((p.tangent_deriv (p.period*x)).scomp x
    ((hasDerivAt_id' x).const_mul p.period)).congr_deriv
  rw [mul_one,Complex.real_smul,unitK,unitT,Complex.ofReal_mul,mul_assoc]

theorem unitT_norm : ‖unitT p x‖=1 := p.tangent_unit _

theorem circleT_d :
    HasDerivAt (circleT p S) ((S:ℂ)*(Complex.I*circleT p S x)) x := by
  apply ((rot_d S x).const_mul (p.tangent 0)).congr_deriv
  rw [circleT];ring

theorem circle_d (sn : S≠0) : HasDerivAt (circle p S) (circleT p S x) x := by
  apply (((circleT_d p S x).const_mul Complex.I).const_smul (-S⁻¹)).congr_deriv
  rw [Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_inv]
  have z := Complex.ofReal_ne_zero.mpr sn
  field_simp
  ring_nf
  simp

theorem circleT_norm : ‖circleT p S x‖=1 := by
  rw [circleT,norm_mul,p.tangent_unit,rot_norm,one_mul]

theorem circle_norm : ‖circle p S x‖=|S|⁻¹ := by
  rw [circle,norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,norm_mul,Complex.norm_I,circleT_norm,
    one_mul,mul_one]

theorem unitK_c : Continuous (unitK p) :=
  (p.curvature_continuous.comp (continuous_id'.const_mul _)).const_mul _

theorem scaled_error (h : (∫ s in (0:ℝ)..p.period,p.curvature s)=S) :
    (∫ x in (0:ℝ)..1,(S-unitK p x)^2) = excess p S := by
  have e := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun s => errorK p S s^2) p.period_pos.ne'
  rw [mul_zero,mul_one,err_sq p h,smul_eq_mul,inv_mul_cancel_left₀ p.period_pos.ne'] at e
  exact e

end OneTurnFlow

#print axioms OneTurnFlow.circle_d
#print axioms OneTurnFlow.scaled_error

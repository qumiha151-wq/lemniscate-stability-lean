import BernoulliFlow.MomentLaw

/-! # The weak gradient, with all derivatives off the elastic force -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

/-- In a moving orthonormal basis. -/
theorem normal_plane (T U V : ℂ) (t : ‖T‖=1) :
    inner ℝ T U*inner ℝ T V+inner ℝ (Complex.I*T) U*inner ℝ (Complex.I*T) V=
    inner ℝ U V := by
  have e : T.re^2+T.im^2=1 := by
    rw [sq,sq,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,t,one_pow]
  simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im]
  linear_combination (U.re*V.re+U.im*V.im)*e

theorem rotate_inner (U V : ℂ) :
    inner ℝ (Complex.I*U) (Complex.I*V)=inner ℝ U V := by
  simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im]
  ring

variable (p : ClosedFrenetCurve)

def B (x : ℝ) := p.curvature x • p.normal x
def tension (x : ℝ) := 3/2*p.curvature x^2-coeff p*r2 p x

theorem T_d (x : ℝ) : HasDerivAt p.tangent (B p x) x := p.tangent_deriv x
@[fun_prop] theorem B_c : Continuous (B p) := p.curvature_continuous.smul (normal_c p)
@[fun_prop] theorem tension_c : Continuous (tension p) :=
  ((p.curvature_continuous.pow 2).const_mul _).sub ((r2_c p).const_mul _)

def traction (s : ℝ) : ℂ := p.stress s-(coeff p*r2 p s) • p.tangent s

theorem B_d (x : ℝ) :
    HasDerivAt (B p) (traction p x-tension p x • p.tangent x) x := by
  apply ((p.curvature_deriv x).smul (p.normal_deriv x)).congr_deriv
  simp only [traction,tension,ClosedFrenetCurve.stress,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

theorem traction_d (x : ℝ) :
    HasDerivAt (traction p)
      (p.force x • p.normal x-((coeff p*r2 p x) • B p x+
        (coeff p*(2*Q p x)) • p.tangent x)) x :=
  (p.stress_deriv x).sub (((r2_d p x).const_mul (coeff p)).smul (T_d p x))

def work (z u v : ℝ → ℂ) (s : ℝ) :=
  inner ℝ (B p s) (v s)-tension p s*inner ℝ (p.tangent s) (u s)+
  2*coeff p*inner ℝ (centerVec p s) (z s)

def primitive (z u : ℝ → ℂ) (s : ℝ) :=
  inner ℝ (traction p s) (z s)-inner ℝ (B p s) (u s)

theorem primitive_d {z u v : ℝ → ℂ} (x : ℝ)
    (a : HasDerivAt z (u x) x) (b : HasDerivAt u (v x) x) :
    HasDerivAt (primitive p z u)
      (J p x*inner ℝ (p.normal x) (z x)-work p z u v x) x := by
  apply (((traction_d p x).inner ℝ a).sub ((B_d p x).inner ℝ b)).congr_deriv
  simp only [work,inner_sub_left,inner_add_left,real_inner_smul_left,B,J,W]
  have f : Q p x*inner ℝ (p.tangent x) (z x)+P p x*inner ℝ (p.normal x) (z x)=
      inner ℝ (centerVec p x) (z x) :=
    normal_plane _ _ _ (p.tangent_unit x)
  linear_combination -2*coeff p*f

end BernoulliFlow

#print axioms BernoulliFlow.primitive_d

import LengthGrowth.ActualFlow.CorrectorResidual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace LengthGrowth.RotatingFront.Corrector

def transported (w : ℝ → ℝ) (R ω t x : ℝ) :=
  Real.exp (-t/2) * w (R+ω*t-x)

def movingError (w : ℝ → ℝ) (R ω g t x : ℝ) :=
  deriv (fun u => transported w R ω u x) t +
  iteratedDeriv 4 (transported w R ω t) x +
  5/2 * iteratedDeriv 2 (transported w R ω t) x +
  2 * transported w R ω t x - g * deriv (transported w R ω t) x

/-- Each spatial derivative contributes one sign from the reversed coordinate. -/
theorem transported_jet (w : ℝ → ℝ) (R ω t x : ℝ) (n : ℕ) :
    iteratedDeriv n (transported w R ω t) x =
      Real.exp (-t/2) * ((-1:ℝ)^n * iteratedDeriv n w (R+ω*t-x)) := by
  unfold transported
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_sub,smul_eq_mul]

theorem transported_time (w : ℝ → ℝ) (hw : ContDiff ℝ 4 w) (R ω t x : ℝ) :
    HasDerivAt (fun u => transported w R ω u x)
      (Real.exp (-t/2) * (ω * deriv w (R+ω*t-x) - w (R+ω*t-x)/2)) t := by
  have ds : HasDerivAt (fun u : ℝ => R+ω*u-x) ω t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul ω).const_add R).sub_const x
  have de := ((hasDerivAt_id' t).neg.div_const 2).exp
  have dw := (hw.differentiable (by norm_num) (R+ω*t-x)).hasDerivAt.comp t ds
  apply (de.mul dw).congr_deriv
  simp only [Pi.neg_apply,Function.comp_apply]
  ring

/-- The speed of the right endpoint cancels the limiting spatial drift. -/
theorem transport (w : ℝ → ℝ) (hw : ContDiff ℝ 4 w) (R ω g t x : ℝ) :
    movingError w R ω g t x = Real.exp (-t/2) *
      (residual w (R+ω*t-x) + (ω+g) * deriv w (R+ω*t-x)) := by
  have dx := transported_jet w R ω t x 1
  rw [iteratedDeriv_one,iteratedDeriv_one] at dx
  rw [movingError,(transported_time w hw R ω t x).deriv,transported_jet,
    transported_jet,dx,transported,residual]
  ring

end LengthGrowth.RotatingFront.Corrector
#print axioms LengthGrowth.RotatingFront.Corrector.transported_jet
#print axioms LengthGrowth.RotatingFront.Corrector.transport

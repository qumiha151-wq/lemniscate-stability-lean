import Migration.Carrier.FreeFromSlices
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A continuous divided difference, with the tangent at zero separation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {X : ℝ → ℂ} {x y h : ℝ}

def meanT (X : ℝ → ℂ) (x h : ℝ) :=
  ∫ s in (0:ℝ)..1, deriv X (x + s*h)

@[simp] theorem meanT_zero (X : ℝ → ℂ) (x : ℝ) : meanT X x 0 = deriv X x := by
  simp [meanT]

theorem meanT_cont (s : ContDiff ℝ 1 X) : Continuous (Function.uncurry (meanT X)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : ℝ × ℝ => fun u => deriv X (z.1+u*z.2)) _ continuous_const
  exact (s.continuous_deriv le_rfl).comp ((continuous_fst.comp continuous_fst).add
    (continuous_snd.mul (continuous_snd.comp continuous_fst)))

theorem meanT_diff (s : ContDiff ℝ 1 X) (x h : ℝ) :
    h • meanT X x h = X (x+h) - X x := by
  have d (u : ℝ) : HasDerivAt (fun v => X (x+v*h)) (h • deriv X (x+u*h)) u := by
    apply ((s.differentiable (by decide) (x+u*h)).hasDerivAt.scomp u
      (((hasDerivAt_id' u).mul_const h).const_add x)).congr_deriv
    rw [one_mul]
  have c : Continuous (fun u => h • deriv X (x+u*h)) :=
    (continuous_const (y:=h)).smul ((s.continuous_deriv le_rfl).comp
      ((continuous_const (y:=x)).add (continuous_id.mul (continuous_const (y:=h)))))
  simpa only [meanT,intervalIntegral.integral_smul,one_mul,zero_mul,add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u) (c.intervalIntegrable 0 1)

theorem meanT_periodic (e : Function.Periodic X (2*π)) (x h : ℝ) :
    meanT X (x+2*π) h = meanT X x h := by
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [add_right_comm,← deriv_comp_add_const]
  exact congrArg (fun Y : ℝ → ℂ => deriv Y (x + u*h)) (funext e)

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.meanT_cont
#print axioms MigrationGeometry.Carrier.Degree.meanT_diff
#print axioms MigrationGeometry.Carrier.Degree.meanT_periodic

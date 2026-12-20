import SolitonClassification.Limits.PolarFlow

/-! # Evaluate the integral over any number of half revolutions in either direction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Ellipse
variable {Y W : ℝ → ℂ} (e : Ellipse Y W)

open Convergence

def antiderivative (Y : ℝ → ℂ) :=
  (drift.cosine (Selected.amplitude (ratio Y)) (major (ratio Y))).primitive

variable (a : Trace Y W) {σ : ℝ} (h : Signed Y W σ)
include e a h

theorem primitive (s : ℝ) :
    HasDerivAt (fun v => (σ/(omega0*ratio Y))*antiderivative Y (polar Y W v))
      ((observed Y W).density s).im s := by
  have i := omega0_pos
  have u := e.ratio_bounds.1
  let f := drift.cosine (Selected.amplitude (ratio Y)) (major (ratio Y))
  apply (((f.primitive_d _).comp s (e.polar_rate a s)).const_mul _).congr_deriv
  rw [e.density h,imag_poly]
  unfold f
  field_simp

theorem integral {L : ℝ} {k : ℕ} (j : angleFrom W 0 L=k*π) :
    (∫ s in (0:ℝ)..L, (observed Y W).density s).im =
      σ/(omega0*ratio Y)*(Selected.amplitude (ratio Y)*Selected.Q (SlowStress.ellipseVariable (ratio Y))*(k*π)) := by
  have c := e.density_cont a
  change Complex.imCLM (∫ s in (0:ℝ)..L, (observed Y W).density s)=_
  rw [←Complex.imCLM.intervalIntegral_comp_comm (c.intervalIntegrable 0 L)]
  have m : Continuous (fun s => ((observed Y W).density s).im) :=
    Complex.continuous_im.comp c
  change (∫ s in (0:ℝ)..L, ((observed Y W).density s).im)=_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e.primitive a h t)
    (m.intervalIntegrable _ _)]
  simp only [polar,j,angle_self,Bearing.half,Bearing.zero,antiderivative,Quartic.primitive,
    show 2*((k:ℝ)*π)=(↑(2*k:ℕ):ℝ)*π by push_cast;ring,Real.sin_nat_mul_pi,
    mul_zero,sin_zero,zero_div,zero_mul,add_zero,sub_zero,Selected.value e.ratio_bounds.1]

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.primitive
#print axioms ClosedSimilarity.Limits.Ellipse.integral

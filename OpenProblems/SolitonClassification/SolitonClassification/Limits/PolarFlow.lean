import SolitonClassification.Limits.OrientedDensity

/-! # Angular velocity of the limiting stress in slow arclength -/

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
variable (a : Trace Y W)
include e a

theorem polar_rate (s : ℝ) : HasDerivAt (polar Y W)
    (omega0*ratio Y/radius W s^3) s := by
  have j : Continuous (angular W) :=
    continuous_const.div a.wc.norm.sqrt fun s => (radius_pos (e.live s)).ne'
  apply ((Bearing.rate e.ratio_bounds.1 _).comp s (cumulative_d j s)).congr_deriv
  change (ratio Y/ovalWeight (ratio Y) (angleFrom W 0 s)^2)*angular W s=_
  rw [←e.weight,angular]
  ring

theorem density_cont : Continuous (observed Y W).density := by
  have c := a.yc
  have u := a.wc
  have w : Continuous (axis W) := u.div (Complex.continuous_ofReal.comp u.norm)
    (fun s => Complex.ofReal_ne_zero.mpr (e.live s).ne')
  have h : Continuous (radius W) := u.norm.sqrt
  have i (s : ℝ) := (radius_pos (e.live s)).ne'
  have k (s : ℝ) := (e.live s).ne'
  unfold Slow.density
  simp only [observed,cubic,Cubic.re,Cubic.im]
  fun_prop (disch:=first | apply i | apply k)

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.polar_rate
#print axioms ClosedSimilarity.Limits.Ellipse.density_cont

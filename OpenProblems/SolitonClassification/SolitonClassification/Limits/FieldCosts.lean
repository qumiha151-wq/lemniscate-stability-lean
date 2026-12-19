import SolitonClassification.Limits.LoadPolynomials

/-! # Degree two and absolute cost 64 suffice for every component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Frame
variable (d : Frame)

theorem cost_dx : d.Cost d.dx 2 64 := by
  have u := (d.cost_U.scale (by norm_num) d.a_norm).mono (show 0≤2 by decide) le_rfl
  exact ((u.sub (d.cost_y.mul d.cost_R (by norm_num))).add
    ((d.cost_x.mul d.cost_W (by norm_num)).smul _)).mono le_rfl (by norm_num)

theorem cost_dy : d.Cost d.dy 2 64 := by
  have v := (d.cost_V.scale (by norm_num) d.a_norm).mono (show 0≤2 by decide) le_rfl
  exact (((d.cost_x.mul d.cost_R (by norm_num)).sub v).add
    ((d.cost_y.mul d.cost_W (by norm_num)).smul _)).mono le_rfl (by norm_num)

theorem cost_one : d.Cost 1 0 1 := by
  intro T n r _ j i u v q w f
  rw [one_mul,one_mul]
  exact j _ _ _ q w _

theorem cost_dE : d.Cost d.dE 2 64 := by
  have c := (d.cost_one.smul d.c).mono (show 0≤1 by decide)
    (show |d.c| *1≤3 by rw [abs_of_pos d.c_pos,mul_one];exact d.c_le)
  have e := (d.cost_E.sub c).mul d.cost_W (by norm_num)
  have v := ((d.cost_x.mul d.cost_U (by norm_num)).sub
    (d.cost_y.mul d.cost_V (by norm_num))).smul (2*d.a)
  have m := v.mono (show 1+0≤2 by decide) (show |2*d.a| *(1*5+1*1)≤12 by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [d.a_norm])
  exact (m.add e).mono le_rfl (by norm_num)

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_dx
#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_dy
#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_dE

import SolitonClassification.Limits.TiltAverages

/-! # Averaging the two slow coordinates gives a single Euler vector field -/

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

theorem mean_W : frozen d.W=(2/3:ℝ) • d.x := by
  rw [W,Z,add_mul,mul_assoc,mul_assoc d.y,map_add,d.px.pull,d.py.pull,f_VV,mul_comm U V₀,
    f_VU,mul_zero,add_zero,mul_smul_comm,mul_one]

theorem mean_R : frozen d.R=(1/3:ℝ) • d.y := by
  rw [R,Z,add_mul,mul_assoc,mul_assoc d.y,map_add,d.px.pull,d.py.pull,f_VU,
    f_UU,mul_zero,zero_add,mul_smul_comm,mul_one]

theorem mean_y : frozen d.dy=(2/3:ℝ) • (d.x*d.y) := by
  rw [dy,map_add,map_sub,map_smul,map_smul,d.px.pull,d.py.pull,d.mean_W,d.mean_R,f_V,
    smul_zero,sub_zero,mul_smul_comm,mul_smul_comm,smul_smul,mul_comm d.y,←add_smul]
  norm_num

theorem mean_E : frozen d.dE=(2/3:ℝ) • (d.x*d.E) := by
  rw [dE,sub_mul,smul_mul_assoc,one_mul,map_add,map_smul,map_sub,map_sub,map_smul,
    d.px.pull,d.py.pull,d.pE.pull,f_U,f_V,d.mean_W,mul_zero,sub_zero,mul_smul_comm,
    mul_one,mul_smul_comm,mul_comm d.E,c]
  module

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.mean_W
#print axioms ClosedSimilarity.Limits.Exponential.Frame.mean_y
#print axioms ClosedSimilarity.Limits.Exponential.Frame.mean_E

import SolitonClassification.Limits.AdjointWaves

/-! # Evaluate the six drift coefficients with the phase matrix -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem cubic_real (x y : ℝ) :
    principal realSource x y-crossTerm imagSource x y=drift.re x y := by
  simp only [principal,crossTerm,row_one,row_two,row_three,row_four,Quad.val,Quad.dx,Quad.dy,
    realSource,imagSource,pair_add,pair_scale,pair_r_even,pair_G_even,pair_U_odd,pair_r_odd,
    pair_G_odd,pair_U_even,pair_Uu_even,drift,Cubic.re]
  ring

theorem cubic_imag (x y : ℝ) :
    principal imagSource x y+crossTerm realSource x y=drift.im x y := by
  simp only [principal,crossTerm,row_one,row_two,row_three,row_four,Quad.val,Quad.dx,Quad.dy,
    realSource,imagSource,pair_add,pair_scale,pair_r_even,pair_G_even,pair_U_odd,pair_r_odd,
    pair_G_odd,pair_U_even,pair_Uu_even,drift,Cubic.im]
  ring

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.cubic_real
#print axioms ClosedSimilarity.Limits.Selected.cubic_imag

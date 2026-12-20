import SolitonClassification.Gap.RotatingSquare

/-! # Two independent wave symmetries cancel the mean of the first-order forcing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def strain (P Q : Wave) := u*P-vW*Q
def shear (P Q : Wave) := vW*P+u*Q

theorem strain_re : avg (strain A B)=0 := by
  apply odd_zero
  simp only [strain,A,B,reflected_mul,map_sub,map_smul,reflect_u,reflect_v,reflect_U,
    reflect_G,reflect_r,smul_neg,neg_sub_neg,neg_mul]
  ring

theorem shear_re : avg (shear A B)=0 := by
  apply flip_zero
  simp only [shear,A,B,map_mul,map_add,map_sub,map_smul,flip_u,flip_v,flip_U,
    flip_G,flip_r,smul_neg,neg_sub_neg,neg_mul]
  ring

theorem strain_im : avg (strain C E)=0 := by
  apply flip_zero
  simp only [strain,C,E,map_mul,map_add,map_sub,map_smul,flip_u,flip_v,flip_U,
    flip_G,flip_r,smul_neg,neg_mul]
  ring

theorem shear_im : avg (shear C E)=0 := by
  apply odd_zero
  simp only [shear,C,E,reflected_mul,map_add,map_sub,map_smul,reflect_u,reflect_v,
    reflect_U,reflect_G,reflect_r,smul_neg,neg_sub_neg,neg_mul]
  ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.strain_re
#print axioms ClosedSimilarity.Limits.Selected.Gap.shear_re
#print axioms ClosedSimilarity.Limits.Selected.Gap.strain_im
#print axioms ClosedSimilarity.Limits.Selected.Gap.shear_im

import SolitonClassification.Limits.MomentAlgebra

/-! # Only the first coordinate requires a reduction, whose cost is at most five -/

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

theorem cost_E : d.Cost d.E 1 1 := by
  intro T n r _ j i u v q w f
  rw [show d.E*d.atom i u v f=d.atom i (u+1) v f by
    rw [atom,atom,pow_succ];ring,one_mul]
  exact j _ _ _ q (by omega) _

theorem cost_y : d.Cost d.y 1 1 := by
  intro T n r _ j i u v q w f
  rw [show d.y*d.atom i u v f=d.atom i u (v+1) f by
    rw [atom,atom,pow_succ];ring,one_mul]
  exact j _ _ _ q (by omega) _

theorem reduce_x (j k : ℕ) (f : Wave) :
    d.x*d.atom 1 j k f=d.atom 0 (j+1) k f-d.atom 0 j (k+2) f-d.c • d.atom 0 j k f := by
  simp only [atom,pow_zero,pow_one,one_mul]
  calc
    _ = (d.x^2)*(d.E^j*d.y^k*lift f) := by ring
    _ = _ := by rw [d.x_sq,sub_mul,sub_mul,smul_mul_assoc,one_mul];ring

theorem cost_x : d.Cost d.x 1 5 := by
  intro T n r p j i u v q w f
  have a := norm_nonneg f
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp q with rfl|rfl
  · rw [show d.x*d.atom 0 u v f=d.atom 1 u v f by simp [atom,mul_assoc]]
    exact (j _ _ _ le_rfl (by omega) _).trans
      (mul_le_mul_of_nonneg_right (by linarith) a)
  rw [d.reduce_x,map_sub,map_sub,map_smul,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos d.c_pos]
  have z := add_le_add ((abs_sub _ _).trans
    (add_le_add (j 0 (u+1) v (by omega) (by omega) f) (j 0 u (v+2) (by omega) (by omega) f)))
    (mul_le_mul d.c_le (j 0 u v (by omega) (by omega) f) (abs_nonneg _) (by norm_num))
  exact z.trans (le_of_eq (by ring))

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_x
#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_E
#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_y

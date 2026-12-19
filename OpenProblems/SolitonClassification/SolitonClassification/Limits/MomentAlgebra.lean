import SolitonClassification.Limits.MomentNorm

/-! # Scalar and phase coefficients do not increase degree -/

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

namespace Cost
variable {d} {l : ℕ} {F G : Test} {A B : ℝ}

theorem sub (a : d.Cost F l A) (b : d.Cost G l B) : d.Cost (F-G) l (A+B) := by
  intro T n r p j i u v q w f
  rw [sub_mul,map_sub,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (a T n r p j i u v q w f)
    (b T n r p j i u v q w f))

theorem smul (a : d.Cost F l A) (c : ℝ) :
    d.Cost (c • F) l ((|c|)*A) := by
  intro T n r p j i u v q w f
  rw [smul_mul_assoc,map_smul,smul_eq_mul,abs_mul,mul_assoc (|c|),mul_assoc (|c|)]
  exact mul_le_mul_of_nonneg_left (a T n r p j i u v q w f) (abs_nonneg _)

theorem scale (a : d.Cost F l A) (p : 0≤A) {c : ℝ} (b : |c|≤1) :
    d.Cost (c • F) l A :=
  (a.smul c).mono le_rfl (mul_le_of_le_one_left p b)

end Cost

theorem cost_phase (g : Wave) : d.Cost (lift g) 0 ‖g‖ := by
  intro T n r p j i u v q w f
  rw [show lift g*d.atom i u v f=d.atom i u v (g*f) by
    rw [atom,atom,map_mul];ring,mul_comm (‖g‖) r,mul_assoc]
  exact (j _ _ _ q w _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) p)

theorem cost_zero : d.Cost 0 0 0 := by
  simpa only [map_zero,norm_zero] using d.cost_phase 0

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.Cost.smul
#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_phase

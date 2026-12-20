import SolitonClassification.Transverse.TransverseControl

/-! # Recover the transverse position from the two approximate first integrals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)
variable {t : ℝ}

def horizontalEnergy (s : ℝ) := (p.flow.Y s).re^2 + 6*γ*(p.rootVector s).re^2
def height (s : ℝ) := p.z.R^2*(p.flow.Y s).im

theorem read_height (s : ℝ) :
    p.horizontalEnergy s * p.height s =
      (p.flow.Y s).re*(p.z.R^2*(p.tensor s).im)/2 +
      6*γ*(p.rootVector s).re*p.scaledCross s := by
  simp [horizontalEnergy,height,scaledCross,tensor,cross,pow_two,Complex.mul_re,Complex.mul_im]
  ring

theorem tensor_axis : (p.tensor p.t).im = 0 := by
  have h : p.flow.e p.t = -1 := by
    rw [p.flow.frame (p.live p.time_window)]
    change ((p.z.motion.m p.t:ℂ)^2+(p.z.motion.v p.t:ℂ)*Complex.I)*p.z.x.T p.half = _
    simp [p.peak.1,p.peak.2,p.tangent]
  have y : (p.flow.Y p.t).re = 0 := p.horizontal
  simp [tensor,p.root_form p.time_window,h,pow_two,Complex.mul_im,y]

theorem tilt {C : ℝ} (a : UniformCost C) (k : p.Floor) (l : 0 ≤ t) (u : t ≤ p.t) :
    |p.z.R^2*(p.tensor t).im| ≤ tensorCost c C/p.z.R^2 := by
  have z := (Complex.abs_im_le_norm _).trans (p.tensor_error a k l u p.times.2)
  rw [Complex.sub_im,p.tensor_axis,zero_sub,abs_neg] at z
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h := p.z.pos
  exact (mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans_eq (by field_simp)

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.read_height
#print axioms ClosedSimilarity.Limits.Ray.Trip.tilt

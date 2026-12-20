import SolitonClassification.Transverse.RemoveCorrection

/-! # Uniform control of the tensor and a decaying matching error in inner time -/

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
variable {C s : ℝ}

def innerTime (x : ℝ) := x/p.z.R^4
def scaledCross (t : ℝ) := p.z.R^2*p.cross t

theorem tensor_error (a : UniformCost C) (k : p.Floor)
    (l : 0 ≤ s) (m : s ≤ t) (n : t ≤ rightTime) :
    ‖p.tensor t - p.tensor s‖ ≤ tensorCost c C/p.z.R^4 := by
  have r := p.z.pos
  have b := p.slope_pos
  have q := zero_lt_one.trans_le a.large
  have y := p.layer_pos
  have g : 0 < tensorCost c C := by unfold tensorCost;positivity
  have e := (p.tensor_span a k l m n).trans
    (div_le_div_of_nonneg_left g.le (Real.sqrt_pos.mpr y)
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right l)))
  have d : √p.layer = 1/p.z.R^2 := by
    rw [layer,Real.sqrt_div zero_le_one,Real.sqrt_one,show p.z.R^4=(p.z.R^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  rw [d,show p.flow.h = p.z.R^6 from rfl] at e
  rw [le_div_iff₀ (by positivity : 0 < p.z.R^4)]
  field_simp at e
  linarith only [e]

theorem matching (a : UniformCost C) (k : p.Floor) {x : ℝ}
    (l : 0 ≤ x) (m : p.innerTime x ≤ t) (n : t ≤ rightTime) :
    |p.scaledCross t-p.scaledCross (p.innerTime x)| ≤ crossCost c C/(1+x) := by
  have r := p.z.pos
  have h : 0 < 1+x := by positivity
  have d : p.layer+p.innerTime x = (1+x)/p.z.R^4 := by unfold layer innerTime;ring
  have e := p.cross_span (s := p.innerTime x) a k (div_nonneg l (pow_nonneg r.le 4)) m n
  rw [show p.flow.h = p.z.R^6 from rfl,d] at e
  rw [scaledCross,scaledCross,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  field_simp at e ⊢
  linarith only [e]

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.tensor_error
#print axioms ClosedSimilarity.Limits.Ray.Trip.matching

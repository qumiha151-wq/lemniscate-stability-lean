import SolitonClassification.Gap.CircleMoment

/-! # A continuous identity through the collapsed phase where division by y fails. -/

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

def top (b : Cubic) (x y : ℝ) := (topR b x y:ℂ)+(topI b x y:ℂ)*Complex.I

def defect (b : Cubic) (k : ℝ) := (↑(beta b/8*k^4 : ℝ) : ℂ)*Complex.I

theorem top_scale (b : Cubic) (x y q : ℝ) :
    top b (q*x) (q*y)=(q:ℂ)^5*top b x y := by
  unfold top topR topI
  push_cast
  ring

theorem through_zero (b : Cubic) (k : ℝ) :
    action b k 0 0 (driftX k 0) (driftY 0)=defect b k := by
  unfold action driftX driftY dFourthR dFourthI poly defect
  push_cast
  ring

theorem polar_residue (b : Cubic) {k q x y : ℝ} (w : k≠0)
    (u : y=k*q) (a : (q*x)^2+(q*y)^2=k*(q*y)) :
    (q:ℂ)^3/k*top b x y =
      action b k (q*x) (q*y) (driftX k (q*y)) (driftY (q*x))-defect b k := by
  by_cases e : q=0
  · simp [e,through_zero]
  have v := on_circle b a
  rw [show ((topR b (q*x) (q*y):ℂ)+
      ↑(topI b (q*x) (q*y)+beta b/8*k^4*(q*y) : ℝ)*Complex.I)=
      top b (q*x) (q*y)+↑(q*y:ℝ)*defect b k by
        unfold top defect;push_cast;ring,top_scale] at v
  have d : (q:ℂ)≠0 := by exact_mod_cast e
  have c : (k:ℂ)≠0 := by exact_mod_cast w
  apply mul_left_cancel₀ (show ((q*y:ℝ):ℂ)≠0 by rw [u];push_cast;exact mul_ne_zero d (mul_ne_zero c d))
  rw [mul_sub,v,add_sub_cancel_right]
  conv_lhs => lhs;rw [u]
  push_cast
  field_simp

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.through_zero
#print axioms ClosedSimilarity.Limits.Selected.Gap.polar_residue

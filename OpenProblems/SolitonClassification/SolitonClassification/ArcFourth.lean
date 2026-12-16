import SolitonClassification.MomentScaleBound

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable (m : Marked)

def second (s : ℝ) := -m.across s - m.curve.k s^3/2

def fourth (s : ℝ) :=
  m.dil*m.curve.k s-m.curve.k s^5/2 + m.along s*m.curve.v s -
    3*m.curve.k s*m.curve.v s^2 - 5/2*m.curve.k s^2*second m s

def fifth (s : ℝ) :=
  (2*m.dil-5/2*m.curve.k s^4 + m.curve.k s*m.across s-3*m.curve.v s^2)*m.curve.v s+
    (m.along s-11*m.curve.k s*m.curve.v s)*second m s -
      5/2*m.curve.k s^2*m.jerk s

theorem fourth_rate (s : ℝ) : HasDerivAt m.jerk (fourth m s) s := by
  have q := m.curve.dk s
  have r := m.v_rate s
  apply ((((q.mul (m.along_rate s)).sub_const m.rot)).sub
    ((((q.pow 2).const_mul (3/2)).mul r))).congr_deriv
  unfold fourth second
  simp only [Pi.pow_apply]
  ring

theorem fifth_rate (s : ℝ) : HasDerivAt (fourth m) (fifth m s) s := by
  have q := m.curve.dk s
  have r := m.v_rate s
  have a : HasDerivAt (second m) (m.jerk s) s := m.jerk_rate s
  apply (((((q.const_mul m.dil).sub ((q.pow 5).div_const 2)).add
    ((m.along_rate s).mul r)).sub ((q.const_mul 3).mul (r.pow 2))).sub
      (((q.pow 2).const_mul (5/2)).mul a)).congr_deriv
  unfold fifth second
  simp only [Pi.pow_apply]
  ring

theorem fourth_cont : Continuous (fourth m) :=
  continuous_iff_continuousAt.mpr fun s => (fifth_rate m s).continuousAt

theorem fifth_cont : Continuous (fifth m) := by
  have c := m.curve.continuous_k
  have d : Continuous m.curve.v := continuous_iff_continuousAt.mpr fun t => (m.v_rate t).continuousAt
  have u := m.along_cont
  have v := m.across_cont
  have w : Continuous m.jerk :=
    continuous_iff_continuousAt.mpr fun s => (fourth_rate m s).continuousAt
  unfold fifth second
  fun_prop

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.fourth_rate
#print axioms ClosedSimilarity.ShapeMoments.Shooting.fifth_rate
#print axioms ClosedSimilarity.ShapeMoments.Shooting.fifth_cont

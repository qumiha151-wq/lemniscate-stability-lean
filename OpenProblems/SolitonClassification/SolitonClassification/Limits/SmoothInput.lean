import SolitonClassification.Limits.PhasePrimitive

/-! # Regularity in all phase data including the high-stress endpoint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def inputSpeed (q : Input) := speed q.1.1 q.1.2.1 q.1.2.2.1 q.2
def inputField (q : Input) := field q.1.1 q.1.2.1 q.1.2.2.1 q.2
def gain (q : Input) := q.1.2.1*load q.1.2.1 q.1.2.2.1 q.2/(W q.2*√(W q.2))

theorem primitive_smooth {q : Input} (h : 0<W q.2) :
    ContDiffAt ℝ 2 primitive q := by
  have r := (Real.sqrt_pos.mpr h).ne'
  unfold primitive modes triple A B W X Y
  dsimp only [W] at h r
  fun_prop (disch := positivity)

theorem gain_smooth {q : Input} (h : 0<W q.2) :
    ContDiffAt ℝ 1 gain q := by
  unfold gain load W X Y
  dsimp only [W] at h
  fun_prop (disch := positivity)

theorem input_smooth {q : Input} (h : 0<W q.2) (s : inputSpeed q≠0) :
    ContDiffAt ℝ 1 inputField q := by
  have i : ContDiffAt ℝ 1 inputSpeed q := by
    unfold inputSpeed speed load W X Y
    dsimp only [W] at h
    fun_prop (disch := positivity)
  apply (i.inv s).smul
  unfold raw triple load A B W X Y
  dsimp only [W] at h
  fun_prop (disch := positivity)

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.primitive_smooth
#print axioms ClosedSimilarity.Limits.Phased.input_smooth

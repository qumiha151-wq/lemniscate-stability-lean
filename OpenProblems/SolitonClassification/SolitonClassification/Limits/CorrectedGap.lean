import SolitonClassification.Limits.GapCompactness
import SolitonClassification.Limits.VectorLimit

/-! # Exact differentiation of the rescaled corrected differences -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def dGap (r c : ℕ → ℝ) (f g : ℕ → ℝ → State) (n : ℕ) (t : ℝ) :=
  gap c f g n t-(2*eps (r n)) • amplified primitive r c f g n t

def velocity (r c : ℕ → ℝ) (f g : ℕ → ℝ → State) (n : ℕ) (t : ℝ) :=
  c n • (mean (f n t)-mean (g n t))+eps (r n) • amplified error r c f g n t

namespace Pair
variable {r c : ℕ → ℝ} {f g : ℕ → ℝ → State} {z : State}
    (a : Pair r c f g z)
include a

theorem difference_d (n : ℕ) (x : ℝ) :
    HasDerivAt (dGap r c f g n) (velocity r c f g n x) x := by
  have e : dGap r c f g n =
      (c n) • (corrected (r n) (f n)-corrected (r n) (g n)) := by
    funext t
    simp only [dGap,gap,amplified,Pi.smul_apply,Pi.sub_apply,corrected,smul_sub,
      smul_comm (c n) (2*eps (r n))]
    abel
  rw [e]
  apply ((((a.first n).corrected_d x).sub ((a.second n).corrected_d x)).const_smul
    (c n)).congr_deriv
  simp only [velocity,amplified,smul_add,smul_sub,smul_comm (c n) (eps (r n))]
  abel

end Pair

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Pair.difference_d

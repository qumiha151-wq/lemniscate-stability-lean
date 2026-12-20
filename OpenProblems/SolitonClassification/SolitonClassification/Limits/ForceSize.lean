import SolitonClassification.Limits.SupportConstraint
import SolitonClassification.Limits.GeometricExponential

/-! # Bound each transverse error directly by the rotation coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

theorem defect (p : Exponential.Circuit) : |p.a-1|≤|p.b| := by
  rw [abs_of_nonpos (sub_nonpos.mpr p.a_le)]
  linarith only [p.lower_a]

theorem force_size (t : ℝ) (g : p.slow.Chart) :
    |ex p t|≤2*|p.b| ∧ |ey p t|≤2*|p.b| := by
  have c : |p.slow.cosine t|≤1 := by
    nlinarith only [p.slow.angle_sum (g.live t),sq_abs (p.slow.cosine t),sq_nonneg (p.slow.v t)]
  have v := p.slow.v_bound (g.live t)
  have m {a x : ℝ} (i : |a|≤|p.b|) (j : |x|≤1) : |a*x|≤|p.b| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left j (abs_nonneg _)).trans (by rwa [mul_one])
  rw [two_mul,ex,ey]
  exact ⟨(abs_add_le _ _).trans (add_le_add (m (defect p) c) (m le_rfl v)),
    (abs_add_le _ _).trans (add_le_add (m (by rw [abs_neg];exact defect p) v) (m le_rfl c))⟩

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.defect
#print axioms ClosedSimilarity.Limits.Selected.Physical.force_size

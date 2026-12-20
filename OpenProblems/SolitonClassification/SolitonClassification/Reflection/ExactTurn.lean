import SolitonClassification.Reflection.AngularNormalization

/-! # The normalized real-valued turn is exact at every large finite index -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def readout (v : End) (n : Index) : End × ℝ := (v,realSeries v n)

theorem count_small {j : ℕ} (p : 0<j) (H : ℝ) : j*small j H=2*H/period := by
  have := period_pos
  rw [small,span]
  field_simp

theorem Hits.turn {j : ℕ} {z : ℝ → State} {t H : ℝ} (h : Hits t H j z) (p : 0<j)
    (m : 0<divFactor (readout (H,z 1) j)) :
    normalized (readout (H,z 1) j)=j^2*delta (z 1) := by
  have e : delta (z 1)*divFactor (readout (H,z 1) j)=small j H^2*(z 1).2.2 := by
    rw [←h.scaled p,delta,readout,divFactor,realSeries_count]
    have k := pi_pos
    field_simp
  change (2*H/period)^2*((z 1).2.2/divFactor (readout (H,z 1) j))=_
  rw [←count_small p,mul_pow,mul_assoc,←mul_div_assoc,←e,mul_div_cancel_right₀ _ m.ne']

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.turn

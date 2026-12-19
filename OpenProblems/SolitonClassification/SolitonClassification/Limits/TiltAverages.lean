import SolitonClassification.Limits.TransportBound

/-! # Exact phase moments at the crest, including the mixed moment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

theorem v_two : avg (vW*vW)=2/3 := by
  have h : vW*vW + mW^4=1 := by
    apply wave_ext
    intro t
    change atPhase vW t * atPhase vW t + atPhase mW t ^ 4=1
    rw [at_v,at_m,←sq]
    linarith [oval (t+crest)]
  have e := congrArg avg h
  have j := avg_const 1
  rw [one_smul] at j
  rw [map_add,m_four,j] at e
  linarith

theorem f_V : frozen V₀=0 := by rw [V₀,frozen_lift,odd_zero reflect_v,zero_smul]
theorem f_U : frozen U=γ • (1:Test) := by rw [U,frozen_lift,m_two]

theorem f_VU : frozen (V₀*U)=0 := by
  rw [V₀,U,←map_mul,frozen_lift,odd_zero,zero_smul]
  rw [reflected_mul,reflected_pow,reflect_v,reflect_m,neg_mul]

theorem f_UU : frozen (U*U)=(1/3:ℝ) • (1:Test) := by
  rw [U,←map_mul,frozen_lift,←pow_add,m_four]

theorem f_VV : frozen (V₀*V₀)=(2/3:ℝ) • (1:Test) := by
  rw [V₀,←map_mul,frozen_lift,v_two]

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.f_VU
#print axioms ClosedSimilarity.Limits.Exponential.f_UU
#print axioms ClosedSimilarity.Limits.Exponential.f_VV

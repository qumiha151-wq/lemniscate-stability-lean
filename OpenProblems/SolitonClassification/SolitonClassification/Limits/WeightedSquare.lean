import SolitonClassification.Limits.PositiveAverage

/-! # A single weighted square proves the strict moment bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

/-- Complete the square in the moments of degrees one to five. -/
def test := (25:ℝ) • u-(420*γ) • (u^2)+(150+1764*γ^2) • (u^3)-
  (1260*γ) • (u^4)+(225:ℝ) • (u^5)

theorem test_value (x : ℝ) :
    atPhase test x=atPhase u x*(5-42*γ*atPhase u x+15*atPhase u x^2)^2 := by
  change 25*atPhase u x-420*γ*atPhase u x^2+(150+1764*γ^2)*atPhase u x^3-
    1260*γ*atPhase u x^4+225*atPhase u x^5=_
  ring

theorem test_mean : avg test=γ*(5292/5*γ^2-220) := by
  simp only [test,map_add,map_sub,map_smul,smul_eq_mul,mean_u,second,third,fourth,fifth]
  ring

theorem strict_lower : 275/1323<γ^2 := by
  by_contra! v
  have i := γ_pos
  have a : γ<10/21 := by nlinarith
  have b : 0<atPhase test 0 := by
    have e : atPhase u 0=1 := by
      change atPhase mW 0^2=1
      rw [at_m,zero_add,crest_data.1,one_pow]
    rw [test_value,e]
    exact mul_pos one_pos (sq_pos_of_pos (by linarith))
  have j : 0<avg test := by
    rw [avg_eq]
    apply div_pos _ cycle_pos
    exact intervalIntegral.integral_pos cycle_pos (at_c _).continuousOn
      (fun t _ => by rw [test_value];exact mul_nonneg (u_nn t) (sq_nonneg _))
      ⟨0,left_mem_Icc.mpr cycle_pos.le,b⟩
  rw [test_mean] at j
  linarith only [v,pos_of_mul_pos_right j i.le]

theorem offset_gap : driftSlope γ < driftOffset γ h :=
  split_window γ_pos h_nn (mul_pos γ_pos (by linarith only [strict_lower]))

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.test_mean
#print axioms ClosedSimilarity.Limits.Selected.strict_lower
#print axioms ClosedSimilarity.Limits.Selected.offset_gap

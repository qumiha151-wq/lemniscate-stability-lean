import LengthGrowth.TwoEnds.WholeEstimate

/-! # An exact primitive in time with the exponential weight accounted for -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

variable (c : Chart (farL a.w + J) η) (b : Chart (farEven a.w + K) η)

theorem sectors_sum (p q u v : H) (r : ℝ) :
    sectors (p + r • u,q + r • v) = sectors (p,q) + r • sectors (u,v) := by
  change sectors.toContinuousLinearMap ((p,q) + r • (u,v)) = _
  rw [map_add,ContinuousLinearMap.map_smul_of_tower]
  rfl

theorem center_primitive (g : WholeLoad) (s t : ℝ) :
    traceMap c b t g 0 - traceMap c b s g 0 =
      ∫ r in s..t, rateMap c b g r + η • spaceMap c b g r 0 := by
  let f := loadOdd g
  let h := loadEven g
  have d := sector_integral (rate_mem η (c.P f) (c.Q f)) (rate_mem η (b.P h) (b.Q h)) s t
  rw [← c.trace_eq,← b.trace_eq] at d
  rw [traceMap_zero,traceMap_zero,← map_sub]
  apply d.symm.trans
  apply intervalIntegral.integral_congr_ae
  filter_upwards [spaceMap_ae c b g,rateMap_ae c b g] with r hp hq _
  rw [hp,hq,reconstructed_zero,rateFn,rateFn,sectors_sum]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.center_primitive

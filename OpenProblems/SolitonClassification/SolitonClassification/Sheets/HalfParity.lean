import SolitonClassification.Sheets.ResponseRates

/-! # All terms involving the longitudinal body coordinate cancel between the two half waves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
variable {θ : ℝ} {z : Frame} (k : Zero θ) (i : 0<z.1.2)
include k i

theorem depth_gap (t : ℝ) :
    depth θ z t-depth (θ+span) z t= -(2*z.1.1.2/3)*(readU θ t*readCos θ t) := by
  have d (u : ℝ) : HasDerivAt
      (fun s => depth θ z s-depth (θ+span) z s- -(2*z.1.1.2/3)*(readU θ s*readCos θ s))
      0 u := by
    apply (((depth_d θ i u).sub (depth_d (θ+span) i u)).sub
      ((product_d θ u).const_mul (-(2*z.1.1.2/3)))).congr_deriv
    simp only [load,shift_V,shift_C]
    ring
  have b := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t 0
  apply sub_eq_zero.mp
  simpa only [depth,model_zero,Prod.fst_zero,Prod.snd_zero,sub_self,
    show readU θ 0=0 by simpa [readU,probeAt] using! k,zero_mul,mul_zero] using b

theorem azimuth_sum (t : ℝ) :
    azimuth θ z t+azimuth (θ+span) z t=
      (2*z.1.1.2/(3*z.1.2))*(readU θ t*readV θ t-widthTime*t) := by
  have d (u : ℝ) : HasDerivAt
      (fun s => azimuth θ z s+azimuth (θ+span) z s-
        (2*z.1.1.2/(3*z.1.2))*(readU θ s*readV θ s-widthTime*s)) 0 u := by
    apply (((azimuth_d θ i u).add (azimuth_d (θ+span) i u)).sub
      (((moment_d θ u).sub (hasDerivAt_const_mul widthTime)).const_mul
        (2*z.1.1.2/(3*z.1.2)))).congr_deriv
    simp only [load,shift_V,shift_C]
    ring
  have b := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t 0
  apply sub_eq_zero.mp
  simpa only [azimuth,model_zero,Prod.snd_zero,add_zero,sub_self,
    show readU θ 0=0 by simpa [readU,probeAt] using! k,zero_mul,mul_zero] using b
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.depth_gap
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.azimuth_sum

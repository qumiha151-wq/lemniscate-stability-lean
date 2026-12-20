import SolitonClassification.Gap.AngularScale

/-! # The apparent angular singularity absorbs three powers of the height -/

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

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem clock (t : ℝ) : |s.vU t|=3*s.pace t := by
  have h := congrArg abs (show s.sig*s.vU t=3*s.pace t by
    unfold Support.pace Support.vU
    ring)
  rwa [abs_mul,s.unit,one_mul,abs_of_pos (mul_pos (by norm_num) (d.positive _))] at h

theorem speed_lower (t : ℝ) : s.ν*s.height t≤320*s.rad t* |s.vU t| := by
  rw [d.clock]
  have h := mul_le_mul_of_nonneg_left (d.pace t) (s.rp t).le
  linarith only [h,d.vertical t,mul_pos (s.rp t) (d.positive t)]

theorem κ_bound (t : ℝ) : |s.κ t| *s.height t^3≤320*ceiling^2 := by
  have h := pow_le_pow_left₀ (mul_pos s.νp (s.hp t)).le (s.vh t) 2
  have v := abs_pos.mpr (d.vU_ne t)
  have i := s.rp t
  rw [Support.κ,abs_div,abs_of_pos (div_pos (pow_pos s.νp _) (s.wp t)),←s.eq t]
  field_simp
  calc
    _ = (s.ν*s.height t)^2*s.ν*(s.ν*s.height t) := by ring
    _ ≤ ceiling^2*s.rad t*(320*s.rad t* |s.vU t|) :=
      mul_le_mul (mul_le_mul h (s.low t) s.νp.le (sq_nonneg _)) (d.speed_lower _)
        (mul_pos s.νp (s.hp _)).le (mul_nonneg (sq_nonneg _) i.le)
    _ = _ := by ring

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.clock
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.κ_bound

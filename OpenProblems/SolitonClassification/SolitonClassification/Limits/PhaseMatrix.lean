import SolitonClassification.Limits.PhaseBlocks

/-! # Four rows of phase averages, with every entry derived from periodic integrals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

variable (a b c d e f : ℝ)

theorem pair_r_odd : pair r (oddPart a b c d e f)=
    a*h+b*(γ*h)+c*((h+2*(γ/5-γ^3))/3)+d*(γ^2-1/3)+e*(-2*γ/15)+f*(γ^2/5-5/63) := by
  simp only [oddPart,pair_add,pair_scale,pair_rr0,pair_rr1,pair_rr2,pair_rG]
  norm_num [mean_u,second,third,fourth]
  ring

theorem pair_G_odd : pair G (oddPart a b c d e f)=
    a*(γ^2-1/3)+b*(-2*γ/15)+c*(γ^2/5-5/63)+d*(4*γ/5)+e*(4/21)+f*(4*γ/15) := by
  simp only [oddPart,pair_add,pair_scale,pair_Gr,pair_GG]
  norm_num [mean_u,second,third,fourth,fifth]
  ring

theorem pair_U_even : pair (U*u^0) (evenPart a b c d e f)=
    a*(2*γ)+b*(2/3)+c*(6*γ/5)+d*(10/21)+e*(γ^2-1/3)+f*(-2*γ/15) := by
  simp only [evenPart,pair_add,pair_scale,pair_UU,pair_Uv]
  norm_num [mean_u,second,third,fourth]
  ring

theorem pair_Uu_even : pair (U*u^1) (evenPart a b c d e f)=
    a*(2/3)+b*(6*γ/5)+c*(10/21)+d*(14*γ/15)+e*(-2*γ/15)+f*(γ^2/5-5/63) := by
  simp only [evenPart,pair_add,pair_scale,pair_UU,pair_Uv]
  norm_num [mean_u,second,third,fourth,fifth]
  ring

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.pair_r_odd
#print axioms ClosedSimilarity.Limits.Selected.pair_G_odd
#print axioms ClosedSimilarity.Limits.Selected.pair_U_even
#print axioms ClosedSimilarity.Limits.Selected.pair_Uu_even

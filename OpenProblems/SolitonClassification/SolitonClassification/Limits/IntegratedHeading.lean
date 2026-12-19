import SolitonClassification.Limits.LeastClosure

/-! # Recover the lifted tangent angle from the integral of curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem tangent_integral (s : ℝ) :
    r.tangent s=spin (cumulative r.k s)*r.tangent 0 := by
  let g t := r.tangent t/spin (cumulative r.k t)
  have d (t : ℝ) : HasDerivAt g 0 t := by
    have e := (((cumulative_d r.k_c t).ofReal_comp).mul_const Complex.I).cexp
    apply ((r.tangent_d _).div e (Complex.exp_ne_zero _)).congr_deriv
    rw [show (r.k t:ℂ)*Complex.I*r.tangent t*Complex.exp _-
          r.tangent t*(Complex.exp _*((r.k t:ℂ)*Complex.I))=0 by ring,zero_div]
  have k := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) s 0
  have j : g 0=r.tangent 0 := by simp [g,cumulative,spin_zero]
  rw [j] at k
  rw [mul_comm]
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp k

theorem heading_zero : r.headingAt 0=0 := by
  rw [headingAt,Function.comp_apply,r.phase_zero,heading,waveAngle,zero_add,crest_data.2,r.psi_zero]
  simp

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.tangent_integral
#print axioms ClosedSimilarity.Limits.Branch.ArcData.heading_zero

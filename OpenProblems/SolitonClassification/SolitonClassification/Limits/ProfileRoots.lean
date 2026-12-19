import SolitonClassification.Limits.ProfileCycle

/-! # The new profiles have a support period with precisely two sign-changing zeros -/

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

theorem support_period {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) :
    (r.profile i j).SupportLap (r.length/(r.profile i j).A) := by
  have b (t : ℝ) := r.projection_step t
  have w (t : ℝ) := (r.supports i j _).trans ((b t).trans (r.supports i j _).symm)
  have a := (r.profile i j).Ap
  constructor
  · exact div_pos r.length_pos a
  · rw [mul_div_cancel₀ _ a.ne'];exact r.k_step
  · rw [mul_div_cancel₀ _ a.ne'];exact r.v_step
  · rw [mul_div_cancel₀ _ a.ne']
    intro s
    simpa using! congrArg Complex.im (w s)
  rw [mul_div_cancel₀ _ a.ne']
  intro s
  simpa using! congrArg Complex.re (w s)

theorem two_roots {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) :
    (r.profile i j).TwoRoots := by
  refine ⟨_,r.support_period i j,?_⟩
  have a := (r.profile i j).Ap
  rw [Profile.zerosOn,Profile.arcAt,Profile.arcAt,mul_zero,add_zero,mul_div_cancel₀ _ a.ne']
  simpa only [Nat.cast_one,one_mul,mul_one] using! r.regular_crossings 1 (r.profile i j).o

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.support_period
#print axioms ClosedSimilarity.Limits.Branch.ArcData.two_roots

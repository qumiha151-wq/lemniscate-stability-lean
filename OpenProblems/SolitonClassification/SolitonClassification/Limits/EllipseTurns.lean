import SolitonClassification.Limits.EllipseWeight
import SolitonClassification.Limits.EllipseLength

/-! # A closed ellipse makes a positive integer number of full turns -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace ClosedTrace
variable {Y W : ℝ → ℂ} {L s t : ℝ} (a : ClosedTrace Y W L)
include a


theorem revolutions (h : Ellipse Y W) :
    ∃ q : ℕ, 1≤q ∧ angleFrom W 0 L=q*(2*π) := by
  have e : Y L=Y 0 := by simpa only [zero_add] using a.yp 0
  have b := congrArg (fun z => inner ℝ z (Y 0))
    (((h.2.2.2.2.2.2 L).2.1).symm.trans e)
  rw [inner_add_left,mul_comm (Y 0),mul_comm (companion W 0),
    ←Complex.real_smul,←Complex.real_smul,real_inner_smul_left,real_inner_smul_left,
    h.2.2.2.1,real_inner_self_eq_norm_sq,mul_zero,add_zero] at b
  have i : cos (angleFrom W 0 L)=1 :=
    mul_right_cancel₀ (sq_pos_of_pos h.1).ne' (b.trans (one_mul _).symm)
  obtain ⟨n,k⟩ := (Real.cos_eq_one_iff _).mp i
  have u := h.2.2.2.2.1 a.positive
  rw [angle_self,←k] at u
  have g : 0<(n:ℝ) := pos_of_mul_pos_left u (by positivity)
  have j : 0<n := by exact_mod_cast g
  refine ⟨n.toNat,by omega,?_⟩
  rw [←k,←Int.cast_natCast,Int.toNat_of_nonneg j.le]

end ClosedTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ClosedTrace.revolutions

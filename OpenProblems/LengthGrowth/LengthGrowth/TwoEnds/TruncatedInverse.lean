import LengthGrowth.TwoEnds.UniformShift

/-! # A right inverse for the truncated linearization on two unequal growing arms -/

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

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Cut
variable {M : ArmModel a}

/-- The auxiliary center model has been eliminated. This is uniform for
all sufficiently large, independently chosen left and right lengths. -/
theorem truncated_inverse (h : Matching.Front a) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ UniformInverse a.w η (TruncatedLaw a) := by
  obtain ⟨M⟩ := arm_model h
  obtain ⟨η,b,p,q,r⟩ := reference_inverse M h e
  exact ⟨η,b,p,q,r.shift (change_shift M h)⟩

theorem physical_weight (h : Matching.Front a) {σ : ℝ} (p : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ η < min (1/8) (σ * a.w / 2) ∧ UniformInverse a.w η (TruncatedLaw a) := by
  have hw : 0 < a.w := by linarith [h.freq.1]
  obtain ⟨η,b,u,k,r⟩ := truncated_inverse h (show 0 < σ * a.w / 2 by positivity)
  exact ⟨η,b,lt_min k u,r⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.truncated_inverse
#print axioms LengthGrowth.TwoEnds.physical_weight

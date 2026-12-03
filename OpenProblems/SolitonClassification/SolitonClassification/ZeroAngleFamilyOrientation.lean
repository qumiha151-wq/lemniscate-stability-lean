import SolitonClassification.ZeroAngleOrientation
import SolitonClassification.ZeroAngleVerified

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle

def oppositeAngle (θ : AngleInterval) : AngleInterval := ⟨-θ.val,by simpa using θ.property⟩

theorem branch_reverses (θ : AngleInterval) :
    reverseSeed (branch θ)=branch (oppositeAngle θ) :=
  opposite_root center_track wide_track θ.property (branch_spec θ).1 (branch_spec _).1
    (branch_spec θ).2.1 (branch_spec _).2.1

theorem branch_length_even (θ : AngleInterval) : branch (oppositeAngle θ) 2=branch θ 2 := by
  rw [←branch_reverses]
  rfl

#print axioms branch_reverses
#print axioms branch_length_even
end ClosedSimilarity.AxisReturn.ZeroAngle

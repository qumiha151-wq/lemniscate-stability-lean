import LengthGrowth.ActualFlow.EndReduced
import LengthGrowth.ActualFlow.RotatingPhysical

/-! The length predicted by the solved scalar equation. The shift in
physical time allows the choice of a positive time as a new initial time.
A realization of these lengths by a flow is a separate assertion. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open FreeElasticScalar

def lengthModel (ℓ : ℝ → ℝ) (t : ℝ) :=
  4 * fourthRoot (1+2*t) * ℓ (clock t)

def predictedLength (a : Profile) (R : ℝ) (u : ℝ → ℝ → ℝ) :=
  lengthModel (actualQuarter a R (lengthOffset a R u))

def lengthConstant (a : Profile) (R : ℝ) (u : ℝ → ℝ → ℝ) :=
  R + ∫ t, selectedRate a R u t ∂half

variable {a : Profile} {R D η P : ℝ} {u v : ℝ → ℝ → ℝ}

theorem EndPath.limit (h : EndPath a R η P u v) (H : EndReady a R D) (hη : 0 < η)
    (hP : 0 ≤ P) (hp : Real.sqrt R * P ≤ endRadius D a.w η) :
    Tendsto (fun t => actualQuarter a R (lengthOffset a R u) t - a.w*t)
      atTop (𝓝 (lengthConstant a R u)) ∧ |lengthConstant a R u - R| ≤ 3/8 := by
  have hd := h.data H hη hP hp
  have hb := h.select H hη hP hp
  refine ⟨(hb.actual H hd).2.2.2.2,?_⟩
  rw [lengthConstant,add_sub_cancel_left]
  exact abs_integral_le_integral_abs.trans (hb.variation H hd).1

theorem EndPath.leading (h : EndPath a R η P u v) (H : EndReady a R D) (hη : 0 < η)
    (hP : 0 ≤ P) (hp : Real.sqrt R * P ≤ endRadius D a.w η) (s : ℝ) :
    Tendsto (fun t => predictedLength a R u (t+s) / (fourthRoot t * Real.log t))
      atTop (𝓝 (2*a.w*fourthRoot 2)) ∧
    ∀ C : ℝ, ∀ᶠ t in atTop, C*fourthRoot t < predictedLength a R u (t+s) := by
  apply physical_growth s H.speed (h.limit H hη hP hp).1
  exact Eventually.of_forall fun t => by simp [predictedLength,lengthModel]


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.limit
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.leading

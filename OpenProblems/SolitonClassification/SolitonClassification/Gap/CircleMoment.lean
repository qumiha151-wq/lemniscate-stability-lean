import SolitonClassification.Gap.FourthPrimitives

/-! # Average the fourth moment on the limiting circle without singular integration. -/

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

def poly (k y : ℝ) := -(3/8*y^3+7/16*k*y^2+35/64*k^2*y+105/128*k^3)
def poly' (k y : ℝ) := -(9/8*y^2+7/8*k*y+35/64*k^2)

def driftX (k y : ℝ) := (k-2*y)/3
def driftY (x : ℝ) := 2*x/3

theorem moment_four {x y k : ℝ} (a : x^2+y^2=k*y) :
    driftX k y*poly k y+x*poly' k y*driftY x=y^4-35/128*k^4 := by
  simp only [poly,poly',driftX,driftY]
  linear_combination -(3/4*y^2+7/12*k*y+35/96*k^2)*a

def potential (b : Cubic) (k x y : ℝ) :=
  (fourthR b x y : ℂ)+↑(fourthI b x y-16*beta b/35*(x*poly k y))*Complex.I

def action (b : Cubic) (k x y u v : ℝ) :=
  (dFourthR b x y u v : ℂ)+
  ↑(dFourthI b x y u v-16*beta b/35*(u*poly k y+x*poly' k y*v))*Complex.I

theorem circle_step {x y k : ℝ} (a : x^2+y^2=k*y) :
    y*driftX k y=(x^2-y^2)/3 ∧ y*driftY x=2*x*y/3 := by
  unfold driftX driftY
  constructor
  · linarith
  · ring

theorem on_circle (b : Cubic) {x y k : ℝ} (a : x^2+y^2=k*y) :
    (y:ℂ)*action b k x y (driftX k y) (driftY x) =
      (topR b x y:ℂ)+↑(topI b x y+beta b/8*k^4*y : ℝ)*Complex.I := by
  obtain ⟨r,i⟩ := dFourth_linear b x y (driftX k y) (driftY x) y
  obtain ⟨u,v⟩ := circle_step a
  rw [u,v,reduce_real] at r
  rw [u,v,reduce_imag] at i
  rw [action,moment_four a,mul_add,←Complex.ofReal_mul,←r,←mul_assoc,
    ←Complex.ofReal_mul]
  have e : y*(dFourthI b x y (driftX k y) (driftY x)-
      16*beta b/35*(y^4-35/128*k^4))=topI b x y+beta b/8*k^4*y := by linarith
  rw [e]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.moment_four
#print axioms ClosedSimilarity.Limits.Selected.Gap.on_circle

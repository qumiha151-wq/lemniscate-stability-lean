import SolitonClassification.Gap.LeadingMoment

/-! # Quartic primitives remove the real part and four nonresonant modes. -/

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

def r₁ (b : Cubic) := 3*b.B/4
def r₂ (b : Cubic) := (b.C+2*b.R)/2
def r₃ (b : Cubic) := 3/8*(-b.C+2*b.S+2*r₂ b/3)
def i₁ (b : Cubic) := 3/5*(b.R-2*b.B)
def i₂ (b : Cubic) := 3/7*(-b.R+b.S-2*b.C+i₁ b)

def fourthR (b : Cubic) (x y : ℝ) :=
  r₁ b*x^4+r₂ b*x^2*y^2+r₃ b*y^4

def fourthI (b : Cubic) (x y : ℝ) :=
  i₁ b*x^3*y+i₂ b*x*y^3

def dFourthR (b : Cubic) (x y u v : ℝ) :=
  r₁ b*4*x^3*u+r₂ b*2*(x*y^2*u+x^2*y*v)+r₃ b*4*y^3*v

def dFourthI (b : Cubic) (x y u v : ℝ) :=
  i₁ b*(3*x^2*y*u+x^3*v)+i₂ b*(y^3*u+3*x*y^2*v)

theorem reduce_real (b : Cubic) (x y : ℝ) :
    dFourthR b x y ((x^2-y^2)/3) (2*x*y/3)=topR b x y := by
  simp only [dFourthR,r₁,r₂,r₃,topR]
  ring

theorem reduce_imag (b : Cubic) (x y : ℝ) :
    dFourthI b x y ((x^2-y^2)/3) (2*x*y/3)=topI b x y+16*beta b/35*y^5 := by
  simp only [dFourthI,i₁,i₂,topI,beta]
  ring

theorem dFourth_linear (b : Cubic) (x y u v k : ℝ) :
    dFourthR b x y (k*u) (k*v)=k*dFourthR b x y u v ∧
    dFourthI b x y (k*u) (k*v)=k*dFourthI b x y u v := by
  simp only [dFourthR,dFourthI]
  constructor <;> ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.reduce_real
#print axioms ClosedSimilarity.Limits.Selected.Gap.reduce_imag

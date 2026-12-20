import SolitonClassification.Counting.AngleTheorem

/-! # The obstruction coefficient for a collapsing ellipse. -/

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

def beta (b : Cubic) := (3*b.B+5*b.C+b.R+15*b.S)/8

theorem beta_value : beta drift=23/36-7*γ^2/4 := by
  rw [beta,drift]
  dsimp
  ring

theorem beta_pos : 0<beta drift := by
  have h : 0<3*γ*(23/36-7*γ^2/4) := slope_pos
  rw [beta_value]
  exact pos_of_mul_pos_right h (mul_pos (by norm_num) γ_pos).le

def fluxR (b : Cubic) (x y : ℝ) :=
  (x^2-y^2)*b.re x y+2*x*y*b.im x y

def fluxI (b : Cubic) (x y : ℝ) :=
  (x^2-y^2)*b.im x y-2*x*y*b.re x y

def topR (b : Cubic) (x y : ℝ) :=
  b.B*x^5+(-b.B+b.C+2*b.R)*x^3*y^2+(-b.C+2*b.S)*x*y^4

def topI (b : Cubic) (x y : ℝ) :=
  (b.R-2*b.B)*x^4*y+(-b.R+b.S-2*b.C)*x^2*y^3-b.S*y^5

theorem split_flux (b : Cubic) (x y : ℝ) :
    fluxR b x y=topR b x y+x*(b.A*(x^2-y^2)+2*b.P*y^2) ∧
    fluxI b x y=topI b x y+y*(b.P*(x^2-y^2)-2*b.A*x^2) := by
  simp only [fluxR,fluxI,topR,topI,Cubic.re,Cubic.im]
  constructor <;> ring

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.beta_pos
#print axioms ClosedSimilarity.Limits.Selected.Gap.split_flux

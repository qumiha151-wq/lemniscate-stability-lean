import LengthGrowth.TwoEnds.WaveRows

/-! # Cancellation of the chart velocity against the moving test -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

open Grid Arc
namespace Green
variable {P : Panel} {F : Frame} {ξ ε h p q r y c b z j κ : ℝ}

variable {H U Q R W G D : ℝ → ℝ}

def drift (P : Panel) (F : Frame) (t s g : ℝ) :=
  g - P.sign * (F.left t - P.Z F t s * F.total t)

def reduced (P : Panel) (F : Frame) (ξ t s h p g : ℝ) :=
  P.Zu F t s * low (P.freq F ξ t) h p (drift P F t s g) (P.wave F ξ t s) (P.pulse F ξ t s)

def endTerm (P : Panel) (F : Frame) (ξ t s h p q r : ℝ) :=
  P.transfer F ξ t s*h + P.factor F t *
    flux (P.freq F ξ t) h p q r (P.wave F ξ t s) (P.pulse F ξ t s)

theorem algebra (h p q y g κ c b v j α ε d m : ℝ) (u : |ε| = 1)
    (a : α = ε / d) :
    (m+ε*v)/d*c*(j*p) + α*(j*top κ h p q y c b) =
      α*j*c*(Differential.generator h p q y g + v*p) -
        α*j*low κ h p (g-ε*m) c b := by
  rcases eq_or_eq_neg_of_abs_eq (u.trans abs_one.symm) with rfl|rfl <;>
    rw [a,top,low,low,Differential.generator,Differential.generator] <;> ring

theorem change (P : Panel) (F : Frame) (ξ t s h p q y g : ℝ) (u : |P.sign| = 1) :
    P.transfer F ξ t s*(P.J t s*p) +
      P.factor F t*(P.J t s*top (P.freq F ξ t) h p q y (P.wave F ξ t s) (P.pulse F ξ t s)) =
    P.weight F ξ t s*(Differential.generator h p q y g + P.Y t s*p) -
      reduced P F ξ t s h p g := by
  have e : P.Zu F t s = P.factor F t * P.J t s := by rw [Panel.Zu,Panel.factor]; ring
  rw [Panel.transfer,Panel.Zt,P.weight_eq,reduced,e,drift,
    show F.left t + P.sign * P.Y t s - P.Z F t s * F.total t =
      (F.left t - P.Z F t s * F.total t) + P.sign * P.Y t s by ring]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ _ _ _ u rfl

end Green
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Green.change

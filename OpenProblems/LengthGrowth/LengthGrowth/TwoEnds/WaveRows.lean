import LengthGrowth.TwoEnds.GreenFlux

/-! # Absolute continuity and spatial derivatives of the moving trigonometric factors -/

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

namespace Grid
variable {ξ ε z : ℝ}

namespace Panel
variable (P : Panel) (F : Frame)

def factor (t : ℝ) := P.sign / F.width t
def freq (ξ t : ℝ) := ξ * P.factor F t

theorem weight_eq (ξ t u : ℝ) :
    P.weight F ξ t u = P.factor F t * P.J t u * P.wave F ξ t u := by
  rw [weight,Zu,factor]; ring

theorem wave_rule (ξ t u : ℝ) :
    HasDerivAt (P.wave F ξ t) (-P.freq F ξ t * P.J t u * P.pulse F ξ t u) u := by
  apply ((P.z_space F t u).const_mul ξ).cos.congr_deriv
  rw [freq,factor,Zu,pulse]; ring

theorem pulse_rule (ξ t u : ℝ) :
    HasDerivAt (P.pulse F ξ t) (P.freq F ξ t * P.J t u * P.wave F ξ t u) u := by
  apply ((P.z_space F t u).const_mul ξ).sin.congr_deriv
  rw [freq,factor,Zu,wave]; ring

theorem wave_ac (ξ t : ℝ) :
    AbsolutelyContinuousOnInterval (P.wave F ξ t) 0 1 ∧
      AbsolutelyContinuousOnInterval (P.pulse F ξ t) 0 1 := by
  have c : Continuous (P.wave F ξ t) :=
    continuous_iff_continuousAt.mpr fun u => (P.wave_rule F ξ t u).continuousAt
  have s : Continuous (P.pulse F ξ t) :=
    continuous_iff_continuousAt.mpr fun u => (P.pulse_rule F ξ t u).continuousAt
  have j : Continuous (P.J t) :=
    continuous_const.sub (continuous_const.mul (χ_smooth.continuous_deriv (by simp)))
  exact ⟨(Arc.regular (P.wave_rule F ξ t) ((continuous_const.mul j).mul s) 1).ac,
    (Arc.regular (P.pulse_rule F ξ t) ((continuous_const.mul j).mul c) 1).ac⟩

theorem Good.transfer_ac (h : P.Good) (k : F.Good) (ξ t : ℝ) :
    AbsolutelyContinuousOnInterval (P.transfer F ξ t) 0 1 :=
  (Arc.regular (P.transfer_space F ξ t) ((h.cosine P F k ξ).time.uncurry_left t) 1).ac

end Panel
end Grid
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Grid.Panel.wave_ac

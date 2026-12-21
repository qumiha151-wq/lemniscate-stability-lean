import LengthGrowth.TwoEnds.DampingNorm

/-! # Integral offsets, continuous representatives and total signed displacement -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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

variable {p q : Speed}

def velocity (η : ℝ) (p : Speed) (s : ℝ) := fade η s * p s

def position (η : ℝ) (p : Speed) (t : ℝ) :=
  ∫ s in (0:ℝ)..max t 0, velocity η p s

def finalPosition (η : ℝ) (p : Speed) := ∫ s, velocity η p s ∂half

theorem position_zero (η : ℝ) (p : Speed) : position η p 0 = 0 := by
  simp [position]

theorem velocity_mem (k : 0 < η) (p : Speed) : Integrable (velocity η p) half :=
  (fade_mem k).integrable_mul (Lp.memLp p)

theorem position_absolute (k : 0 < η) (p : Speed) (t : ℝ) :
    AbsolutelyContinuousOnInterval (position η p) 0 t :=
  end_absolute (velocity_mem k p) (fun _ => rfl) t

theorem position_derivative (k : 0 < η) (p : Speed) :
    ∀ᵐ t ∂half, HasDerivAt (position η p) (velocity η p t) t :=
  end_derivative (velocity_mem k p) (fun _ => rfl)

theorem position_tendsto (k : 0 < η) (p : Speed) :
    Tendsto (position η p) atTop (𝓝 (finalPosition η p)) :=
  end_tendsto (velocity_mem k p) (fun _ => rfl)

theorem position_cont (k : 0 < η) (p : Speed) : Continuous (position η p) := by
  let g := (Ioi (0:ℝ)).indicator (velocity η p)
  have hi : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (velocity_mem k p)
  have hc := (hi.continuous_primitive 0).comp
    (continuous_id.max continuous_const : Continuous (fun t : ℝ => max t 0))
  apply hc.congr
  intro t
  change (∫ s in (0:ℝ)..max t 0, g s) = ∫ s in (0:ℝ)..max t 0, velocity η p s
  rw [intervalIntegral.integral_of_le (le_max_right t 0),
    intervalIntegral.integral_of_le (le_max_right t 0)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => indicator_of_mem hs.1 _

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.position_absolute
#print axioms LengthGrowth.TwoEnds.Motion.position_derivative
#print axioms LengthGrowth.TwoEnds.Motion.position_tendsto
#print axioms LengthGrowth.TwoEnds.Motion.position_cont

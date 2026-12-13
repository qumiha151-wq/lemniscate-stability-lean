import LengthGrowth.ActualFlow.ReadClock

/-! Fix the restart at normalized time one. -/

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

def loopClock (t : ℝ) := Real.log (Real.exp 2 + 2*t)/2
def loopScale (t : ℝ) := Real.exp (loopClock t/2)

theorem loopScale_pos (t : ℝ) : 0 < loopScale t := Real.exp_pos _

theorem loopClock_start : loopClock 0 = 1 := by simp [loopClock]

variable {t : ℝ}

theorem loopClock_ge (ht : 0 ≤ t) : 1 ≤ loopClock t := by
  unfold loopClock
  have he := Real.log_le_log (Real.exp_pos 2) (show Real.exp 2 ≤ Real.exp 2 + 2*t by linarith)
  rw [Real.log_exp] at he
  linarith

theorem loopScale_eq (ht : 0 ≤ t) :
    loopScale t = (Real.exp 2 + 2*t)^((1:ℝ)/4) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < Real.exp 2 + 2*t),loopScale,loopClock]
  congr 1
  ring

theorem loopScale_four (ht : 0 ≤ t) : loopScale t ^ 4 = Real.exp 2 + 2*t := by
  unfold loopScale loopClock
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ) * (Real.log (Real.exp 2 + 2*t)/2/2) =
    Real.log (Real.exp 2 + 2*t) by push_cast; ring,Real.exp_log (by positivity)]

theorem loopClock_deriv (ht : 0 ≤ t) :
    HasDerivAt loopClock ((loopScale t ^ 4)⁻¹) t := by
  rw [loopScale_four ht]
  have hp : 0 < Real.exp 2 + 2*t := by positivity
  apply (((((hasDerivAt_id' t).const_mul 2).const_add (Real.exp 2)).log hp.ne').div_const 2).congr_deriv
  ring

theorem loopScale_deriv (ht : 0 ≤ t) :
    HasDerivAt loopScale (loopScale t * ((loopScale t ^ 4)⁻¹/2)) t :=
  ((loopClock_deriv ht).div_const 2).exp


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.loopScale_deriv

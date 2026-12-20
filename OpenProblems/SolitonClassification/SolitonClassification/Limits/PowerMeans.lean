import SolitonClassification.Limits.OvalParts

/-! # Exact moments of all powers of the squared oscillator -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem G_sq (t : ℝ) :
    atPhase G t^2=2*atPhase u t*(1-atPhase u t^2) := by
  change (atPhase U t*atPhase vW t)^2=_
  rw [mul_pow,U_sq,show atPhase vW t^2=1-atPhase u t^2 by linarith only [oval_wave t]]

theorem moment_der (j : ℕ) :
    Diff (G*u^j) (((2*j+1:ℝ) • u^j)-(2*j+3:ℝ) • u^(j+2)) := by
  have e := G_d.mul (u_d.power j)
  refine Eq.mp (congrArg (Diff (G*u^j)) ?_) e
  apply wave_ext
  intro t
  change (1-3*atPhase u t^2)*atPhase u t^j+
    atPhase G t*(j*(atPhase u t^(j-1)*atPhase G t))=
    (2*(j:ℝ)+1)*atPhase u t^j-(2*(j:ℝ)+3)*atPhase u t^(j+2)
  cases j with
  | zero => norm_num
  | succ j =>
    rw [Nat.succ_sub_one,pow_add,pow_succ]
    push_cast
    linear_combination ((j:ℝ)+1)*atPhase u t^j*G_sq t

theorem mean_one : avg 1=1 := by simpa only [one_smul] using avg_const 1
theorem mean_u : avg u=γ := m_two

theorem recurrence (j : ℕ) :
    avg (u^(j+2))=(2*j+1:ℝ)/(2*j+3)*avg (u^j) := by
  have i := (moment_der j).mean
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at i
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linarith only [i]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.moment_der
#print axioms ClosedSimilarity.Limits.Selected.recurrence

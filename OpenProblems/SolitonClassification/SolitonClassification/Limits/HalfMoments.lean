import SolitonClassification.Limits.WindowIntegrals
import SolitonClassification.Limits.FrequencyCeiling

/-! # The elliptic half-turn integrals extend to the degenerate endpoint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def halfLength (r : ℝ) := ovalMoment r 1/(2*omega0)
def halfBending (r : ℝ) := γ*(ovalMoment r 3/(2*omega0))
def halfCount (r : ℝ) := (1+r^2)*kappaStar

theorem flat_oval (x : ℝ) : ovalWeight 0 x=|cos x| := by
  simp [ovalWeight,Real.sqrt_sq_eq_abs]

theorem flat_lengths : halfLength 0=2*halfTime ∧ halfBending 0=minEnergy ∧
    halfCount 0=kappaStar := by
  simp only [halfLength,halfBending,halfCount,ovalMoment,flat_oval,pow_one,
    flat_first,flat_third,zero_pow (by decide : (2:ℕ)≠0),add_zero,one_mul,
    minEnergy,←cross_duration,halfTime]
  exact ⟨by ring,by ring,trivial⟩

theorem half_length_bound {r : ℝ} (h : r∈Icc (0:ℝ) 1) :
    (2+r^2)*halfTime≤halfLength r := by
  rw [halfTime,halfLength,le_div_iff₀ (mul_pos two_pos omega0_pos)]
  apply le_trans _ (perimeter_secant h)
  apply le_of_eq
  rw [mul_assoc,show 1/omega0*(2*omega0)=2 by rw [mul_comm 2,←mul_assoc,div_mul_cancel₀ _ omega0_pos.ne',one_mul]]
  ring

theorem moment_mono {r t : ℝ} (p : 0≤r) (h : r≤t) (j : ℕ) :
    ovalMoment r j≤ovalMoment t j := by
  refine intervalIntegral.integral_mono_on (by positivity : (0:ℝ)≤2*π)
    (((weight_cont r).pow j).intervalIntegrable _ _)
    (((weight_cont t).pow j).intervalIntegrable _ _) (fun x _ => ?_)
  unfold ovalWeight
  gcongr

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.flat_lengths
#print axioms ClosedSimilarity.Limits.moment_mono

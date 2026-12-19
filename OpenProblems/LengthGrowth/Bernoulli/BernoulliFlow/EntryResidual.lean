import BernoulliFlow.EntryGap
import SolitonClassification.Turning.Wave

/-! # The error in the cubic oscillator using only trigonometric products -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

set_option maxHeartbeats 7000000

def series2 (t : ℝ) :=
  (2.86478676405)*co 0 t+
  (-3.11721938140)*co 2 t+
  (0.26891424700)*co 4 t+
  (-0.01743067125)*co 6 t+
  (0.00098054540)*co 8 t+
  (-0.00003241580)*co 10 t+
  (0.00000093200)*co 12 t+
  (-0.00000002000)*co 14 t

def seriesE (t : ℝ) :=
  (-0.000044931155598/18)*si 1 t+
  (-0.000109277084065/18)*si 3 t+
  (-0.000704253422418/18)*si 5 t+
  (-0.000974383262178/18)*si 7 t+
  (0.012355499910963/18)*si 9 t+
  (-0.000640893696414/18)*si 11 t+
  (0.000027652032672/18)*si 13 t+
  (-0.000000990902776/18)*si 15 t+
  (0.000000025964160/18)*si 17 t+
  (-0.000000000559200/18)*si 19 t+
  (0.000000000008000/18)*si 21 t

def oscErr (t : ℝ) := barA t+2/9*barK t^3

@[fun_prop] theorem oscErr_c : Continuous oscErr := by unfold oscErr;fun_prop

theorem bar_square (t : ℝ) : barK t^2=series2 t := by
  unfold series2 barK
  rw [sq]
  simp only [add_mul,mul_add,ss_weight]
  norm_num [co_neg]
  ring

theorem osc_series : oscErr=seriesE := by
  funext t
  rw [oscErr,show barK t^3=barK t*barK t^2 by ring,bar_square]
  unfold barA barK series2 seriesE
  simp only [add_mul,mul_add,sc_weight]
  norm_num [si_neg,si_z]
  ring

theorem osc_small : rms oscErr ≤ 0.00049 := by
  rw [osc_series]
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq]
  unfold seriesE
  simp only [sq]
  av_ring
  norm_num

theorem bar_energy : rms barK^2=2.86478676405 := by
  rw [rsq];unfold barK;simp only [sq];av_ring;norm_num

def tail (t : ℝ) := barK t-2.39122*si 1 t

@[fun_prop] theorem tail_c : Continuous tail := by unfold tail;fun_prop

theorem tail_small : rms tail ≤ 0.077 := by
  apply (sq_le_sq₀ (rn _) (by norm_num)).mp
  rw [rsq];unfold tail barK;simp only [sq];av_ring;norm_num

theorem bar_bound (t : ℝ) : |barK t| ≤ 3 := by
  unfold barK
  have a := abs_le.mp (si_b 1 t)
  have b := abs_le.mp (si_b 3 t)
  have c := abs_le.mp (si_b 5 t)
  have d := abs_le.mp (si_b 7 t)
  rw [abs_le]
  constructor <;> linarith

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.bar_square
#print axioms BernoulliFlow.Entry.osc_series
#print axioms BernoulliFlow.Entry.osc_small
#print axioms BernoulliFlow.Entry.bar_energy
#print axioms BernoulliFlow.Entry.tail_small
#print axioms BernoulliFlow.Entry.bar_bound

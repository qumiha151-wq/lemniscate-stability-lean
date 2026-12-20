import SolitonClassification.Limits.WeightedSquare

/-! # An exact selected axis ratio and the normalization of the angle law -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def period := √2*cycle
def slope := driftSlope γ
def offset := driftOffset γ h
def K := 3*π/(32*γ)
def Q (z : ℝ) := -offset+slope*z
def angle (t : ℝ) := K*(1+ellipseVariable t)*Q (ellipseVariable t)

theorem period_pos : 0<period := mul_pos (by positivity) cycle_pos
theorem K_pos : 0<K := by have := γ_pos;unfold K;positivity
theorem slope_pos : 0<slope := (positive_drift γ_pos h_nn variance).1
theorem gap : slope<offset := offset_gap
theorem offset_pos : 0<offset := slope_pos.trans gap

theorem period_eq : period^2*γ=8*π := by
  rw [period,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),γ]
  have := cycle_pos
  field_simp
  ring

theorem K_eq : K=π^2/(4*period^2*omega0^3*D) := by
  have i := period_pos
  have j := omega0_pos
  have k := γ_pos
  rw [K,D,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 4*π*γ*period_eq + 4*π*period^2*(3*omega0^2+γ)*freq

theorem selected : ∃! t, t∈Ioo (0:ℝ) 1 ∧ Q (ellipseVariable t)=0 :=
  selected_axis_ratio γ_pos h_nn variance

def target := Classical.choose selected.exists

theorem target_bounds : target∈Ioo (0:ℝ) 1 :=
  (Classical.choose_spec selected.exists).1

theorem target_eq : Q (ellipseVariable target)=0 :=
  (Classical.choose_spec selected.exists).2

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.K_eq
#print axioms ClosedSimilarity.Limits.Selected.selected
#print axioms ClosedSimilarity.Limits.Selected.target_eq

import SolitonClassification.Limits.ObservableIndices

/-! # Determine the correct normalization by fast oscillations over a half turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem mass_pos (t : ℝ) : 0<massRatio t :=
  div_pos (mul_pos two_pos (quarterMass_pos t)) period_pos

theorem mass_scale {t : ℝ} (h : 0<t) :
    massRatio t^2*coefficient t=angle t := by
  rw [massRatio,coefficient,angle,K_eq,ellipseVariable,quarterMass]
  have j := omega0_pos
  have k := D_pos
  have p := period_pos
  field_simp
  ring

theorem frequency_scale {Y W : ℝ → ℂ} {L : ℝ} {k : ℕ}
    (a : Trace Y W) (e : Ellipse Y W) (i : 1≤k) (m : angleFrom W 0 L=k*π) :
    frequency W 0 L=2*k*massRatio (ratio Y) := by
  have h := (a.rotated e (L:=L) (.inr ⟨k,i,m⟩)).inflections
  rw [h,m,massRatio,quarterMass,←kappa_value,period]
  have j := omega0_pos
  have p := cycle_pos
  field_simp
  norm_num [Real.sq_sqrt]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.mass_scale
#print axioms ClosedSimilarity.Limits.Selected.frequency_scale

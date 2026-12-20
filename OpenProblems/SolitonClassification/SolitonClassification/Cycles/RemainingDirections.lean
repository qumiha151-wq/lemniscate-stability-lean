import SolitonClassification.Cycles.TwoDirections

/-! # Changing the ratio or scale fixes the endpoint at the correspondingly varied time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

theorem start_d (σ t : ℝ) : HasDerivAt (fun a => start σ a 1) (axisY (σ*(-D))) t := by
  have a := (((hasDerivAt_id' t).const_mul (-D)).const_mul σ)
  rw [mul_one] at a
  exact ((hasDerivAt_const _ _).prodMk a).prodMk (hasDerivAt_const _ _)

theorem time_diff (k : ℕ) (t : ℝ) : DifferentiableAt ℝ (elapsedAt (2*k)) t := by
  unfold elapsedAt quarterMass
  fun_prop

variable {F : MapFamily} {σ t : ℝ} {k : ℕ} (h : Sign σ) (i : 0<t)
    (v : ReturnsAt F (launch σ t k))
include h i v

theorem column_ratio :
    differential F (launch σ t k)
      (axisH (deriv (elapsedAt (2*k)) t),axisY (σ*(-D)))=axisY (σ*(-D)) := by
  have a := (time_diff k t).hasDerivAt
  have b : HasDerivAt (fun x => center (elapsedAt (2*k) x))
      (axisH (deriv (elapsedAt (2*k)) t)) t :=
    (a.prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  exact variation v rfl (b.prodMk (start_d σ t)) (start_d σ t) (ratio_rule h i v)

theorem column_scale :
    differential F (launch σ t k) (axisH (elapsedAt (2*k) t),axisW 1)=axisW 1 := by
  have a := (hasDerivAt_id' (1:ℝ)).mul_const (elapsedAt (2*k) t)
  rw [one_mul] at a
  have b : HasDerivAt (fun R => center (R*elapsedAt (2*k) t))
      (axisH (elapsedAt (2*k) t)) 1 :=
    (a.prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have e : HasDerivAt (start σ t) (axisW 1) 1 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact variation v (z:=scaleData σ t k) (by rw [scaleData,one_mul,launch]) (b.prodMk e) e
    (scale_rule h i v)

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.column_ratio
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.column_scale

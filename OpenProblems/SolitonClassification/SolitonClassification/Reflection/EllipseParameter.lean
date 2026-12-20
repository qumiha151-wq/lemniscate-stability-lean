import SolitonClassification.Reflection.EllipseClock

/-! # Inverse mass and the two angles of an averaged arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

variable {t : ℝ} (d : 0<t)

theorem weight_pos (x : ℝ) (d : 0<t) : 0<weight t x := sq_pos_of_pos (Bearing.weight d x)

theorem elapsed_zero (t : ℝ) : elapsed t 0=0 := by simp [elapsed]
theorem elapsed_quarter (t : ℝ) : elapsed t (π/2)=quarterMass t := by
  rw [elapsed,cos_pi_div_two,quarterMass];ring

include d

omit d in
theorem order {g : ℝ ≃o ℝ} (e : ∀ x, g x=elapsed t x) :
    anomaly t=g.symm := by
  funext y
  apply g.injective
  rw [g.apply_symm_apply,e]
  apply Function.invFun_eq
  exact ⟨g.symm y,(e _).symm.trans (g.apply_symm_apply _)⟩

theorem at_mass (x : ℝ) : anomaly t (elapsed t x)=x := by
  obtain ⟨g,e⟩ := elapsed_iso d
  rw [order e,←e,g.symm_apply_apply]

theorem anomaly_zero : anomaly t 0=0 := by simpa only [elapsed_zero] using at_mass d 0
theorem anomaly_quarter : anomaly t (quarterMass t)=π/2 := by
  rw [←elapsed_quarter,at_mass d]
theorem bearing_zero : bearing t 0=0 := by rw [bearing,anomaly_zero d,Bearing.zero]
theorem bearing_quarter : bearing t (quarterMass t)=π/2 := by
  rw [bearing,anomaly_quarter d,Bearing.quarter]

theorem anomaly_d (H : ℝ) : HasDerivAt (anomaly t) (omega0/weight t (anomaly t H)) H := by
  obtain ⟨g,e⟩ := elapsed_iso d
  rw [order e,←inv_div]
  refine HasDerivAt.of_local_left_inverse g.symm.continuous.continuousAt
    (elapsed_d _ _) (div_pos (weight_pos _ d) omega0_pos).ne' ?_
  exact Eventually.of_forall fun y => (e (g.symm y)).symm.trans (g.apply_symm_apply _)

theorem bearing_d (H : ℝ) :
    HasDerivAt (bearing t) (omega0*t/(weight t (anomaly t H))^2) H := by
  apply ((Bearing.rate d _).comp H (anomaly_d d H)).congr_deriv
  rw [weight,div_mul_div_comm,←pow_two,mul_comm t omega0]

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.anomaly_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.bearing_d

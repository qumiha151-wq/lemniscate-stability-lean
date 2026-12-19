import BernoulliFlow.RelabeledFields

/-! # The material motion becomes exponentially small in the mean gauge -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

theorem bend_time (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => bend c s x) (clockRate c t*spinD c t (x+offset c t)) t := by
  have i := along_d c (P:=curvature) hf ht x c.interior.curvature_joint_smooth
    (c.interior.intrinsic_bending_rate (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht) _)
  apply ((rad_factor c hf ht).mul i).congr_deriv
  rw [show c.interior.position=c.position by rfl,←X_eq c ht.le]
  unfold spinD forceN₂ κ κ₁ forceN bendingRate curvatureGradient clockRate labelAt
  rw [smul_eq_mul]
  field_simp [(rp c t).ne']
  ring

theorem dir_time (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => dir c s x)
      ((clockRate c t*spin c t (x+offset c t)) • (Complex.I*dir c t x)) t := by
  have i := along_d c (P:=tangent) hf ht x c.interior.tangent_joint_smooth
    (c.interior.tangent_time_hasDerivAt (mem_Ioi.mpr ht) _)
  rw [(c.interior.arcTurn_frameRate (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht) _).1,
    show c.interior.position=c.position by rfl,←X_eq c ht.le] at i
  apply i.congr_deriv
  rw [arcDerivative_tangent (smooth c t) (reg c t),←Complex.real_smul,smul_smul,←add_smul]
  apply congrArg (fun a : ℝ => a • normal (X c t) (labelAt c t x))
  unfold spin κ forceN₁ clockRate labelAt
  field_simp [(rp c t).ne']
  ring

theorem normal_size (t x : ℝ) : ‖Complex.I*dir c t x‖=1 := by
  rw [norm_mul,Complex.norm_I,dir_unit,mul_one]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.bend_time
#print axioms BernoulliFlow.Evolution.dir_time

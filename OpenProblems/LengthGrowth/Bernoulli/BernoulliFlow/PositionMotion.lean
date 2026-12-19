import BernoulliFlow.AngularMotion

/-! # Normalized position obeys a forced scalar damping equation -/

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

def velocityN (t x : ℝ) := (-forceN c t (x+offset c t)) • (Complex.I*dir c t x)+
    V c t (x+offset c t) • dir c t x

theorem label_motion (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => X c s (labelAt c s x)) ((clockRate c t*rad c t) • velocityN c t x) t := by
  have i := along_d c (P:=fun γ => γ) hf ht x c.interior.joint_smooth
    (c.interior.position_time_hasDerivAt (mem_Ioi.mpr ht) _)
  rw [c.interior.normal_velocity_eq (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht) _,
    show c.interior.position=c.position by rfl,←X_eq c ht.le] at i
  apply i.congr_deriv
  rw [←Complex.ofReal_neg,←Complex.real_smul,velocityN,smul_add,smul_smul,smul_smul]
  congr 1
  · have e : -ActualFlow.force (X c t) (labelAt c t x)=clockRate c t*rad c t*
        -forceN c t (x+offset c t) := by
      unfold clockRate forceN labelAt;field_simp [(rp c t).ne']
    rw [e];rfl
  rw [mul_right_comm];rfl

theorem pos_time (hf : c.IsNormalFEF) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => pos c s x)
      (clockRate c t • (velocityN c t x-dilation c t • pos c t x)) t := by
  apply (((rad_factor c hf ht).inv (rp c t).ne').smul (label_motion c hf ht x)).congr_deriv
  rw [Pi.inv_apply,smul_smul,pos,smul_sub,smul_smul,smul_smul,sub_eq_add_neg,←neg_smul]
  have p := (rp c t).ne'
  rw [show (rad c t)⁻¹*(clockRate c t*rad c t)=clockRate c t by field_simp,
    show -(clockRate c t*dilation c t*rad c t)/rad c t^2=
      -(clockRate c t*dilation c t*(rad c t)⁻¹) by field_simp]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.label_motion
#print axioms BernoulliFlow.Evolution.pos_time

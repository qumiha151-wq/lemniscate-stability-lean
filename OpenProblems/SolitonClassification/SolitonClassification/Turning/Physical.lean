import SolitonClassification.Turning.Crossings

/-! # Return to physical arclength -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

namespace Physical
variable (C : ClosedUnitFrenetCurve)

theorem np (s : ℝ) :
    HasDerivAt C.normalSupport (-C.k s*C.tangentSupport s) s := by
  apply ((((C.dx s).neg).mul (C.dty s)).add ((C.dy s).mul (C.dtx s))).congr_deriv
  unfold ClosedUnitFrenetCurve.tangentSupport;simp only [Pi.neg_apply];ring

theorem nq (s : ℝ) :
    HasDerivAt C.tangentSupport (1+C.k s*C.normalSupport s) s := by
  apply (((C.dx s).mul (C.dtx s)).add ((C.dy s).mul (C.dty s))).congr_deriv
  unfold ClosedUnitFrenetCurve.normalSupport
  linarith only [C.unit s]

def scale := C.period/tau

theorem positive : 0 < scale C := div_pos C.period_pos tp

theorem period : scale C*tau = C.period := div_mul_cancel₀ _ tp.ne'

def k (t : ℝ) := scale C*C.k (scale C*t)
def v (t : ℝ) := scale C^2*C.v (scale C*t)
def a (t : ℝ) := scale C^3*C.w (scale C*t)

theorem normalized : Jet (k C) (v C) (a C) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    unfold k
    rw [mul_add,period,C.periodic_k]
  · intro t
    apply (((C.dk (scale C*t)).comp t ((hasDerivAt_id' t).const_mul (scale C))).const_mul
      (scale C)).congr_deriv
    unfold v;ring
  · intro t
    apply (((C.dv (scale C*t)).comp t ((hasDerivAt_id' t).const_mul (scale C))).const_mul
      (scale C^2)).congr_deriv
    unfold a;ring
  · have h := C.continuous_w
    unfold a;fun_prop

theorem remeasure (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..tau,f (scale C*t)) =
    (scale C)⁻¹*(∫ s in (0:ℝ)..C.period,f s) := by
  rw [intervalIntegral.integral_comp_mul_left f (positive C).ne',mul_zero,period,smul_eq_mul]

end Physical

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Physical
variable (C : ClosedUnitFrenetCurve)

def P (t : ℝ) := C.normalSupport (scale C*t)/scale C
def Q (t : ℝ) := C.tangentSupport (scale C*t)/scale C
def turn (t : ℝ) := ∫ s in (0:ℝ)..t,k C s

theorem pd (t : ℝ) : HasDerivAt (P C) (-k C t*Q C t) t := by
  apply (((np C (scale C*t)).comp t ((hasDerivAt_id' t).const_mul (scale C))).div_const
    (scale C)).congr_deriv
  unfold k Q;ring

theorem qd (t : ℝ) : HasDerivAt (Q C) (1+k C t*P C t) t := by
  apply (((nq C (scale C*t)).comp t ((hasDerivAt_id' t).const_mul (scale C))).div_const
    (scale C)).congr_deriv
  unfold k P;field_simp [(positive C).ne']

theorem pp : Function.Periodic (P C) tau := by
  intro t;unfold P;rw [mul_add,period,C.periodic_normalSupport]

theorem qp : Function.Periodic (Q C) tau := by
  intro t;unfold Q;rw [mul_add,period,C.periodic_tangentSupport]

theorem turn_d (t : ℝ) : HasDerivAt (turn C) (k C t) t := by
  have c := (normalized C).ck
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem turn_p (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0) :
    Function.Periodic (turn C) tau := by
  rw [C.positionCurvature_eq] at zero
  have i : turn C tau=0 := by
    unfold turn k
    rw [intervalIntegral.integral_const_mul,remeasure C C.k,zero,mul_zero,mul_zero]
  intro t
  have c := (normalized C).ck
  have j := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=t) (c:=t+tau) (μ:=volume)
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)
  rw [(normalized C).pk.intervalIntegral_add_eq t 0,zero_add] at j
  unfold turn at *
  rw [←j,i,add_zero]

end Physical

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Physical
variable (C : ClosedUnitFrenetCurve)

theorem closed (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0) :
    ClosedAngle (turn C) (k C) := by
  have p := turn_p C zero
  have c := cont (turn_d C)
  refine ⟨p,turn_d C,(normalized C).ck,?_,?_⟩
  · let X (t : ℝ) := Q C t*cos (turn C t)-P C t*sin (turn C t)
    have i : Function.Periodic X tau := by
      intro t;unfold X;rw [qp C t,pp C t,p t]
    apply av_int i _ (by fun_prop)
    intro t
    apply (((qd C t).mul (turn_d C t).cos).sub ((pd C t).mul (turn_d C t).sin)).congr_deriv
    ring
  · let Y (t : ℝ) := Q C t*sin (turn C t)+P C t*cos (turn C t)
    have i : Function.Periodic Y tau := by
      intro t;unfold Y;rw [qp C t,pp C t,p t]
    apply av_int i _ (by fun_prop)
    intro t
    apply (((qd C t).mul (turn_d C t).sin).add ((pd C t).mul (turn_d C t).cos)).congr_deriv
    ring

def bending := ∫ s in (0:ℝ)..C.period,C.positionCurvature s^2
def work := ∫ s in (0:ℝ)..C.period,C.positionCurvature s*C.positionForce s
def square := ∫ s in (0:ℝ)..C.period,C.positionForce s^2
def loss := C.period^4*(2*C.period*square C-bending C*work C)

theorem energy : (∫ t in (0:ℝ)..tau,k C t^2)=scale C*bending C := by
  have e (t : ℝ) : k C t^2=scale C^2*C.positionCurvature (scale C*t)^2 := by
    rw [C.positionCurvature_eq,k,mul_pow]
  simp only [e,intervalIntegral.integral_const_mul]
  rw [remeasure C (fun s => C.positionCurvature s^2)]
  unfold bending
  field_simp [(positive C).ne']

theorem cap (h : C.period*bending C ≤ 36*π) : (∫ t in (0:ℝ)..tau,k C t^2) ≤ 18 := by
  rw [energy,scale,div_mul_eq_mul_div,div_le_iff₀ tp]
  unfold tau;linarith

end Physical

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Physical
variable (C : ClosedUnitFrenetCurve)

theorem position (t : ℝ) :
    force (k C) (a C) t = scale C^3*C.positionForce (scale C*t) := by
  rw [C.positionForce_eq]
  unfold force k a ClosedUnitFrenetCurve.force;ring

theorem mixed :
    (∫ t in (0:ℝ)..tau,k C t*force (k C) (a C) t)=scale C^3*work C := by
  have e (t : ℝ) : k C t*force (k C) (a C) t=
      scale C^4*(C.positionCurvature (scale C*t)*C.positionForce (scale C*t)) := by
    rw [position,C.positionCurvature_eq,k];ring
  simp only [e,intervalIntegral.integral_const_mul]
  rw [remeasure C (fun s => C.positionCurvature s*C.positionForce s)]
  unfold work
  field_simp [(positive C).ne']

theorem squared :
    (∫ t in (0:ℝ)..tau,force (k C) (a C) t^2)=scale C^5*square C := by
  have e (t : ℝ) : force (k C) (a C) t^2 =
      scale C^6*C.positionForce (scale C*t)^2 := by
    rw [position];ring
  simp only [e,intervalIntegral.integral_const_mul]
  rw [remeasure C (fun s => C.positionForce s^2)]
  unfold square
  field_simp [(positive C).ne']

theorem defect_scale : defect (k C) (a C)*(2*tau^5) = loss C := by
  rw [defect,squared,mixed,rsq,av,energy,loss,scale]
  field_simp [tp.ne']

theorem small_loss (d : loss C ≤ 390) : defect (k C) (a C) ≤ 0.02 := by
  have h := tp
  apply le_of_mul_le_mul_right _ (show 0 < 2*tau^5 by positivity)
  rw [defect_scale]
  linarith only [d,pow_le_pow_left₀ (by norm_num) tl 5]

end Physical

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Physical.np
#print axioms ClosedSimilarity.Turning.Physical.nq
#print axioms ClosedSimilarity.Turning.Physical.normalized
#print axioms ClosedSimilarity.Turning.Physical.pd
#print axioms ClosedSimilarity.Turning.Physical.qd
#print axioms ClosedSimilarity.Turning.Physical.turn_p
#print axioms ClosedSimilarity.Turning.Physical.closed
#print axioms ClosedSimilarity.Turning.Physical.energy
#print axioms ClosedSimilarity.Turning.Physical.cap
#print axioms ClosedSimilarity.Turning.Physical.defect_scale
#print axioms ClosedSimilarity.Turning.Physical.small_loss

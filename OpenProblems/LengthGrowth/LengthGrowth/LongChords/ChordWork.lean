import LengthGrowth.LongChords.FrameError

/-! # Transport cancellation and the radius derivative via variance -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

def forceWork (x : ℝ) := -2*secant h w.Y x*(w.flux x-w.q x*w.P x)
def driftWork (x : ℝ) := deriv w.q x*w.P x^2
def rate (x : ℝ) := 2*w.P x*secant h (avg h w.speed) x

theorem force_est (x) : |w.forceWork x|≤32*C^2*w.localTV x+6*w.rangeCost x^2 := by
  have i := w.hpos
  have k := w.tv_pos x
  have p := w.cpos
  have n := w.local_pos x
  have y : 4*w.localCost x≤w.rangeCost x := by
    unfold rangeCost
    have := w.ep
    exact le_add_of_nonneg_right (by positivity)
  rw [forceWork,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left (w.flux_error x) (by positivity))
  have b := mul_le_mul_of_nonneg_right (w.dp_coarse x)
    (show 0≤2*h*w.localTV x*(2*C) by positivity)
  have e := mul_le_mul (w.dp_fine x) y (by positivity) (by have := w.range_pos x;positivity)
  have s : 4*C/h*(2*h*w.localTV x*(2*C))=16*C^2*w.localTV x := by field_simp;ring
  rw [s] at b
  linarith only [b,e, mul_le_mul_of_nonneg_right (w.dp_fine x) n,
    mul_le_mul_of_nonneg_left y (w.range_pos x)]

theorem drift_est (x) : |w.driftWork x|≤4*C^2* |deriv w.q x| := by
  rw [driftWork,abs_mul,abs_of_nonneg (sq_nonneg (w.P x)),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have l := pow_le_pow_left₀ (abs_nonneg _) (w.p_abs x) 2
  rw [sq_abs] at l
  linarith only [l]

theorem force_cont : Continuous w.forceWork :=
  (continuous_const.mul (secant_cont w.cY _)).mul (w.cFlux.sub (w.dq.continuous.mul w.cP))

theorem drift_cont : Continuous w.driftWork := w.cq.mul (w.cP.pow 2)
theorem rate_cont : Continuous w.rate :=
  (continuous_const.mul w.cP).mul (secant_cont (avg_cont w.cSpeed _) _)

theorem force_total : |total w.forceWork|≤32*C^2*d+6*total (fun x => w.rangeCost x^2) := by
  have a : Continuous (fun x => 32*C^2*w.localTV x) := continuous_const.mul w.cTV
  have b : Continuous (fun x => 6*w.rangeCost x^2) := continuous_const.mul (w.cRange.pow 2)
  have m := total_mon w.force_cont.abs (show Continuous (fun x =>
    32*C^2*w.localTV x+6*w.rangeCost x^2) from a.add b) w.force_est
  rw [total_add a b,total_scale,total_scale] at m
  exact (total_abs _).trans (m.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left w.tv_budget (by positivity)) _))

theorem drift_total : |total w.driftWork|≤4*C^2*d := by
  have a : Continuous (fun x => 4*C^2* |deriv w.q x|) := continuous_const.mul w.cq.abs
  have m := total_mon w.drift_cont.abs a w.drift_est
  rw [total_scale] at m
  exact (total_abs _).trans (m.trans (mul_le_mul_of_nonneg_left w.transport (by positivity)))

end Frame
end Recovery

end

/-! ## Cancellation of the periodic transport term -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

theorem rate_eq (qper : Periodic w.q) (fper : Periodic w.speed) :
    total w.rate=total w.forceWork+total w.driftWork := by
  let u (x) := 2*w.P x*w.flux x-w.q x*w.P x^2
  have d (x) : HasDerivAt u (w.rate x-(w.forceWork x+w.driftWork x)) x := by
    have l : HasDerivAt w.flux (secant h (avg h w.speed) x) x :=
      avg_prime (avg_cont w.cSpeed _) _ _
    apply ((((w.dy x).const_mul 2).fun_mul l).fun_sub
      ((w.dq x).hasDerivAt.fun_mul ((w.dy x).fun_pow 2))).congr_deriv
    unfold rate driftWork forceWork
    norm_num
    ring
  have v : u 1=u 0 := by
    have h : Periodic w.flux := avg_per (avg_per fper _) _
    simp only [u,show w.P 1=w.P 0 by simpa using w.perP 0,
      show w.q 1=w.q 0 by simpa using qper 0,show w.flux 1=w.flux 0 by simpa using h 0]
  have x : Continuous (fun t => w.forceWork t+w.driftWork t) := w.force_cont.add w.drift_cont
  have y : Continuous (fun t => w.rate t-(w.forceWork t+w.driftWork t)) := w.rate_cont.sub x
  have k : total (fun t => w.rate t-(w.forceWork t+w.driftWork t))=0 := by
    rw [total,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (y.intervalIntegrable _ _),v,sub_self]
  rwa [total_diff w.rate_cont x,total_add w.force_cont w.drift_cont,sub_eq_zero] at k

theorem rate_bound (qper : Periodic w.q) (fper : Periodic w.speed) :
    |total w.rate|≤36*C^2*d+6*total (fun x => w.rangeCost x^2) := by
  rw [w.rate_eq qper fper]
  linarith only [abs_add_le (total w.forceWork) (total w.driftWork),w.force_total,w.drift_total]

end Frame
end Recovery

end

/-! ## Variation of the averaging radius by an exact local variance -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

def squareMean (x : ℝ) := avg h (fun y => w.Y y^2) x
def nextSquare (x : ℝ) := w.Y (x+h)^2
def switchTerm (x : ℝ) := 2*w.P x*(w.Y (x+h)-w.P x)
def residual (x : ℝ) := w.switchTerm x-(w.nextSquare x-w.squareMean x)

theorem window (j : y∈Icc x (x+h)) : (w.Y y-w.P x)^2≤4*h^2*w.rangeCost x^2 := by
  have z : |w.Y y-w.P x|≤2*h*w.rangeCost x := by
    linarith only [abs_sub_le (w.Y y) (w.V x) (w.P x),abs_sub_comm (w.V x) (w.P x),
      w.y_close j,w.p_close x]
  have k := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at k
  linarith only [k]

theorem variance (x) : w.squareMean x-w.P x^2∈Icc 0 (4*h^2*w.rangeCost x^2) := by
  have a : Continuous (fun y => w.Y y^2) := w.cY.pow 2
  have b : Continuous (fun y => (2*w.P x)*w.Y y) := continuous_const.mul w.cY
  have c : Continuous (fun y => (w.Y y-w.P x)^2) := (w.cY.sub continuous_const).pow 2
  have v : w.squareMean x-w.P x^2=avg h (fun y => (w.Y y-w.P x)^2) x := by
    have k : (fun y => (w.Y y-w.P x)^2)=(fun y => w.Y y^2-2*w.P x*w.Y y+w.P x^2) :=
      funext fun _ => by ring
    rw [k,avg_add (show Continuous (fun y => w.Y y^2-2*w.P x*w.Y y) from a.sub b)
      continuous_const,←avg_diff a b,avg_scale,avg_const w.hpos]
    unfold squareMean P
    ring
  rw [v]
  exact ⟨avg_nonneg w.hpos (fun _ => sq_nonneg _) _,
    (avg_mon w.hpos c continuous_const (fun _ i => w.window i)).trans_eq (avg_const w.hpos _ _)⟩

theorem residual_bound (x) : |w.residual x|≤4*h^2*w.rangeCost x^2 := by
  have l := le_add_of_nonneg_right (a:=x) w.hpos.le
  have m := w.variance x
  unfold residual switchTerm nextSquare
  rw [abs_le]
  constructor
  · linarith only [w.window (right_mem_Icc.mpr l),m.1]
  linarith only [m.2,sq_nonneg (w.Y (x+h)-w.P x)]

theorem cMean : Continuous w.squareMean := avg_cont (w.cY.pow 2) _
theorem cNext : Continuous w.nextSquare := (w.cY.comp (continuous_id.add continuous_const)).pow 2
theorem cSwitch : Continuous w.switchTerm := (continuous_const.mul w.cP).mul
  ((w.cY.comp (continuous_id.add continuous_const)).sub w.cP)
theorem cResid : Continuous w.residual := w.cSwitch.sub (w.cNext.sub w.cMean)

theorem residual_total : total w.residual=total w.switchTerm := by
  have k : Continuous (fun x => w.Y x^2) := w.cY.pow 2
  have u : Periodic (fun x => w.Y x^2) := fun x => congrArg (fun t => t^2) (w.perY x)
  have v : total w.nextSquare=total w.squareMean :=
    (total_shift u h).trans (total_avg w.hpos k u).symm
  unfold residual
  rw [total_diff w.cSwitch (show Continuous (fun x => w.nextSquare x-w.squareMean x)
    from w.cNext.sub w.cMean),total_diff w.cNext w.cMean,v,sub_self,sub_zero]

theorem switch_bound :
    |total w.switchTerm|≤4*h^2*total (fun x => w.rangeCost x^2) := by
  rw [←w.residual_total,←total_scale]
  exact (total_abs _).trans (total_mon w.cResid.abs (continuous_const.mul
    (w.cRange.pow 2)) w.residual_bound)

end Frame
end Recovery

end

/-! ## The combined time and radius derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

def moving (x : ℝ) := w.rate x+(1/h^2)*w.switchTerm x

theorem move_bound (qper : Periodic w.q) (fper : Periodic w.speed) :
    |total w.moving|≤400*C^2*(d+ε^2/h^4) := by
  have p := w.hpos
  have m := w.dpos
  have v := w.cpos
  have e := mul_le_mul_of_nonneg_left w.switch_bound (show 0≤1/h^2 by positivity)
  rw [show 1/h^2*(4*h^2*total (fun x => w.rangeCost x^2))=
    4*total (fun x => w.rangeCost x^2) by field_simp] at e
  unfold moving
  rw [total_add w.rate_cont (show Continuous (fun x => 1/h^2*w.switchTerm x) from
    continuous_const.mul w.cSwitch),total_scale]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0<1/h^2)]
  linarith only [e,w.range_budget,w.rate_bound qper fper,
    mul_le_mul_of_nonneg_right w.bound (show 0≤C*d by positivity),
    show 0≤C^2*d by positivity, show 0≤C^2*(ε^2/h^4) by positivity]

end Frame
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frame.force_total
#print axioms LengthGrowth.LongChords.Recovery.Frame.drift_total
#print axioms LengthGrowth.LongChords.Recovery.Frame.rate_bound
#print axioms LengthGrowth.LongChords.Recovery.Frame.variance
#print axioms LengthGrowth.LongChords.Recovery.Frame.switch_bound
#print axioms LengthGrowth.LongChords.Recovery.Frame.move_bound

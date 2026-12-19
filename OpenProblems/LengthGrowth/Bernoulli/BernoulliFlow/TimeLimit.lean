import BernoulliFlow.LengthEnvelope

/-! # The normalized clock cannot have a finite endpoint -/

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

def upper (s t : ℝ) := 16*rad c s^4+100*t

theorem upper_pos (s : ℝ) (ht : 0≤t) : 0<upper c s t := by
  have := rp c s
  unfold upper;positivity

namespace Inside
variable {c} {s : ℝ} (a : Inside c s)
include a

theorem log_bound (st : s≤t) :
    100*time c s-log (upper c s s) ≤ 100*time c t-log (upper c s t) := by
  let f (x : ℝ) := 100*time c x-log (upper c s x)
  have d (x : ℝ) (hx : s≤x) : HasDerivAt f (100*clockRate c x-100/upper c s x) x := by
    have h : HasDerivAt (upper c s) 100 x :=
      (hasDerivAt_const_mul (x:=x) 100).const_add _
    exact ((time_d c x).const_mul 100).sub (h.log (upper_pos c s (a.start.trans hx)).ne')
  have m : MonotoneOn f (Ici s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have sx : s≤x := interior_subset hx
    rw [(d x sx).deriv,sub_nonneg,clockRate,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (rp c x) _) (a.envelope sx)
  exact m self_mem_Ici st st

theorem forever : Tendsto (time c) atTop atTop := by
  have l : Tendsto (upper c s) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<100))
  have v := ((tendsto_const_nhds (x:=100*time c s-log (upper c s s))).add_atTop
    (tendsto_log_atTop.comp l)).atTop_div_const (show (0:ℝ)<100 by norm_num)
  refine tendsto_atTop_mono' _ ?_ v
  filter_upwards [eventually_ge_atTop s] with t st
  dsimp only [Function.comp_apply]
  linarith only [a.log_bound st]

theorem vanishes : Tendsto (distance c) atTop (𝓝 0) := by
  have h : Tendsto (fun t => time c t-time c s) atTop atTop := by
    simp only [sub_eq_add_neg,add_comm]
    exact tendsto_const_nhds.add_atTop a.forever
  have v := (tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg
    (show (-0.058:ℝ)<0 by norm_num))).const_mul (distance c s)
  rw [mul_zero] at v
  apply squeeze_zero' (Eventually.of_forall (dist_nn c)) _ v
  filter_upwards [eventually_ge_atTop s] with t st
  exact decay c a.flow a.zero a.start a.close st

end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.forever
#print axioms BernoulliFlow.Evolution.Inside.vanishes

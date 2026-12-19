import BernoulliFlow.ForceLimit
import BernoulliFlow.Lemniscate

/-! # The sharp fourth-root coefficient from the dilation rate -/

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

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

theorem derivative_ratio {f d : ℝ → ℝ} {L : ℝ} (cf : Continuous f)
    (df : ∀ t,0<t → HasDerivAt f (d t) t) (hd : Tendsto d atTop (𝓝 L)) :
    Tendsto (fun t => f t/t) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨S,h⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp hd (ε/2) (half_pos ep)))
  have ps := (h S le_rfl).1
  have u := (tendsto_const_nhds (x:=f S-L*S)).div_atTop (tendsto_id (α:=ℝ))
  filter_upwards [eventually_gt_atTop S,Metric.tendsto_nhds.mp u (ε/2) (half_pos ep)] with t st b
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f d st cf.continuousOn
    (fun x i => df x (ps.trans i.1))
  have v := (h x hx.1.le).2
  have mt := ps.trans st
  rw [Real.dist_eq,abs_lt] at v
  rw [Real.dist_eq,id_eq,sub_zero,abs_lt,lt_div_iff₀ mt,div_lt_iff₀ mt] at b
  have w := (eq_div_iff (sub_pos.mpr st).ne').mp e
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ mt,sub_lt_iff_lt_add,div_lt_iff₀ mt]
  constructor <;> linarith only [w,b.1,b.2,mul_pos ep ps,
    mul_lt_mul_of_pos_right v.1 (sub_pos.mpr st),mul_lt_mul_of_pos_right v.2 (sub_pos.mpr st)]

theorem fourth_d (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (fun t => rad c t^4) (4*dilation c t) t := by
  apply ((rad_d c hf ht).pow 4).congr_deriv
  unfold dilation;push_cast;ring

namespace Inside
variable (a : Inside c s)
include a

theorem length_fourth :
    Tendsto (fun t => c.length t^4/t) atTop (𝓝 (30*Model.ell^4)) := by
  have h := derivative_ratio ((rad_c c).fun_pow 4)
    (fun t ht => fourth_d a.flow ht) (a.dilation_limit.const_mul 4)
  have l := h.const_mul (tau^4)
  have e : rho*tau=Model.ell := rho_eq
  rw [←e,mul_pow,show 30*(rho^4*tau^4)=tau^4*(4*baseRate) by unfold baseRate;ring]
  apply l.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [rad_eq c ht,←mul_div_assoc,←mul_pow,mul_div_cancel₀ _ tp.ne']

theorem length_limit :
    Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop (𝓝 ((30:ℝ)^((1:ℝ)/4)*Model.ell)) := by
  have i := a.length_fourth.rpow_const (p:=(1:ℝ)/4) (Or.inr (by norm_num))
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤30) (pow_nonneg Model.ell_pos.le 4),
    OneTurnFlow.quarter Model.ell_pos.le] at i
  apply i.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.div_rpow (pow_nonneg (c.length_pos ht).le 4) ht,OneTurnFlow.quarter (c.length_pos ht).le]
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.length_fourth
#print axioms BernoulliFlow.Evolution.Inside.length_limit

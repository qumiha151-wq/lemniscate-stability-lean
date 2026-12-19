import BernoulliFlow.ForceAtOrigin

/-! # A vanishing input in the unbounded intrinsic clock -/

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

theorem damped_scalar (a : Inside c s) {r d : ℝ → ℝ} (nn : ∀ x,0≤r x)
    (h : ∀ ε : ℝ,0<ε → ∀ᶠ t in atTop,HasDerivAt r (d t) t ∧
      d t ≤ clockRate c t*(ε-r t)) :
    Tendsto r atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨u,p⟩ := eventually_atTop.mp (h (ε/2) (half_pos ep))
  let f (x : ℝ) := (r x-ε/2)*exp (time c x)
  have m (x : ℝ) (hx : u≤x) :
      HasDerivAt f (d x*exp (time c x)+(r x-ε/2)*(exp (time c x)*clockRate c x)) x :=
    ((p x hx).1.sub_const _).mul (time_d c x).exp
  have j : AntitoneOn f (Ici u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (m x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (m x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(m x (interior_subset hx)).deriv]
    linarith only [mul_le_mul_of_nonneg_right (p x (interior_subset hx)).2 (exp_pos (time c x)).le]
  have lim := (tendsto_const_nhds (x:=f u)).div_atTop (tendsto_exp_atTop.comp a.forever)
  filter_upwards [eventually_ge_atTop u,lim.eventually (gt_mem_nhds (half_pos ep))] with x ux i
  have k : r x-ε/2 ≤ f u/exp (time c x) :=
    (le_div_iff₀ (exp_pos _)).mpr (j self_mem_Ici ux ux)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (nn x)]
  change f u/exp (time c x)<ε/2 at i
  linarith only [k,i]

theorem base_large : 1 < baseRate := by
  unfold baseRate;linarith only [pow_le_pow_left₀ (by norm_num) rho_bounds.1 4]

theorem damped (a : Inside c s) {f v : ℝ → ℂ} {z : ℂ}
    (d : ∀ t,0<t → HasDerivAt f
      (clockRate c t • (v t-dilation c t • f t)) t)
    (lim : Tendsto v atTop (𝓝 (baseRate • z))) :
    Tendsto f atTop (𝓝 z) := by
  have h := ((lim.sub (a.dilation_limit.smul_const z)).norm.pow 2)
  rw [sub_self,norm_zero,zero_pow (by decide : 2≠0)] at h
  have r : Tendsto (fun t => ‖f t-z‖^2) atTop (𝓝 0) := by
    apply damped_scalar a (d:=fun t => 2*inner ℝ (f t-z) (clockRate c t • (v t-dilation c t • f t)))
      (fun _ => sq_nonneg _)
    intro ε ep
    filter_upwards [eventually_gt_atTop (0:ℝ),a.dilation_limit.eventually (lt_mem_nhds base_large),
      h.eventually (gt_mem_nhds ep)] with t ht l e
    refine ⟨((d t ht).sub_const z).norm_sq,?_⟩
    rw [real_inner_smul_right,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (clock_pos c t).le
    have u := sq_nonneg ‖(f t-z)-(v t-dilation c t • z)‖
    rw [norm_sub_sq_real] at u
    rw [show v t-dilation c t • f t=v t-dilation c t • z-dilation c t • (f t-z) by
      rw [smul_sub];abel,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    change ‖v t-dilation c t • z‖^2<ε at e
    linarith only [u,e,mul_le_mul_of_nonneg_right l.le (sq_nonneg ‖f t-z‖)]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using r.sqrt
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.damped_scalar
#print axioms BernoulliFlow.Evolution.damped

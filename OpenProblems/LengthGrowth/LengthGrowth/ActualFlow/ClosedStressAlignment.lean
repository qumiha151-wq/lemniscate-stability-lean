import LengthGrowth.ActualFlow.StressPhaseAlignment

noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.StressPhase

theorem closed_alignment (c:ClosedFrenetCurve) {h:ℝ} (hh:0<h) :
    |∫u in 0..c.period, defect h (c.curvature u) (c.curvature₁ u)| ≤
      (3/h)*(∫u in 0..c.period,|c.force u|)+6*h^2*c.period := by
  let k:=c.curvature
  let p:=c.curvature₁
  let F:=c.force
  let W:=fun u=>workTerm h (k u) (p u) (F u)
  let B:=fun u=>lowTerm h (k u) (p u)
  let A:=fun u=>defect h (k u) (p u)
  have ck:Continuous k:=c.curvature_continuous
  have cp:Continuous p:=c.curvature₁_continuous
  have cf:Continuous F:=c.force_continuous
  have ca:Continuous (fun u=>amplitude h (k u) (p u)):=by unfold amplitude;fun_prop
  have nz u := (amplitude_pos hh (k u) (p u)).ne'
  have cw:Continuous W:=by unfold W workTerm;fun_prop (disch:=intro u;first|exact nz u|exact pow_ne_zero _ (nz u))
  have cb:Continuous B:=by unfold B lowTerm;fun_prop (disch:=intro u;exact pow_ne_zero _ (nz u))
  have cd:Continuous A:=by unfold A defect;fun_prop (disch:=intro u;exact mul_ne_zero (by norm_num) (nz u))
  have dp u:HasDerivAt p (F u-k u^3/2) u:=by
    have d:=c.curvature₁_deriv u
    simpa only [F,k,p,ClosedFrenetCurve.force,add_sub_cancel_right] using d
  have fp:Function.Periodic (fun u=>flux h (k u) (p u)) c.period:=fun u=>by
    change flux h (c.curvature (u+c.period)) (c.curvature₁ (u+c.period))=_
    rw [c.curvature_periodic,c.curvature₁_periodic]
  have zero:(∫u in 0..c.period,W u-B u-A u)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>flux_derivative hh (c.curvature_deriv u) (dp u))
      (((cw.sub cb).sub cd).intervalIntegrable _ _)]
    rw [show flux h (k c.period) (p c.period)=flux h (k 0) (p 0) by simpa only [zero_add] using fp 0,sub_self]
  rw [intervalIntegral.integral_sub (f:=fun u=>W u-B u) (g:=A) ((cw.sub cb).intervalIntegrable _ _) (cd.intervalIntegrable _ _)] at zero
  change |∫u in 0..c.period,A u|≤_
  rw [←sub_eq_zero.mp zero]
  apply (intervalIntegral.abs_integral_le_integral_abs c.period_pos.le).trans
  have bound u:|W u-B u|≤(3/h)*|F u|+6*h^2:=(abs_sub _ _).trans
    (add_le_add (work_low_bounds hh (k u) (p u) (F u)).1 (work_low_bounds hh (k u) (p u) (F u)).2)
  have ineq:=intervalIntegral.integral_mono_on (μ:=volume) c.period_pos.le ((cw.sub cb).abs.intervalIntegrable 0 c.period)
    (((cf.abs.const_mul (3/h)).add continuous_const).intervalIntegrable 0 c.period) (fun u _=>bound u)
  change (∫u in 0..c.period,|W u-B u|)≤∫u in 0..c.period,(3/h)*|F u|+6*h^2 at ineq
  rw [intervalIntegral.integral_add ((cf.abs.const_mul _).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at ineq
  simpa only [mul_comm (6*h^2) c.period] using ineq

end LengthGrowth.StressPhase
#print axioms LengthGrowth.StressPhase.closed_alignment

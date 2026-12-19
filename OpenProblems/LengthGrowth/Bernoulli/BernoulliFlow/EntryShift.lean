import BernoulliFlow.EntryDual

/-! # Completion of the square at the trial angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

theorem err_test {f : ℝ → ℝ} (a : Continuous f) :
    av (fun t => f t*err t) ≤ rms f*0.00065 :=
  (le_abs_self _).trans ((r_cs a err_c).trans
    (mul_le_mul_of_nonneg_left err_small (rn _)))

theorem shift {f g : ℝ → ℝ} (z : Axial f g) (b : rms f ≤ 0.13) :
    2*av (fun t => f t*rhs t)+av (fun t => pot t*f t^2)-
      0.47*rms g^2 ≤ 0.010602 := by
  have a := z.cf
  have q := pos (z.sub Y_axial)
  have p (t : ℝ) : pot t*(f t-Y t)^2=
      pot t*f t^2-2*(pot t*(f t*Y t))+pot t*(Y t*Y t) := by ring
  rw [av_eq p,av_add (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop),av_sm,
    r_sub z.cg V_c] at q
  have c := cross _ _ Y_axial
  rw [show av (fun t => V t*V t) = rms V^2 by rw [rsq];simp only [sq]] at c
  have d := err_test (a.fun_sub Y_c)
  simp only [sub_mul] at d
  rw [av_sub (by fun_prop) (by fun_prop)] at d
  linarith only [q,c,d,err_test a,rhs_Y,b,cross _ _ z,
    sq_nonneg (rms (fun t => f t-Y t)-0.0040625)]

theorem dual_id {θ k : ℝ → ℝ} (z : Axial θ k) :
    0.53*rms (fun t => k t-barK t)^2=
    0.53*rms (fun t => wave t-barK t)^2+
      (rms k^2-2.8481312674+2*0.97*av (fun t => (θ t-ang t)*Turning.slope t))+
      2*av (fun t => (θ t-ang t)*rhs t)-0.47*rms (fun t => k t-wave t)^2 := by
  have v := z.sub model_angle
  have j := av_parts v.pf barK_p v.df barK_d v.cg barD_c
  have a := z.cf
  have b := z.cg
  simp only [sub_mul] at j
  rw [av_sub (by fun_prop) (by fun_prop),av_sub (by fun_prop) (by fun_prop)] at j
  have r (t : ℝ) : (θ t-ang t)*rhs t=0.53*(θ t*barD t-ang t*barD t)-
      0.50*((θ t-ang t)*Turning.slope t) := by unfold rhs;ring
  rw [av_eq r,av_sub (by fun_prop) (by fun_prop),av_sm,av_sm,av_sub (by fun_prop) (by fun_prop),
    diff_energy z explicit_reference,r_sub z.cg barK_c,r_sub wave_c barK_c]
  linarith only [j,model_energy]

theorem shifted {θ k : ℝ → ℝ} (z : Aligned θ k) :
    rms (fun t => k t-barK t) < 0.2985 := by
  have a := shift (z.toAxial.sub model_angle) (tube z).1
  apply (sq_lt_sq₀ (rn _) (by norm_num)).mp
  linarith only [dual_id z.toAxial,a,source z,curvature_offset]

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.shift
#print axioms BernoulliFlow.Entry.dual_id
#print axioms BernoulliFlow.Entry.shifted

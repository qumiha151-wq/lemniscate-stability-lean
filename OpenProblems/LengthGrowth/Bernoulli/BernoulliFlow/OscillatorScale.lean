import BernoulliFlow.TubeProfile

/-! # Changing units for the local estimate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

def osc (x : ℝ) := K x/(3*rho)
def vel (x : ℝ) := D x/(3*rho^2)

theorem osc_d (t : ℝ) : HasDerivAt osc (ratio*Bound.r*vel t) t := by
  apply ((K_d t).div_const _).congr_deriv
  unfold vel ratio Bound.r
  norm_num;field_simp [rho_pos.ne']

theorem vel_d (t : ℝ) : HasDerivAt vel (ratio*(-2*Bound.r*osc t^3)) t := by
  apply ((D_d t).div_const _).congr_deriv
  unfold osc ratio Bound.r
  norm_num;field_simp [rho_pos.ne'];ring

theorem osc_law (t : ℝ) : vel t^2=1-osc t^4 := by
  unfold osc vel
  field_simp [rho_pos.ne']
  linarith only [first_integral t]

theorem cur_osc (t : ℝ) : Bound.cur (osc t)=K t/ratio := by
  unfold Bound.cur osc Bound.r ratio;field_simp [rho_pos.ne']

theorem vel_vel (t : ℝ) : Bound.vel (vel t)=D t/ratio^2 := by
  unfold Bound.vel vel Bound.r ratio;field_simp [rho_pos.ne']

theorem rms_div (f : ℝ → ℝ) {u : ℝ} (p : 0<u) :
    rms (fun t => f t/u)=rms f/u := by
  apply (sq_eq_sq₀ (rn _) (div_nonneg (rn _) p.le)).mp
  rw [rsq,div_pow,rsq]
  simp only [div_pow]
  simp only [div_eq_mul_inv,av_ms]

namespace Tube
variable (a : Tube)

def frame : Bound.Frame where
  σ := ratio
  sp := scale_pos
  sl := scaled.2
  u := osc
  w := vel
  h := fun t => a.h t/ratio
  y := fun t => a.y t/ratio^2
  g := fun t => a.g t/ratio^3
  z := fun t => a.z t/ratio^2
  e := a.e
  up t := by unfold osc;rw [K_p]
  wp t := by unfold vel;rw [D_p]
  hp t := by dsimp only;rw [a.jet.pk]
  yp t := by dsimp only;rw [period_d a.jet.pk a.jet.dk t]
  zp t := by dsimp only;rw [a.zp]
  ep := a.dev.ep
  du := osc_d
  dw := vel_d
  dh t := by
    apply ((a.jet.dk t).div_const _).congr_deriv
    field_simp [scale_pos.ne']
  dy t := by
    apply ((a.jet.dv t).div_const _).congr_deriv
    field_simp [scale_pos.ne']
  dz t := by
    apply ((a.zd t).div_const _).congr_deriv
    rw [vel_vel];field_simp [scale_pos.ne']
  de t := (a.dev.ed t).congr_deriv (by field_simp [scale_pos.ne'])
  cg := by fun_prop
  law := osc_law

theorem frame_rms : rms a.frame.h=rms a.h/ratio := rms_div a.h scale_pos
end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.osc_law
#print axioms BernoulliFlow.Contraction.Tube.frame_rms

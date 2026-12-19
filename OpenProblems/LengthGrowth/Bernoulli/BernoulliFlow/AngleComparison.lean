import BernoulliFlow.AngleCenter

/-! # Reference angle and curvature in mean square -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

theorem r_dist {f g k : ℝ → ℝ} (a : Continuous f) (b : Continuous g) (c : Continuous k) :
    rms (fun t => f t-k t) ≤ rms (fun t => f t-g t)+rms (fun t => g t-k t) := by
  simpa only [sub_add_sub_cancel] using rms_add (a.fun_sub b) (b.fun_sub c)

theorem B_bar : rms (fun t => B t-barB t) ≤ 0.00025 := by
  refine le_trans ?_ approximation.le
  exact (sq_le_sq₀ (rn _) (rn _)).mp (gap_one
    (fun t => by rw [B_p,barB_p]) (fun t => (B_d t).sub (barB_d t)) delta_c
    (by rw [av_sub B_c barB_c,B_m,barB_m,sub_zero]))

theorem angle_bound : rms (fun t => B t-ang t) ≤ 0.045 := by
  have a : rms (fun t => barB t-ang t) ≤ 0.0447 := by
    apply (sq_le_sq₀ (rn _) (by norm_num)).mp
    rw [rsq];unfold barB ang;simp only [sq];av_ring;norm_num
  linarith only [r_dist B_c barB_c ang_c,B_bar,a]

theorem curve_bound : rms (fun t => K t-wave t) ≤ 0.126 := by
  have a : rms (fun t => barK t-wave t) ≤ 0.1257 := by
    rw [show (fun t => barK t-wave t)=(fun t => -(wave t-barK t)) by
      funext t;ring,rms_neg]
    apply (sq_le_sq₀ (rn _) (by norm_num)).mp
    linarith only [curvature_offset]
  have b : rms (fun t => K t-barK t) ≤ 0.00025 := approximation.le
  linarith only [r_dist K_c barK_c wave_c,a,b]

theorem angle_linear : rms (fun t => Turning.slope t+2.184*sin (B t)) ≤ 0.104 := by
  have a := r_abs (by fun_prop) (by norm_num) explicit_reference.jump
  have d := r_mul (B_c.fun_sub ang_c) ((show Continuous (fun t => sin (B t)-sin (ang t)) by fun_prop)) (a:=1)
    (by norm_num) (fun t => by rw [one_mul];exact abs_sin_sub_sin_le _ _)
  have i := rms_add (f:=fun t => Turning.slope t+2.184*sin (ang t)) (by fun_prop)
    (((show Continuous (fun t => sin (B t)-sin (ang t)) by fun_prop)).const_mul 2.184)
  rw [show (fun t => Turning.slope t+2.184*sin (ang t)+2.184*(sin (B t)-sin (ang t)))=
      (fun t => Turning.slope t+2.184*sin (B t)) by funext t;ring] at i
  have p : rms (fun t => 2.184*(sin (B t)-sin (ang t))) ≤
      2.184*rms (fun t => sin (B t)-sin (ang t)) := by
    apply (sq_le_sq₀ (rn _) (mul_nonneg (by norm_num) (rn _))).mp
    rw [rms_scale,mul_pow]
  linarith only [i,p,d,a,angle_bound]
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.angle_bound
#print axioms BernoulliFlow.Contraction.curve_bound
#print axioms BernoulliFlow.Contraction.angle_linear

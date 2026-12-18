import SolitonClassification.Minimum.Wallis

/-! # An elementary product of two elliptic integrals -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

theorem moment_step (n : ℕ) :
    ((n:ℝ)+3)*moment (n+4)=((n:ℝ)+1)*moment n := by
  have c (j : ℕ) (b : ℝ) : Continuous (fun t => b*(height t^j*speed t)) := by fun_prop
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=π)
    (fun t _ => virial n t)
    (((c n (n+1)).fun_sub (c (n+4) (n+3))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((c _ _).intervalIntegrable _ _)
    ((c _ _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at i
  have a : height π=0 := by simp [height]
  have b : height 0=0 := by simp [height]
  simp only [a,b,zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero] at i
  exact (sub_eq_zero.mp i).symm

theorem moment_three : moment 3=1 := by
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=π)
    (f':=fun t => -2*height t^3*speed t) (fun t _ => rate_d t)
    ((show Continuous (fun t => -2*height t^3*speed t) by fun_prop).intervalIntegrable _ _)
  simp only [mul_assoc,intervalIntegral.integral_const_mul] at i
  norm_num [rate,BernoulliGeometry.slope] at i
  unfold moment;linarith only [i]

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

theorem atan_d (t : ℝ) :
    HasDerivAt (fun t => -arctan (cos t)) (height t^1*speed t) t := by
  apply ((hasDerivAt_cos t).arctan.neg).congr_deriv
  unfold height speed
  rw [←root_sq t]
  ring

theorem moment_one : moment 1=π/2 := by
  unfold moment
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => atan_d t)
    (((hc.pow 1).mul sc).intervalIntegrable _ _),cos_zero,cos_pi,arctan_neg,arctan_one]
  ring

theorem moment_product : moment 0*moment 2=π := by
  rw [wallis moment moment_nn moment_mono moment_step,moment_one,moment_three];ring

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

theorem half_lobes {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π) :
    (∫ t in (0:ℝ)..2*π,f t)=2*(∫ t in (0:ℝ)..π,f t) := by
  rw [two_mul,←intervalIntegral.integral_add_adjacent_intervals
    (b:=π) (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    p.intervalIntegral_add_eq π 0,zero_add,two_mul]

theorem total_length : arc (2*π)=2*moment 0 := by
  have i : Function.Periodic speed π := by intro t;simp [speed,root]
  simpa [arc,moment] using half_lobes sc i

theorem total_square :
    (∫ t in (0:ℝ)..2*π,curvature t^2*speed t)=18*moment 2 := by
  have i : Function.Periodic (fun t => height t^2*speed t) π := by
    intro t;simp [height,speed,root,div_pow]
  have e (t : ℝ) : curvature t^2*speed t=9*(height t^2*speed t) := by unfold curvature;ring
  simp only [e,intervalIntegral.integral_const_mul]
  rw [half_lobes (by fun_prop) i];unfold moment;ring

/-- Exact bending product in the elementary Bernoulli parametrization. -/
theorem exact_product : arc (2*π)*(∫ t in (0:ℝ)..2*π,curvature t^2*speed t)=36*π := by
  rw [total_length,total_square];linarith only [moment_product]

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.moment_step
#print axioms ClosedSimilarity.Minimum.moment_three
#print axioms ClosedSimilarity.Minimum.moment_one
#print axioms ClosedSimilarity.Minimum.moment_product
#print axioms ClosedSimilarity.Minimum.total_length
#print axioms ClosedSimilarity.Minimum.total_square
#print axioms ClosedSimilarity.Minimum.exact_product

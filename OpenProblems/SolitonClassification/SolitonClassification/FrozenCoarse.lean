import SolitonClassification.FrozenIncoming
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Real Set Filter
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Incoming
variable {z : Orbit} (u : Incoming z)

private theorem positive_at_end {a b : ℝ → ℝ} {x : ℝ}
    (past : Tendsto a atBot (𝓝 0))
    (da : ∀ t, HasDerivAt a (b t) t) (ineq : ∀ t ≤ x, 0 ≤ a t + b t) :
    0 ≤ a x := by
  let w (t : ℝ) := exp t * a t
  have dw (t : ℝ) : HasDerivAt w (exp t * (a t+b t)) t := by
    apply ((Real.hasDerivAt_exp t).mul (da t)).congr_deriv
    ring
  have mon : MonotoneOn w (Iic x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic x)
      (fun t _ => (dw t).continuousAt.continuousWithinAt)
      (fun t _ => (dw t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dw t).deriv]
    exact mul_nonneg (Real.exp_pos t).le (ineq t (mem_Iic.mp (interior_subset ht)))
  have lim : Tendsto w atBot (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_atBot.mul past
  have nonneg : 0 ≤ exp x * a x := by
    apply le_of_tendsto lim
    filter_upwards [eventually_le_atBot x] with t ht
    exact mon ht (mem_Iic.mpr le_rfl) ht
  exact nonneg_of_mul_nonneg_right nonneg (Real.exp_pos x)

theorem speed_upper {x : ℝ} (ar : u.arc x) : z.v x ≤ z.k x + u.θ x := by
  apply sub_nonneg.mp
  apply positive_at_end (a:=fun r => z.k r + u.θ r - z.v r)
    (b:=fun r => z.v r + z.k r - (-(z.k r)^3/2-z.p r))
    (by simpa only [add_zero,sub_zero] using (u.curv.add u.angle).sub u.slope)
    (fun t => ((z.dk t).add (u.dθ t)).sub (z.dv t))
  intro t ht
  obtain ⟨p,_,k⟩ := ar t ht
  have f : -z.p t ≤ u.θ t := (u.fs t).trans_le (Real.sin_le p.le)
  linarith only [f,k,pow_pos k 3]

theorem curvature_upper {x : ℝ} (ar : u.arc x) : z.k x ≤ 2*u.θ x := by
  apply sub_nonneg.mp
  apply positive_at_end (a:=fun r => 2*u.θ r-z.k r)
    (b:=fun r => 2*z.k r-z.v r)
    (by simpa only [mul_zero,sub_zero] using (u.angle.const_mul 2).sub u.curv)
    (fun t => ((u.dθ t).const_mul 2).sub (z.dk t))
  intro t ht
  have sv := u.speed_upper (x:=t) (fun y hy => ar y (hy.trans ht))
  linarith only [sv,(ar t ht).1]

theorem coarse_comparison {x : ℝ} (ar : u.arc x) :
    z.k x ^ 2 / 2 ≤ π^2 * (1 - z.g x) := by
  obtain ⟨p,cap,k⟩ := ar x le_rfl
  have low : u.θ x ≤ π * sin (u.θ x/2) := by
    have a := Real.mul_le_sin (show 0 ≤ u.θ x/2 by positivity)
      (show u.θ x/2 ≤ π/2 by linarith only [cap])
    rw [div_mul_eq_mul_div] at a
    linarith only [(div_le_iff₀ Real.pi_pos).mp a]
  have ub : z.k x ≤ 2 * (π * sin (u.θ x/2)) := by linarith only [low,u.curvature_upper ar]
  have trig : (1 - z.g x) = 2*sin (u.θ x/2)^2 := by
    have co := Real.cos_two_mul (u.θ x/2)
    rw [show 2*(u.θ x/2)=u.θ x by ring] at co
    rw [u.gc]
    linarith only [co,Real.sin_sq_add_cos_sq (u.θ x/2)]
  rw [trig]
  nlinarith only [pow_le_pow_left₀ k.le ub 2]

end ClosedSimilarity.FrozenStress.Incoming
#print axioms ClosedSimilarity.FrozenStress.Incoming.coarse_comparison

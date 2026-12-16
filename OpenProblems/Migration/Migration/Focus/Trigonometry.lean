import Migration.Focus.Geometry
import Migration.Focus.Averages
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Tangent moments, reflection, and the two half-turn kernels. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
namespace Oval
variable (E : Oval) (x : ℝ)
def i := E.a*cos x^2 + E.b*sin x^2
def j := (E.b-E.a)*sin x*cos x
def w := arctan (E.j x / E.i x)

theorem positive_i : 0 < E.i x := by
  have a := E.ha
  have b := E.hb
  have c : 0 ≤ E.a*cos x^2 := by positivity
  have d : 0 ≤ E.b*sin x^2 := by positivity
  rcases (sq_nonneg (cos x)).eq_or_lt with h|h
  · have hs : sin x^2=1 := by linarith [sin_sq_add_cos_sq x]
    unfold i; rw [hs,mul_one]; linarith
  exact add_pos_of_pos_of_nonneg (mul_pos a h) d

theorem i_sq : E.i x^2 + E.j x^2=E.M x := by
  unfold i j M X Y
  linear_combination (E.a^2*cos x^2+E.b^2*sin x^2)*sin_sq_add_cos_sq x

theorem dw : HasDerivAt E.w (E.r x-1) x := by
  have co := hasDerivAt_cos x
  have si := hasDerivAt_sin x
  have a : HasDerivAt E.i (2*E.j x) x := by
    apply ((((co.pow 2).const_mul E.a)).add ((si.pow 2).const_mul E.b)).congr_deriv
    unfold j; ring
  have b : HasDerivAt E.j ((E.b-E.a)*(cos x^2-sin x^2)) x := by
    apply (((si.const_mul (E.b-E.a)).mul co)).congr_deriv; ring
  have k : (E.b-E.a)*(cos x^2-sin x^2)*E.i x-E.j x*(2*E.j x)=E.d-E.M x := by
    unfold i j d M X Y
    linear_combination (E.a*E.b*(sin x^2+cos x^2+1)-E.a^2*cos x^2-E.b^2*sin x^2)*
      sin_sq_add_cos_sq x
  have hn := (E.positive_i x).ne'
  apply ((b.div a hn).arctan).congr_deriv
  have e : 1+(E.j x/E.i x)^2=E.M x/E.i x^2 := by
    field_simp
    exact E.i_sq x
  change 1/(1+(E.j x/E.i x)^2)*( _ / E.i x^2)=_
  rw [k,e,r,E.square]
  change _ = E.d/E.M x-1
  have p := (E.posM x).ne'
  field_simp


theorem mean_r : mean E.r=1 := by
  have h : E.w T=E.w 0 := by simp [w,j,i,T,cos_two_pi,sin_two_pi]
  have c : Continuous (fun x => E.r x-1) := E.contR.sub continuous_const
  have k : mean (fun x => E.r x-1)=0 := by
    unfold mean
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => E.dw t)
      (c.intervalIntegrable 0 T),h,sub_self,zero_div]
  rw [mean_sub E.contR continuous_const,mean_const,sub_eq_zero] at k
  exact k

end Oval

end

section

open Real
namespace Oval
variable (E : Oval)

theorem halfD : Function.Periodic E.D π := by
  intro q; simp [D,M,X,Y,sin_add_pi,cos_add_pi]
theorem antiX : Function.Antiperiodic E.X₀ π := by
  intro q; simp [X₀,X,E.halfD q,cos_add_pi,neg_div]
theorem antiY : Function.Antiperiodic E.Y₀ π := by
  intro q; simp [Y₀,Y,E.halfD q,sin_add_pi,neg_div]

theorem orth : prod E.X₀ E.Y₀=0 := by
  let f := fun x => E.X₀ x*E.Y₀ x
  have u (x : ℝ) : f (T-x) = -f x := by
    simp [f,X₀,Y₀,D,M,X,Y,T,sin_sub,cos_sub,cos_two_pi,sin_two_pi,neg_div]
  have m := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=T) f T
  simp only [u,intervalIntegral.integral_neg,sub_self,sub_zero] at m
  change (∫ x in (0:ℝ)..T, f x)/T=0
  rw [show (∫ x in (0:ℝ)..T, f x)=0 by linarith,zero_div]

theorem total : mass E.X₀+mass E.Y₀=1 := by
  have a : Continuous (fun t => E.X₀ t^2) := E.contX.pow 2
  have b : Continuous (fun t => E.Y₀ t^2) := E.contY.pow 2
  unfold mass
  rw [←mean_add a b]
  simp only [E.unit,mean_const]

theorem actualY (ab : E.a ≠ E.b) : mass E.Y₀=E.b/(E.a+E.b) := by
  have a := E.ha
  have b := E.hb
  have e : (fun x => (E.a^2-E.b^2)*E.Y₀ x^2) =
      fun x => E.a*E.b*E.r x-E.b^2 := by
    funext x
    have n := E.nz x
    unfold Y₀ r d
    field_simp
    have v := E.square x
    unfold X Y at v
    unfold Y
    linear_combination E.b^2*v + E.a^2*E.b^2*sin_sq_add_cos_sq x
  have h := congrArg mean e
  have c : Continuous (fun x => E.a*E.b*E.r x) := continuous_const.mul E.contR
  rw [mean_scale,mean_sub c continuous_const,mean_scale,mean_const,E.mean_r] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr ab)
  rw [←mul_div_assoc,eq_div_iff (by positivity : E.a+E.b≠0)]
  unfold mass
  linarith

theorem circleY (ab : E.a=E.b) : mass E.Y₀=E.b/(E.a+E.b) := by
  have h (x : ℝ) : E.Y₀ x=sin x := by
    have p : E.D x=E.b := by
      have k := E.square x
      unfold X Y at k
      rw [ab,mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one] at k
      nlinarith [E.pos x,E.hb]
    rw [Y₀,p,Y,mul_div_cancel_left₀ _ E.hb.ne']
  have d (x : ℝ) : HasDerivAt (fun t => (t-sin t*cos t)/2) (E.Y₀ x^2) x := by
    rw [h]
    apply (((hasDerivAt_id' x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).div_const
      2).congr_deriv
    linarith [sin_sq_add_cos_sq x]
  unfold mass mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((E.contY.pow 2).intervalIntegrable 0 T),ab]
  have b := E.hb
  have t := pi_pos
  simp only [T,sin_two_pi,sin_zero,zero_mul,sub_zero]
  field_simp
  ring

theorem masses : mass E.X₀=E.a/(E.a+E.b) ∧ mass E.Y₀=E.b/(E.a+E.b) := by
  have a := E.ha
  have b := E.hb
  have k : mass E.Y₀=E.b/(E.a+E.b) := (eq_or_ne E.a E.b).elim E.circleY E.actualY
  have q : E.a/(E.a+E.b)+E.b/(E.a+E.b)=1 := by
    rw [← add_div,div_self (by positivity)]
  exact ⟨by linarith [E.total],k⟩
end Oval

end

section

open Real
def half (f : ℝ → ℝ) := (∫ t in (0:ℝ)..π, f t)/π

theorem split {f : ℝ → ℝ} (c : Continuous f) :
    mean f=half (fun t => (f t+f (π+t))/2) := by
  have b : Continuous (fun t => f (π+t)) := by fun_prop
  unfold mean half
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (c.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left,add_zero, intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 π) (c.intervalIntegrable π (π+π)),show π+π=T by unfold T;ring]
  unfold T
  ring

theorem half_eq {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π) :
    half f=mean f := by
  rw [split c]; apply congrArg half; funext x
  rw [add_comm π,p]; ring

theorem half_shift {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f π) (x : ℝ) :
    half (fun t => f (x+t))=mean f := by
  rw [←half_eq c p]
  unfold half
  rw [intervalIntegral.integral_comp_add_left,add_zero,p.intervalIntegral_add_eq x 0,zero_add]

theorem half_scale (f : ℝ → ℝ) (b : ℝ) : half (fun x => b*f x)=b*half f := by
  unfold half
  rw [intervalIntegral.integral_const_mul];ring
theorem half_const (c : ℝ) : half (fun _ => c)=c := by
  unfold half
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel_left₀ _ pi_pos.ne']

theorem half_sub {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    half (fun x => f x-g x)=half f-half g := by
  unfold half
  rw [intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]
  ring
theorem half_add {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    half (fun x => f x+g x)=half f+half g := by
  unfold half
  rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]
  ring

theorem half_nn (f : ℝ → ℝ) : 0≤half (fun x => f x^2) :=
  div_nonneg (intervalIntegral.integral_nonneg pi_pos.le (fun _ _ => sq_nonneg _)) pi_pos.le

theorem half_cs {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    half (fun t => f t*g t)^2 ≤ half (fun t => f t^2)*half (fun t => g t^2) := by
  let A := half (fun t => f t^2)
  let B := half (fun t => f t*g t)
  let C := half (fun t => g t^2)
  have c (t : ℝ) : 0 ≤ t^2*A+C-2*t*B := by
    have e : Continuous (fun x => t^2*f x^2) := by fun_prop
    have i : Continuous (fun x => t^2*f x^2+g x^2) := by fun_prop
    have j : Continuous (fun x => 2*t*(f x*g x)) := by fun_prop
    have w := half_nn (fun x => t*f x-g x)
    have z : (fun x => (t*f x-g x)^2) =
        fun x => t^2*f x^2+g x^2-2*t*(f x*g x) := by funext x;ring
    rw [z,half_sub i j,half_add e (g:=fun x => g x^2) (b.pow 2),half_scale,half_scale] at w
    exact w
  change B^2 ≤ A*C
  rcases (show 0≤A from half_nn _).eq_or_lt with z|p
  · rw [←z,zero_mul]
    by_cases q : B=0
    · simp [q]
    have e := c ((C+1)/(2*B))
    rw [←z,mul_zero,zero_add] at e
    field_simp at e
    linarith
  have w := c (B/A)
  field_simp at w
  linarith

theorem roll_half {f : ℝ → ℝ} (a : Continuous f) (p : Function.Periodic f π) (x : ℝ) :
    roll f x=half (fun t => (π/2*sin t)*f (x+t)) := by
  have e : Continuous (fun t => weight t*f (x+t)) :=
    contW.mul (a.comp (continuous_const.add continuous_id))
  unfold roll
  rw [split e]
  apply congrArg half; funext t
  rw [add_comm π t,show x+(t+π)=x+t+π by ring,p,weight,weight,sin_add_pi]
  ring

theorem roll_anti {f : ℝ → ℝ} (a : Continuous f) (p : Function.Antiperiodic f π) (x : ℝ) :
    roll f x=half (fun t => ((π/2-t)*sin t)*f (x+t)) := by
  have e : Continuous (fun t => weight t*f (x+t)) :=
    contW.mul (a.comp (continuous_const.add continuous_id))
  unfold roll
  rw [split e]
  apply congrArg half; funext t
  rw [add_comm π t,show x+(t+π)=x+t+π by ring,p,weight,weight,sin_add_pi]
  ring

end

section

open Real

theorem mean_translate {f : ℝ → ℝ} (p : Function.Periodic f T) (x : ℝ) :
    mean (fun t => f (x+t))=mean f := by
  change (∫ t in (0:ℝ)..T,f (x+t))/T=mean f
  rw [mean_shift f p,mul_div_cancel_left₀ _ tpos.ne']

theorem mean_reverse (f : ℝ → ℝ) : mean (fun t => f (T-t))=mean f := by
  unfold mean
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem weight_reverse (x : ℝ) : weight (T-x)=weight x := by
  rw [weight,weight,T,sin_sub,sin_two_pi,cos_two_pi]
  ring

theorem roll_exchange {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    prod f (roll g) = mean (fun t => weight t*mean (fun x => f x*g (x+t))) := by
  have w := contW
  have z : Continuous (Function.uncurry (fun x t => f x*(weight t*g (x+t)))) := by
    unfold Function.uncurry
    fun_prop
  unfold prod roll
  simp only [←mean_scale]
  rw [mean_swap z]
  apply congrArg mean
  funext t
  apply congrArg mean
  funext x
  ring

theorem roll_selfadjoint {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    (p : Function.Periodic f T) (q : Function.Periodic g T) :
    prod f (roll g) = prod g (roll f) := by
  rw [roll_exchange a b,roll_exchange b a,←mean_reverse (fun t =>
    weight t*mean (fun x => g x*f (x+t)))]
  apply congrArg mean
  funext t
  rw [weight_reverse]
  have h : Function.Periodic (fun x => g x*f (x+(T-t))) T := by
    intro x
    simp only [q x,add_right_comm x T (T-t),p (x+(T-t))]
  rw [← mean_translate h t]
  simp only [show ∀ x, t+x+(T-t)=x+T by intro x;ring,p _]
  congr 1
  apply congrArg mean
  funext x
  rw [add_comm t x,mul_comm]

end

end MigrationGeometry.Focus

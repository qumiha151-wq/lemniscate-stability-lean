import SolitonClassification.Limits.CircularLaw

/-! # Undoing the doubled phase at an arbitrary nonzero half-revolution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def coefficient (t : ℝ) := Q (ellipseVariable t)/(4*omega0*D*t^2)

def relativeError (p : Profile) (u a : ℝ) := p.H^2*(p.totalTurn u/a-1)

theorem angular_identity (p : Profile) (u : ℝ) {a : ℝ}
    (i : a≠0) (h : spin (2*a)=1) :
    (p.marker u).im=relativeError p u a*(2*a*Real.sinc (2*(p.totalTurn u-a))) := by
  let x := 2*(p.totalTurn u-a)
  have z : spin (2*p.totalTurn u)=spin x := by
    rw [show 2*p.totalTurn u=x+2*a by unfold x;ring,spin_add,h,mul_one]
  have v : Real.sin x=x*Real.sinc x := by
    by_cases j : x=0
    · rw [j,Real.sin_zero,zero_mul]
    rw [Real.sinc_of_ne_zero j,mul_div_cancel₀ _ j]
  rw [Profile.marker,z,spin_eq,←Complex.ofReal_pow]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_im,Complex.add_im,Complex.I_re,Complex.I_im,Complex.one_im,mul_zero,
    mul_one,zero_mul,add_zero,zero_add,sub_zero]
  rw [v,relativeError]
  unfold x
  field_simp

theorem read_angle {p : ℕ → Profile} {u : ℕ → ℝ} {a t : ℝ} (i : a≠0)
    (h : spin (2*a)=1) (j : Tendsto (fun n => (p n).totalTurn (u n)) atTop (𝓝 a))
    (k : Tendsto (fun n => ((p n).marker (u n)).im) atTop (𝓝 (coefficient t*(2*a)))) :
    Tendsto (fun n => relativeError (p n) (u n) a) atTop (𝓝 (coefficient t)) := by
  have z := (j.sub_const a).const_mul 2
  rw [sub_self,mul_zero] at z
  have c := ((Real.continuous_sinc.tendsto _).comp z).const_mul (2*a)
  rw [Real.sinc_zero,mul_one] at c
  have d := mul_ne_zero (two_ne_zero' ℝ) i
  have v := k.div c d
  rw [mul_div_cancel_right₀ _ d] at v
  apply v.congr'
  filter_upwards [c.eventually_ne d] with n y
  rw [Pi.div_apply,angular_identity _ _ i h]
  exact mul_div_cancel_right₀ _ y

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.angular_identity
#print axioms ClosedSimilarity.Limits.Selected.read_angle

import SolitonClassification.Decay.Theorem

/-! # The physical equation at the slow scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- h is the square of the spatial scale. D is the complex generator.
Y is position divided by the scale and t is arclength divided by the scale. -/
structure Motion where
  h : ℝ
  hp : 0 < h
  D : ℂ
  Y : ℝ → ℂ
  T : ℝ → ℂ
  K : ℝ → ℝ
  J : ℝ → ℝ
  F : ℝ → ℝ
  unit : ∀ t, ‖T t‖=1
  dY : ∀ t, HasDerivAt Y (T t) t
  dT : ∀ t, HasDerivAt T ((h:ℂ)*K t*Complex.I*T t) t
  dK : ∀ t, HasDerivAt K (h*J t) t
  dJ : ∀ t, HasDerivAt J (F t-h*K t^3/2) t
  project : ∀ t, (F t:ℂ)*Complex.I*T t=(T t^2*conj (D*Y t)-D*Y t)/2

namespace Motion
variable (z : Motion)

def W (t : ℝ) := ((z.K t:ℂ)^2/2+(z.J t:ℂ)*Complex.I)*z.T t
def w (t : ℝ) := ‖z.W t‖
def e (t : ℝ) := z.W t/(z.w t:ℂ)

theorem W_d (t : ℝ) : HasDerivAt z.W ((z.F t:ℂ)*Complex.I*z.T t) t := by
  apply (((((z.dK t).ofReal_comp.pow 2).div_const 2).add
    ((z.dJ t).ofReal_comp.mul_const Complex.I)).mul (z.dT t)).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply]
  push_cast
  linear_combination (z.J t:ℂ)*z.h*z.K t*z.T t*Complex.I_sq

theorem W_d' (t : ℝ) :
    HasDerivAt z.W ((z.T t^2*conj (z.D*z.Y t)-z.D*z.Y t)/2) t :=
  (z.W_d t).congr_deriv (z.project t)

theorem F_bound (t : ℝ) : |z.F t|≤‖z.D‖*‖z.Y t‖ := by
  have q := congrArg norm (z.project t)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,z.unit,
    mul_one,mul_one,norm_div,Complex.norm_ofNat] at q
  rw [q,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_pow,z.unit,one_pow,one_mul,RCLike.norm_conj,norm_mul]
  linarith

theorem Y_c : Continuous z.Y := continuous_iff_continuousAt.mpr fun t => (z.dY t).continuousAt
theorem T_c : Continuous z.T := continuous_iff_continuousAt.mpr fun t => (z.dT t).continuousAt
theorem K_c : Continuous z.K := continuous_iff_continuousAt.mpr fun t => (z.dK t).continuousAt
theorem J_c : Continuous z.J := continuous_iff_continuousAt.mpr fun t => (z.dJ t).continuousAt
theorem W_c : Continuous z.W := continuous_iff_continuousAt.mpr fun t => (z.W_d t).continuousAt
theorem w_c : Continuous z.w := z.W_c.norm

theorem F_c : Continuous z.F := by
  let f := fun t => ((z.T t^2*conj (z.D*z.Y t)-z.D*z.Y t)/2)/(Complex.I*z.T t)
  have n (t : ℝ) : Complex.I*z.T t≠0 :=
    mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.mp (by rw [z.unit];norm_num))
  have h : Continuous f := by
    have := z.T_c
    have := z.Y_c
    unfold f
    fun_prop (disch := exact n _)
  have e : z.F=fun t => (f t).re := by
    funext t
    dsimp only [f]
    rw [←z.project,mul_assoc, mul_div_cancel_right₀ _ (n t),Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.comp h
end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.W_d'
#print axioms ClosedSimilarity.Limits.Motion.F_bound

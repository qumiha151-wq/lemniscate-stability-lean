import LengthGrowth.ActualFlow.RotatingCertificate

noncomputable section
namespace LengthGrowth.RotatingFront.Profile

/-- Unit tangent with initial direction 1. -/
def direction (a : Profile) (s : ℝ) : ℂ :=
  Complex.exp (↑(∫ u in (0:ℝ)..s, a.k u)*Complex.I)

/-- Inverting the velocity of the rotating dilation fixes the center. -/
def place (a : Profile) (s : ℝ) : ℂ :=
  (((1:ℂ)/2-↑a.w*Complex.I)⁻¹) * (↑(a.G s) - ↑(a.F s)*Complex.I) * a.direction s

variable (a : Profile)

theorem direction_zero : a.direction 0 = 1 := by
  simp [direction]

theorem direction_norm (s : ℝ) : ‖a.direction s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem direction_deriv (s : ℝ) :
    HasDerivAt a.direction ((a.k s : ℂ)*Complex.I*a.direction s) s := by
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have ht := intervalIntegral.integral_hasDerivAt_right (ck.intervalIntegrable 0 s)
    ck.stronglyMeasurable.stronglyMeasurableAtFilter ck.continuousAt
  apply (ht.ofReal_comp.mul_const Complex.I).cexp.congr_deriv
  exact mul_comm _ _

theorem D_ne : (1:ℂ)/2-↑a.w*Complex.I ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

theorem place_eq (s : ℝ) :
    ((1:ℂ)/2-↑a.w*Complex.I)*a.place s =
    (↑(a.G s) - ↑(a.F s)*Complex.I)*a.direction s := by
  unfold place
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ a.D_ne,one_mul]

/-- The normal and tangential force terms cancel using the profile ODE. -/
private theorem cancellation (k F G w : ℂ) :
    (1/2-k*F) - (k*G+w)*Complex.I + (G-F*Complex.I)*(k*Complex.I) =
    1/2 - w*Complex.I := by
  linear_combination -F*k*Complex.I_sq

theorem place_deriv (s : ℝ) : HasDerivAt a.place (a.direction s) s := by
  have hd := (a.dG s).ofReal_comp.sub ((a.dF s).ofReal_comp.mul_const Complex.I)
  apply ((hd.const_mul (((1:ℂ)/2-↑a.w*Complex.I)⁻¹)).mul (a.direction_deriv s)).congr_deriv
  simp only [Pi.sub_apply]
  push_cast
  calc
    _ = ((1:ℂ)/2-↑a.w*Complex.I)⁻¹ *
      ((1/2-↑(a.k s)*↑(a.F s)) - (↑(a.k s)*↑(a.G s)+↑a.w)*Complex.I +
        (↑(a.G s) - ↑(a.F s)*Complex.I)*(↑(a.k s)*Complex.I)) * a.direction s := by ring
    _ = _ := by rw [cancellation,inv_mul_cancel₀ a.D_ne,one_mul]

theorem place_continuous : Continuous a.place :=
  continuous_iff_continuousAt.mpr fun s => (a.place_deriv s).continuousAt

theorem place_zero (h : Matching.Front a) : a.place 0 = 0 := by
  simp [place,h.origin.2.1,h.origin.2.2]

theorem direction_neg (h : Matching.Front a) (s : ℝ) : a.direction (-s) = a.direction s := by
  have ht := intervalIntegral.integral_comp_neg (a:=0) (b:=s) a.k
  simp_rw [fun x => (h.parity x).1] at ht
  rw [intervalIntegral.integral_neg,neg_zero,intervalIntegral.integral_symm 0 (-s)] at ht
  unfold direction
  rw [neg_inj.mp ht]

theorem place_neg (h : Matching.Front a) (s : ℝ) : a.place (-s) = -a.place s := by
  unfold place
  rw [(h.parity s).2.2.1,(h.parity s).2.2.2,a.direction_neg h]
  push_cast
  ring

end LengthGrowth.RotatingFront.Profile
#print axioms LengthGrowth.RotatingFront.Profile.direction_norm
#print axioms LengthGrowth.RotatingFront.Profile.place_deriv
#print axioms LengthGrowth.RotatingFront.Profile.place_zero
#print axioms LengthGrowth.RotatingFront.Profile.place_neg

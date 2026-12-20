import SolitonClassification.Limits.CorrectionParity

/-! # The corrected complex square is radial at every reflection section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def coreRe (ε x y w θ : ℝ) :=
  w*f₀ x y+ε*atPhase (f₁ x y) θ+ε^2/w*atPhase (f₂ x y) θ

def coreIm (ε x y w θ : ℝ) :=
  w*g₀ x y+ε*atPhase (g₁ x y) θ+ε^2/w*atPhase (g₂ x y) θ

def corrected (ε x y w θ ψ : ℝ) : ℂ :=
  spin (2*ψ)*((coreRe ε x y w θ:ℂ)+(coreIm ε x y w θ:ℂ)*Complex.I)

theorem zero_on_section {f : Wave} (a : reflect f= -f)
    {t : ℝ} (n : ℤ) (h : 2*t=n*cycle) : atPhase f t=0 := by
  have u := (at_p f).int_mul n (-t)
  rw [←h,show -t+2*t=t by ring,←reflect_at,a,at_neg] at u
  linarith only [u]

theorem endpoint_imag (ε y w : ℝ) {t : ℝ} (n : ℤ) (h : 2*t=n*cycle) :
    coreIm ε 0 y w t=0 := by
  have a := rho_g₁ 0 y
  have b := rho_g₂ 0 y
  rw [neg_zero] at a b
  rw [coreIm,g₀,zero_on_section a n h,zero_on_section b n h]
  ring

theorem endpoint (ε y w ψ : ℝ) {t : ℝ} (n : ℤ) (h : 2*t=n*cycle) :
    corrected ε 0 y w t ψ=spin (2*ψ)*(coreRe ε 0 y w t:ℂ) := by
  rw [corrected,endpoint_imag _ _ _ n h,Complex.ofReal_zero,zero_mul,add_zero]

theorem endpoint_sine (ε y w ψ : ℝ) {t : ℝ} (n : ℤ) (h : 2*t=n*cycle) :
    (corrected ε 0 y w t ψ).im=sin (2*ψ)*coreRe ε 0 y w t := by
  rw [endpoint _ _ _ _ n h,spin_eq]
  simp only [Complex.mul_im,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,add_zero,mul_one]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.zero_on_section
#print axioms ClosedSimilarity.Limits.Selected.endpoint
#print axioms ClosedSimilarity.Limits.Selected.endpoint_sine

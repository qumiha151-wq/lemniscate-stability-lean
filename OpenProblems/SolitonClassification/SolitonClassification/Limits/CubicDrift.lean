import SolitonClassification.Limits.EllipseCubic

/-! # The scalar angular drift obtained by integrating the cubic -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

/-- The six coefficients in the selected-ellipse formula. -/
def drift : Cubic :=
  ⟨-4*h/3-2*γ+58*γ^3/15,1/3+9*γ^2/5,5/18+9*γ^2/10,
   -γ/3-3*γ^3,2/9-12*γ^2/5,1/6-43*γ^2/30⟩

def major (t : ℝ) := D*(1+t^2)/(2*t)
def amplitude (t : ℝ) := D*(1-t^2)/(2*t)
def x (t θ : ℝ) := amplitude t*sin (2*θ)
def y (t θ : ℝ) := amplitude t*cos (2*θ)-major t

def realPart (t θ : ℝ) :=
  cos (2*θ)*drift.re (x t θ) (y t θ)-sin (2*θ)*drift.im (x t θ) (y t θ)

def imagPart (t θ : ℝ) :=
  sin (2*θ)*drift.re (x t θ) (y t θ)+cos (2*θ)*drift.im (x t θ) (y t θ)

theorem amplitude_sq (t : ℝ) : amplitude t^2=3*γ*ellipseVariable t := by
  rw [amplitude,div_pow,mul_pow,mul_pow,D_sq,ellipseVariable]
  ring

theorem major_sq {t : ℝ} (i : 0<t) : major t^2=3*γ+amplitude t^2 := by
  rw [major,div_pow,mul_pow,D_sq,amplitude_sq,ellipseVariable]
  field_simp
  ring

theorem real_poly (t θ : ℝ) :
    realPart t θ=sin (2*θ)*(drift.sine (amplitude t) (major t)).eval (cos (2*θ)) :=
  drift.real_polynomial _ _ _ _ (sin_sq_add_cos_sq _)

theorem imag_poly (t θ : ℝ) :
    imagPart t θ=(drift.cosine (amplitude t) (major t)).eval (cos (2*θ)) :=
  drift.imag_polynomial _ _ _ _ (sin_sq_add_cos_sq _)

theorem value {t : ℝ} (i : 0<t) :
    (drift.cosine (amplitude t) (major t)).value=amplitude t*Q (ellipseVariable t) := by
  rw [drift.coefficient _ _ _ (major_sq i),amplitude_sq]
  exact congrArg (amplitude t*·) (drift_combination γ h (ellipseVariable t))

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.amplitude_sq
#print axioms ClosedSimilarity.Limits.Selected.major_sq
#print axioms ClosedSimilarity.Limits.Selected.value

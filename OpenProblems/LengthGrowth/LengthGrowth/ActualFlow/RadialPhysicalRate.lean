import LengthGrowth.ActualFlow.RadialPolarGeometry
import LengthGrowth.ActualFlow.IntrinsicScaling

noncomputable section
open scoped ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

theorem polar_normal_component {r p : ℝ → ℝ} {x : ℝ} (hr : HasDerivAt r (p x) x) :
    (conj (axis x) * normal (polarPosition r) x).re = -r x * inverseSpeed r p x := by
  rw [normal,tangent,arcDerivative,polar_speed hr,(polarPosition_deriv hr).deriv,Complex.real_smul]
  change (conj (axis x) * (Complex.I * ((inverseSpeed r p x : ℂ) *
    (axis x * ((p x : ℂ) + (r x : ℂ) * Complex.I))))).re = _
  have e : conj (axis x) * axis x = 1 := by rw [Complex.conj_mul',axis_norm]; norm_num
  rw [show conj (axis x) * (Complex.I * ((inverseSpeed r p x : ℂ) *
    (axis x * ((p x : ℂ) + (r x : ℂ) * Complex.I)))) =
    (conj (axis x) * axis x) * ((inverseSpeed r p x : ℂ) * ((p x : ℂ) * Complex.I - r x)) by
      linear_combination conj (axis x) * axis x * (inverseSpeed r p x : ℂ) * (r x : ℂ) * Complex.I_sq,
    e,one_mul]
  simp [Complex.mul_re]
  ring

def evolvingPosition (R τ : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (t : ℝ) :=
  scalePosition (R t) (polarPosition (r (τ t)))

/-- The actual normal-velocity equation, expressed in a moving polar chart,
implies the normalized fourth-order scalar equation at its spacetime point. -/
theorem radial_pde_of_normal_motion {R τ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {p q c d : ℝ → ℝ}
    {t x a : ℝ} (positiveR : 0 < R t) (positive : ∀ y, 0 < r (τ t) y)
    (clock : HasDerivAt τ (1 / R t^4) t) (scale : HasDerivAt R (1 / (2 * R t^3)) t)
    (dt : HasDerivAt (fun z => r z x) a (τ t))
    (dr : ∀ y, HasDerivAt (r (τ t)) (p y) y) (dp : ∀ y, HasDerivAt p (q y) y)
    (dq : ∀ y, HasDerivAt q (c y) y) (dc : ∀ y, HasDerivAt c (d y) y)
    (motion : (conj (deriv (fun s => evolvingPosition R τ r s x) t) *
       normal (evolvingPosition R τ r t) x).re = -force (evolvingPosition R τ r t) x) :
    a = radialRhs (r (τ t) x-1) (p x) (q x) (c x) (d x) := by
  let b := r (τ t) x
  let v := inverseSpeed (r (τ t)) p x
  have vp : 0 < v := by
    dsimp [v,inverseSpeed,speedSq]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos (positive x),sq_nonneg (p x)]))
  let z := (1/(2*R t^3))*b + R t*(a*(1/R t^4))
  have vel : HasDerivAt (fun s => evolvingPosition R τ r s x) ((z:ℂ)*axis x) t := by
    have eqf : (fun s => evolvingPosition R τ r s x) =
        (fun s => ((R s * r (τ s) x : ℝ) : ℂ) * axis x) := by
      funext s
      simp [evolvingPosition,scalePosition,polarPosition,Complex.real_smul,mul_assoc]
    rw [eqf]
    exact (((scale.mul (dt.comp t clock)).ofReal_comp).mul_const (axis x))
  have normeq : normal (evolvingPosition R τ r t) x = normal (polarPosition (r (τ t))) x := by
    unfold evolvingPosition normal
    rw [scalePosition_tangent positiveR]
  rw [vel.deriv,normeq,map_mul,Complex.conj_ofReal,mul_assoc,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re,polar_normal_component (dr x),
    evolvingPosition,scalePosition_force positiveR] at motion
  rw [← polar_actual_force (r (τ t)) p q c d positive dr dp dq dc x]
  change z * (-b * v) = - (force (polarPosition (r (τ t))) x / R t ^ 3) at motion
  change a = force (polarPosition (r (τ t))) x / (b * v) - b/2
  have bp : 0 < b := positive x
  dsimp [z] at motion
  field_simp [positiveR.ne'] at motion
  field_simp [bp.ne',vp.ne']
  nlinarith

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.radial_pde_of_normal_motion

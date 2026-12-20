import SolitonClassification.Reflection.EllipticTime

/-! # The limiting velocity has norm strictly below the speed of every approximant -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Timing
open Axes Oval

def velocityAt (a ξ : ℝ) : ℂ :=
  ((D*cos ξ:ℝ):ℂ)+((D*a*sin ξ:ℝ):ℂ)*Complex.I

theorem ellipse_d (a ξ : ℝ) :
    HasDerivAt (Oval.ellipse a) (velocityAt a ξ) ξ := by
  apply (((hasDerivAt_sin ξ).const_mul D).ofReal_comp.sub
    (((hasDerivAt_cos ξ).const_mul (D*a)).ofReal_comp.mul_const Complex.I)).congr_deriv
  rw [velocityAt]
  push_cast
  ring

theorem velocity_norm (a ξ : ℝ) :
    ‖velocityAt a ξ‖=D*ovalWeight a ξ := by
  have p := D_pos
  have b : 0≤ovalWeight a ξ := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,velocityAt,mul_pow,weight_sq]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im];ring

variable {a : ℝ} (i : a∈Ioo (0:ℝ) 1)
include i

theorem path_d (τ : ℝ) :
    HasDerivAt (path a)
      ((omega0/ovalWeight a (angleAt a τ)) • velocityAt a (angleAt a τ)) τ :=
  (ellipse_d a _).scomp τ (angular_d i τ)

theorem path_speed (τ : ℝ) : ‖deriv (path a) τ‖=γ ∧ γ<1 := by
  have p := Bearing.weight i.1 (angleAt a τ)
  rw [(path_d i τ).deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos omega0_pos p),
    velocity_norm]
  refine ⟨?_,gamma_lt_one⟩
  rw [D,←freq];field_simp

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.path_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.path_speed

import SolitonClassification.Limits.SpatialBound
import SolitonClassification.Limits.Window

/-! # The generator applied to position is a Lipschitz load -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def orbit := Pitch.ofSupport (p.c.centeredSupportProfile p.law) p.c.period_pos p.varies
def loadAt (s : ℝ) := ‖p.D*p.X s‖

theorem load_eq (s : ℝ) : p.orbit.R s = p.loadAt s^2 := by
  rw [orbit,Radius.factor,loadAt,norm_mul,mul_pow,←Complex.normSq_eq_norm_sq,
    ←Complex.normSq_eq_norm_sq]
  simp only [D,X,ClosedUnitFrenetCurve.lowBendingCurve,Complex.normSq_add_mul_I,
    radial,ClosedUnitFrenetCurve.centeredSupportProfile,ClosedUnitFrenetCurve.normalSupport,
    ClosedUnitFrenetCurve.tangentSupport]
  congr 1
  linear_combination (p.c.x s^2+p.c.y s^2)*p.c.unit s

theorem orbit_force (s : ℝ) : p.orbit.F s = p.c.force s := by
  have h := p.law s
  rw [p.c.positionForce_eq] at h
  exact h.symm

theorem load_lip (s t : ℝ) : |p.loadAt s-p.loadAt t|≤scaleBound*|s-t| := by
  apply (abs_norm_sub_norm_le ..).trans
  rw [←mul_sub,norm_mul]
  have b : ‖p.X s-p.X t‖ ≤ 1*‖s-t‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=p.X) (f':=p.T) (fun u _ => (p.c.lowBendingCurve.curve_deriv u).hasDerivWithinAt)
      (fun u _ => (p.c.lowBendingCurve.tangent_unit u).le) (mem_univ t) (mem_univ s)
  rw [one_mul,Real.norm_eq_abs] at b
  exact mul_le_mul p.generator_bound b (norm_nonneg _) (zero_le_one.trans scale_large)

theorem load_scaled (t : ℝ) :
    p.loadAt (p.arcAt t) = p.A*‖p.D*p.slow.Y t‖ := by
  change _ = p.A*‖p.D*(p.X (p.arcAt t)/p.A)‖
  rw [←mul_div_assoc,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.Ap,
    mul_div_cancel₀ _ p.Ap.ne']
  rfl

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.load_eq
#print axioms ClosedSimilarity.Limits.Profile.load_lip
#print axioms ClosedSimilarity.Limits.Profile.load_scaled

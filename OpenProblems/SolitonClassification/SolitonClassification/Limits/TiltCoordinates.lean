import SolitonClassification.Limits.TiltAngle

/-! # The stretched point is its radius times the direction of the global angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Bearing
variable {t : ℝ} (d : 0<t)

include d

theorem root (x : ℝ) :
    √(1+(side t x/forward t x)^2)=ovalWeight t x/forward t x := by
  have p := pos d x
  have k := weight d x
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),div_pow,div_pow,←length,add_div,div_self (by positivity)]

theorem point (x : ℝ) :
    ovalWeight t x*cos (beta t x)=cos x ∧ ovalWeight t x*sin (beta t x)=t*sin x := by
  have p := pos d x
  have k := weight d x
  rw [beta,cos_add,sin_add,cos_arctan,sin_arctan,root d]
  constructor
  · field_simp
    rw [side,forward]
    linear_combination cos x*cos_sq_add_sin_sq x
  field_simp
  rw [side,forward]
  linear_combination t*sin x*cos_sq_add_sin_sq x

theorem unit (x : ℝ) :
    (ovalWeight t x:ℂ)*spin (beta t x)=
      (cos x:ℂ)+(t:ℂ)*sin x*Complex.I := by
  rw [spin_eq,mul_add,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,
    (point d x).1,(point d x).2,Complex.ofReal_mul]

end Bearing

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Bearing.point
#print axioms ClosedSimilarity.Limits.Selected.Bearing.unit

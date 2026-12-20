import SolitonClassification.Limits.SignedAxes

/-! # Identify the relative stress direction in both orientations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Ellipse
variable {Y W : ℝ → ℂ} (e : Ellipse Y W)

def polar (Y W : ℝ → ℂ) (s : ℝ) := Bearing.beta (ratio Y) (angleFrom W 0 s)

include e

theorem polar_unit (s : ℝ) (σ : ℝ) (i : σ=1 ∨ σ= -1) :
    (radius W s:ℂ)*spin (σ*polar Y W s)=
      (cos (angleFrom W 0 s):ℂ)+(σ:ℂ)*(ratio Y:ℂ)*sin (angleFrom W 0 s)*Complex.I := by
  obtain ⟨a,b⟩ := Bearing.point e.ratio_bounds.1 (angleFrom W 0 s)
  rw [←e.weight] at a b
  rw [spin_sign i,polar,mul_add,←Complex.ofReal_mul,a,←mul_assoc,←Complex.ofReal_mul,
    mul_left_comm (radius W s),b,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

variable {σ : ℝ} (h : Signed Y W σ)
include h

theorem direction (s : ℝ) :
    axis W s=spin (σ*polar Y W s)*axis W 0 := by
  have p := Complex.ofReal_ne_zero.mpr (radius_pos (e.live s)).ne'
  have k := Complex.ofReal_ne_zero.mpr D_pos.ne'
  apply mul_left_cancel₀ (mul_ne_zero k p)
  have v := companion_axis (e.live s)
  rw [Complex.ofReal_mul] at v
  change companion W s=(D:ℂ)*(radius W s:ℂ)*axis W s at v
  rw [←v,(e.2.2.2.2.2.2 s).2.2,h.2,e.initial,
    mul_assoc (D:ℂ) (radius W s:ℂ),←mul_assoc (radius W s:ℂ),
    e.polar_unit s _ h.1]
  ring

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.polar_unit
#print axioms ClosedSimilarity.Limits.Ellipse.direction

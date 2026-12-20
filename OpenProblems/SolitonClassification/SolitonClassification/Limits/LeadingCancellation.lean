import SolitonClassification.Limits.FirstCorrection

/-! # The slow derivative and the exact source remaining at order one -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem leading_real (x y : ℝ) :
    (2*x) • X₁ x y-(2*y) • X₂ x y-f₀ x y • W x y-g₀ x y • B₂ x y=leadingRe x y := by
  apply wave_ext
  intro t
  simp only [f₀,g₀,X₁,X₂,leadingRe,B₂,at_sub,at_add,at_neg,at_scale]
  ring

theorem leading_imag (x y : ℝ) :
    (2*y) • X₁ x y+(2*x) • X₂ x y-g₀ x y • W x y+f₀ x y • B₂ x y=leadingIm x y := by
  apply wave_ext
  intro t
  simp only [f₀,g₀,X₁,X₂,leadingIm,B₂,at_sub,at_add,at_neg,at_scale]
  ring

def sourceRe (x y : ℝ) :=
  X₁ x y*A+X₂ x y*B-B₂ x y*g₁ x y-fast x y*leadingRe x y

def sourceIm (x y : ℝ) :=
  X₁ x y*C+X₂ x y*E+B₂ x y*f₁ x y-fast x y*leadingIm x y

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.leading_real
#print axioms ClosedSimilarity.Limits.Selected.leading_imag

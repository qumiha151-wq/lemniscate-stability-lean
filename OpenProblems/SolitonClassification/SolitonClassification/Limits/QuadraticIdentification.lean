import SolitonClassification.Limits.LeadingCancellation

/-! # Derive all eight coefficient waves by the oscillator energy identity alone -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem v_square (t : ℝ) : atPhase vW t^2=1-atPhase u t^2 := by linarith only [oval_wave t]

theorem v_cube (t : ℝ) : atPhase vW t^3=(1-atPhase u t^2)*atPhase vW t := by
  rw [pow_succ,v_square]

theorem source_real (x y : ℝ) :
    sourceRe x y=realSource.val x y := by
  apply wave_ext
  intro t
  simp only [sourceRe,X₁,X₂,B₂,R,W,L,fast,leadingRe,g₁,A,B,C,E,
    Quad.val,realSource,oddPart,evenPart,G,at_mul,at_sub,at_add,at_scale,at_pow,at_neg]
  ring_nf
  simp only [v_cube,v_square]
  ring

theorem source_imag (x y : ℝ) :
    sourceIm x y=imagSource.val x y := by
  apply wave_ext
  intro t
  simp only [sourceIm,X₁,X₂,B₂,R,W,L,fast,leadingIm,f₁,A,B,C,E,
    Quad.val,imagSource,oddPart,evenPart,G,at_mul,at_sub,at_add,at_scale,at_pow,at_neg]
  ring_nf
  simp only [v_cube,v_square]
  ring

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.source_real
#print axioms ClosedSimilarity.Limits.Selected.source_imag

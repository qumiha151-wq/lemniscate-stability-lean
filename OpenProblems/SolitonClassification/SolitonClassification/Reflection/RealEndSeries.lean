import SolitonClassification.Reflection.DampedReading

/-! # A smooth real endpoint coefficient including both parities of the half-period -/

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

abbrev End := ℝ × State

def realSeries (p : End) : Data ℝ :=
  constant (p.2.2.1.1*f₀ 0 p.2.1.2)+p.1 • damping (f₁ 0 p.2.1.2)+
    (p.1^2/p.2.2.1.1) • (inverseSpan*damping (f₂ 0 p.2.1.2))

theorem realSeries_cd {p : End} (h : 0<p.2.2.1.1) : ContDiffAt ℝ ∞ realSeries p := by
  have w := h.ne'
  unfold realSeries f₀ f₁ f₂ Quad.val
  fun_prop (disch:=assumption)

theorem realSeries_top (p : End) : realSeries p ⊤=p.2.2.1.1*f₀ 0 p.2.1.2 := by
  simp only [realSeries,ContinuousMap.add_apply,constant_apply,ContinuousMap.smul_apply,
    ContinuousMap.mul_apply,damping_top,smul_eq_mul,mul_zero,add_zero]

theorem realSeries_count (p : End) (j : ℕ) :
    realSeries p j=Hits.realEnd j p.1 p.2 := by
  simp only [realSeries,ContinuousMap.add_apply,constant_apply,ContinuousMap.smul_apply,
    ContinuousMap.mul_apply,smul_eq_mul,damping_count,inverse_fin,Hits.realEnd,coreRe,
    small,div_eq_mul_inv]
  ring

theorem far_coefficient {t : ℝ} (d : 0<t) (H : ℝ) :
    realSeries (H,far t) ⊤= -(3*γ*(1-t^2)) := by
  rw [realSeries_top,far,f₀]
  simp only [div_pow,neg_sq,D_sq]
  field_simp
  ring

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.realSeries_cd
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.far_coefficient

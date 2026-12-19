import SolitonClassification.Limits.HalfMoments
import SolitonClassification.Limits.ReturnArc

/-! # One limiting traversal captures all three half-turn integrals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

structure HalfArc (Y W : ℝ → ℂ) (s t : ℝ) : Prop where
  inc : s<t
  extent : t-s=halfLength (ratio Y)
  bending : γ*(∫ y in s..t, ‖W y‖)=halfBending (ratio Y)
  counting : frequency W s t=halfCount (ratio Y)

theorem Chain.zero_ratio {Y W : ℝ → ℂ} (a : Chain Y W) : ratio Y=0 := by
  rw [ratio,a.origin,norm_zero,zero_div]

theorem Chain.half_arc {Y W : ℝ → ℂ} (a : Chain Y W) :
    HalfArc Y W (-halfTime) halfTime := by
  obtain ⟨i,j,k⟩ := flat_lengths
  have b := a.bending a.center
  have c := a.phase_arc a.center
  have r : radius W 0=1 := by rw [radius,a.peak,Real.sqrt_one]
  simp only [r,one_pow,mul_one,a.central_cut.1,a.central_cut.2] at b c
  refine ⟨by linarith [half_pos],?_,?_,?_⟩
  · rw [a.zero_ratio,i];ring
  · rw [a.zero_ratio,j,←intervalIntegral.integral_const_mul];exact b
  rw [a.zero_ratio,k,frequency,c,kappa_value]

theorem Trace.half_arc {Y W : ℝ → ℂ} (a : Trace Y W) (e : Ellipse Y W)
    {t : ℝ} (i : angleFrom W 0 t=π) :
    HalfArc Y W 0 t := by
  have j := a.rotated e (L:=t) (.inr ⟨1,le_rfl,by rw [Nat.cast_one,one_mul,i]⟩)
  have q : angleFrom W 0 t/(2*π)=1/2 := by rw [i];field_simp
  refine ⟨e.2.2.2.2.1.lt_iff_lt.mp (by rw [angle_self,i];exact pi_pos),?_,?_,?_⟩
  · rw [sub_zero]
    exact j.length.trans (by rw [q,halfLength];ring)
  · exact j.energy.trans (by rw [q,halfBending];ring)
  exact j.inflections.trans (by rw [q,halfCount];ring)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.half_arc
#print axioms ClosedSimilarity.Limits.Trace.half_arc

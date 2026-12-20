import SolitonClassification.Limits.StressTurn

/-! # Exact single-period return of the corrected observable at every integral half-turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

theorem samples_return {u : ℝ} (h : p.SupportLap u) (f : ℝ → ℝ → Wave) :
    (arc g).sample f u=(arc g).sample f 0 := by
  have a := phase_period g true (f (X p true 0) (Y p 0)) h 0
  rw [zero_add] at a
  have v := p.w_period h 0
  have b := p.along_period h 0
  have c := p.across_period h 0
  rw [zero_add] at v b c
  simpa only [Arc.sample,arc,X,Y,s,b,c,v] using a

theorem square_return {u : ℝ} (h : p.SupportLap u) {n : ℤ} (i : turn p u=n*π)
    (ε : ℝ) : (arc g).argument ε u=(arc g).argument ε 0 := by
  have a : (arc g).x u=(arc g).x 0 ∧ (arc g).y u=(arc g).y 0 ∧
      (arc g).w u=(arc g).w 0 := by
    have v := p.w_period h 0
    have b := p.along_period h 0
    have c := p.across_period h 0
    rw [zero_add] at v b c
    simp only [arc,X,Y,s,b,c,v,and_self]
  have e : (arc g).ψ 0=0 := by simp [arc,cumulative]
  have m := samples_return g h
  unfold Arc.sample at m
  rw [Arc.argument,Arc.argument,corrected,corrected,spin_double g h i,e,mul_zero,spin_zero,
    coreRe,coreRe,coreIm,coreIm,m f₁,m f₂,m g₁,m g₂,a.1,a.2.1,a.2.2]

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.samples_return
#print axioms ClosedSimilarity.Limits.Selected.Physical.square_return

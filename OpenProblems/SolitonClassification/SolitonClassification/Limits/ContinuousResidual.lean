import SolitonClassification.Limits.SquareReturn

/-! # Continuity of the residual and its sampled phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem residual_cont (q : Quad) :
    Continuous (fun z : ℝ × ℝ => residual q z.1 z.2) := by
  unfold residual Quad.dx Quad.dy Quad.val X₁ X₂ fast R W L
  fun_prop

theorem secondRe_cont : Continuous (fun z : ℝ × ℝ => secondRe z.1 z.2) := by
  exact (residual_cont realSource).sub (by unfold B₂ R L Quad.val;fun_prop)

theorem secondIm_cont : Continuous (fun z : ℝ × ℝ => secondIm z.1 z.2) := by
  exact (residual_cont imagSource).add (by unfold B₂ R L Quad.val;fun_prop)

namespace Arc
variable (p : Arc)

structure Regular : Prop where
  cx : Continuous p.x
  cy : Continuous p.y
  cw : Continuous p.w
  cθ : Continuous p.θ
  cψ : Continuous p.ψ
  live : ∀ t, 0<p.w t

theorem sample_cont (a : p.Regular) {q : ℝ → ℝ → Wave}
    (e : Continuous (fun z : ℝ × ℝ => q z.1 z.2)) :
    Continuous (p.sample q) :=
  (e.comp (a.cx.prodMk a.cy)).eval ((AddCircle.continuous_mk' cycle).comp a.cθ)

theorem remainder_cont (a : p.Regular) : Continuous p.remainder :=
  (spin_c.comp (a.cψ.const_mul 2)).mul
    ((Complex.continuous_ofReal.comp (p.sample_cont a secondRe_cont)).add
      ((Complex.continuous_ofReal.comp (p.sample_cont a secondIm_cont)).mul continuous_const))

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.residual_cont
#print axioms ClosedSimilarity.Limits.Selected.Arc.remainder_cont

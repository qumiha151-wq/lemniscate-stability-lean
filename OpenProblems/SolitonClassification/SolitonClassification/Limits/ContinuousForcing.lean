import SolitonClassification.Limits.ContinuousResidual

/-! # The inverse-stress weighted error is continuous on every regular arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Arc
variable (p : Arc) {a b : ℝ → ℝ}

theorem change_cont (q : Quad) (z : p.Regular) (i : Continuous a) (j : Continuous b) :
    Continuous (fun t => p.change q (a t) (b t) t) :=
  (i.mul (p.sample_cont z (q:=q.correction.dx) (by unfold Quad.dx;fun_prop))).add
    (j.mul (p.sample_cont z (q:=q.correction.dy) (by unfold Quad.dy;fun_prop)))

theorem forcing_cont (ε : ℝ) (z : p.Regular) (i : Continuous a) (j : Continuous b) :
    Continuous (fun t => p.forcing ε (a t) (b t) t) := by
  have u := p.change_cont realSource z i j
  have v := p.change_cont imagSource z i j
  have w := (continuous_const (y:=ε^2)).div z.cw (fun t => (z.live t).ne')
  have f (g : Wave) : Continuous (fun t => atPhase g (p.θ t)) := (at_c _).comp z.cθ
  have r : Continuous (fun t => p.errorRe ε (a t) (b t) t) :=
    ((z.cw.mul ((((z.cx.const_mul _).mul i).sub ((z.cy.const_mul _).mul j)))).add
      (((i.mul (f A)).add (j.mul (f B))).const_mul ε)).add (w.mul u)
  have m : Continuous (fun t => p.errorIm ε (a t) (b t) t) :=
    ((z.cw.mul ((((z.cy.const_mul _).mul i).add ((z.cx.const_mul _).mul j)))).add
      (((i.mul (f C)).add (j.mul (f E))).const_mul ε)).add (w.mul v)
  exact (spin_c.comp (z.cψ.const_mul 2)).mul
    ((Complex.continuous_ofReal.comp r).add
      ((Complex.continuous_ofReal.comp m).mul continuous_const))

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.forcing_cont

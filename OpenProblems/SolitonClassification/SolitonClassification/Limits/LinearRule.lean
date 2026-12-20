import SolitonClassification.Limits.QuadraticRule

/-! # Chain rule for the varying coefficients of the first correction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Arc
variable (p : Arc) {ε t m a b : ℝ} (s : p.Follows ε t m a b)

include s

theorem linear_rule {P Q dP dQ : Wave} {v : ℝ → ℝ → Wave}
    (d : Diff P dP) (e : Diff Q dQ)
    (i : Diff (p.x t • P+p.y t • Q) (-v (p.x t) (p.y t))) :
    HasDerivAt (p.sample (fun x y => x • P+y • Q))
      (m*((p.sample X₁ t+a)*atPhase P (p.θ t)+
          (p.sample X₂ t+b)*atPhase Q (p.θ t)-p.phaseSpeed ε t*p.sample v t)) t := by
  have u := p.from_phase s d
  have w := p.from_phase s e
  have z := p.from_phase s i
  simp only [at_add,at_scale,at_neg] at z
  have j := z.unique ((u.const_mul (p.x t)).add (w.const_mul (p.y t)))
  rw [mul_neg] at j
  simp only [sample]
  apply ((s.dx.mul u).add (s.dy.mul w)).congr_deriv
  simp only [sample]
  linarith only [j]

theorem first_re :
    HasDerivAt (p.sample f₁)
      (m*((p.sample X₁ t+a)*atPhase A (p.θ t)+
          (p.sample X₂ t+b)*atPhase B (p.θ t)-p.phaseSpeed ε t*p.sample leadingRe t)) t :=
  p.linear_rule s ((G_d.scale _).sub (r_d.scale _)) ((Uu_d.scale _).sub (U_d.scale _))
    (f₁_d _ _)

theorem first_im :
    HasDerivAt (p.sample g₁)
      (m*((p.sample X₁ t+a)*atPhase C (p.θ t)+
          (p.sample X₂ t+b)*atPhase E (p.θ t)-p.phaseSpeed ε t*p.sample leadingIm t)) t :=
  p.linear_rule s ((U_d.scale _).add (Uu_d.scale _)) ((r_d.scale _).sub (G_d.scale _))
    (g₁_d _ _)

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.first_re
#print axioms ClosedSimilarity.Limits.Selected.Arc.first_im

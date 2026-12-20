import SolitonClassification.Ray.SmoothShot

/-! # A closed unit-speed immersion in the ambient classification formalization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

def curve : ClosedUnitFrenetCurve where
  period := p.length
  period_pos := p.length_pos
  x s := (p.z.x.X s).re
  y s := (p.z.x.X s).im
  tx s := (p.z.x.T s).re
  ty s := (p.z.x.T s).im
  k := p.z.x.k
  v := p.z.x.v
  w := p.z.x.bend
  dx s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dX s)
  dy s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dX s)
  dtx s := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dT s)).congr_deriv
    simp
  dty s := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (p.z.x.dT s)).congr_deriv
    simp
  dk := p.z.x.dk
  dv := p.z.x.dv
  continuous_w := continuous_iff_continuousAt.mpr (fun t => (p.z.x.dbend t).continuousAt)
  unit s := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,p.z.x.norm_T,one_pow]
  periodic_x s := congrArg Complex.re (p.closes s).2.1
  periodic_y s := congrArg Complex.im (p.closes s).2.1
  periodic_tx s := congrArg Complex.re (p.closes s).1
  periodic_ty s := congrArg Complex.im (p.closes s).1
  periodic_k s := (p.support_periods s).1
  periodic_v s := (p.support_periods s).2.1

theorem supports (s : ℝ) :
    p.curve.normalSupport s = -p.z.x.F s ∧ p.curve.tangentSupport s = p.z.x.G s := by
  have h := p.curve.unit s
  simp only [ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport,curve,
    Shot.X,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im] at *
  constructor
  · linear_combination -(p.z.x.F s)*h
  · linear_combination (p.z.x.G s)*h

theorem law (s : ℝ) : p.curve.positionForce s = -p.curve.normalSupport s := by
  rw [p.curve.positionForce_eq,(p.supports s).1]
  change p.z.x.F s - p.z.x.k s^3/2 + p.z.x.k s^3/2 = _
  ring

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.curve
#print axioms ClosedSimilarity.Limits.Ray.Trip.law

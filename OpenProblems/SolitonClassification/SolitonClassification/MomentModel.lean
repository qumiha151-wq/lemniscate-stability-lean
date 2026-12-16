import SolitonClassification.MomentUnitSeed

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

namespace Placement
variable {m : Marked} (l : Placement m)

theorem law (s : ℝ) :
    deriv (deriv l.k0) s+l.k0 s^3/2 =
      -(l.x0 s*(-deriv l.y0 s)+l.y0 s*deriv l.x0 s)-
      (m.rot/l.d^4)*(l.x0 s*deriv l.x0 s+l.y0 s*deriv l.y0 s) := by
  have a := m.fits (s/l.d)
  rw [m.curve.positionForce_eq,ClosedUnitFrenetCurve.normalSupport,
    ClosedUnitFrenetCurve.tangentSupport,ClosedUnitFrenetCurve.force] at a
  rw [l.ddk,l.dx,l.dy,k0,x0,y0]
  have r := l.pos
  apply mul_left_cancel₀ (pow_pos r 3).ne'
  have f : l.d^4=m.dil := l.scale
  have g := l.x
  have j := l.y
  rw [←f] at a g j
  field_simp
  linear_combination 2*a - 2*m.curve.ty (s/l.d)*g + 2*m.curve.tx (s/l.d)*j

def model : Motion.Immersion (m.rot/l.d^4) (l.d*m.curve.period) where
  x := l.x0
  y := l.y0
  k := l.k0
  smoothX := contDiff_const.mul
    ((m.smooth.1.comp (contDiff_id.div_const _)).add contDiff_const)
  smoothY := contDiff_const.mul
    ((m.smooth.2.1.comp (contDiff_id.div_const _)).add contDiff_const)
  periodX s := by
    simp only [x0,add_div,mul_div_cancel_left₀ _ l.pos.ne',m.curve.periodic_x _]
  periodY s := by
    simp only [y0,add_div,mul_div_cancel_left₀ _ l.pos.ne',m.curve.periodic_y _]
  speed s := by rw [l.dx,l.dy,m.curve.unit]
  curvature := l.bend
  soliton := l.law

def seed : Motion.Seed :=
  ⟨m.rot/l.d^4,l.d*m.curve.period,l.model,mul_pos l.pos m.curve.period_pos⟩

end Placement

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.law
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.model
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.seed

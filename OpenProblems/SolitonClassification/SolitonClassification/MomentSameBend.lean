import SolitonClassification.MomentNecessary

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

variable {m : Marked} {c : ClosedUnitFrenetCurve}

theorem same_force (g : m.curve.k=c.k) : m.curve.force=c.force := by
  have v : m.curve.v=c.v := by
    funext t
    have d := m.curve.dk t
    rw [g] at d
    exact d.unique (c.dk t)
  have w : m.curve.w=c.w := by
    funext t
    have d := m.curve.dv t
    rw [v] at d
    exact d.unique (c.dv t)
  funext t
  rw [ClosedUnitFrenetCurve.force,g,w]
  rfl

/-- Only the signed curvature on the line is needed to transfer
the soliton law. In particular the two periods need not agree. -/
theorem carry (g : m.curve.k=c.k) : Solves c := by
  let u := fun t => m.along t*c.tx t-m.across t*c.ty t-(m.dil*c.x t-m.rot*c.y t)
  let v := fun t => m.along t*c.ty t+m.across t*c.tx t-(m.dil*c.y t+m.rot*c.x t)
  have du (t) : HasDerivAt u 0 t := by
    apply ((((m.along_rate t).mul (c.dtx t)).sub ((m.across_rate t).mul (c.dty t))).sub
      (((c.dx t).const_mul m.dil).sub ((c.dy t).const_mul m.rot))).congr_deriv
    rw [g];ring
  have dv (t) : HasDerivAt v 0 t := by
    apply ((((m.along_rate t).mul (c.dty t)).add ((m.across_rate t).mul (c.dtx t))).sub
      (((c.dy t).const_mul m.dil).add ((c.dx t).const_mul m.rot))).congr_deriv
    rw [g];ring
  refine ⟨m.dil,m.rot,u 0,v 0,fun t => ?_⟩
  rw [c.positionForce_eq,←same_force g,m.flux,←stationary_function du t,
    ←stationary_function dv t]
  unfold u v ClosedUnitFrenetCurve.normalSupport ClosedUnitFrenetCurve.tangentSupport
  linear_combination m.across t*(c.unit t)

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.same_force
#print axioms ClosedSimilarity.ShapeMoments.Images.carry

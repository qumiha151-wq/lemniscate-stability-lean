import SolitonClassification.MomentStandard
import SolitonClassification.MomentUnique

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Normalized period, pitch, peak curvature and the two velocity
components at the selected curvature maximum. -/
abbrev Signature := Fin 5 → ℝ

namespace Marked

def signature (m : Marked) : Signature :=
  ![m.curve.period,m.rot,m.curve.k 0,m.vx,m.vy]

variable {m n : Marked}

theorem Anchored.unique (a : Anchored m) (b : Anchored n) (e : m.signature=n.signature) :
    m=n := by
  have L : m.curve.period=n.curve.period := congrFun e 0
  have p : m.rot=n.rot := congrFun e 1
  have k : m.curve.k 0=n.curve.k 0 := congrFun e 2
  have u : m.vx=n.vx := congrFun e 3
  have w : m.vy=n.vy := congrFun e 4
  apply same_start
  · funext j
    cases j <;> simp [data,L,p,a.scale,b.scale,u,w]
  · funext j
    cases j <;> simp only [travel,physical,zero_mul]
    · exact a.x.trans b.x.symm
    · exact a.y.trans b.y.symm
    · exact a.tx.trans b.tx.symm
    · exact a.ty.trans b.ty.symm
    · exact k
    · exact a.stationary.trans b.stationary.symm

theorem eq_of_data (a : Anchored m) (b : Anchored n)
    (L : m.curve.period=n.curve.period) (p : m.rot=n.rot)
    (K : m.curve.k 0=n.curve.k 0) (U : m.along 0=n.along 0) (W : m.across 0=n.across 0) :
    m=n := by
  rw [a.drift.1,b.drift.1] at U
  rw [a.drift.2,b.drift.2] at W
  apply a.unique b
  rw [signature,signature,L,p,K,U,W]

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.Anchored.unique
#print axioms ClosedSimilarity.ShapeMoments.Marked.eq_of_data

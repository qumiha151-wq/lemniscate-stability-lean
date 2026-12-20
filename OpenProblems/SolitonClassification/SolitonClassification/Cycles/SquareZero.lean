import SolitonClassification.Cycles.RemainingDirections

/-! # The return derivative minus identity has square zero by three geometric variations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

theorem in_span {F : MapFamily} {σ t : ℝ} {k : ℕ} (h : Sign σ) (i : 0<t)
    (j : t≠1) (v : ReturnsAt F (launch σ t k)) (u : Body) :
    ∃ r, differential F (launch σ t k) (0,u)-u=axisX r := by
  obtain ⟨⟨x,y⟩,w⟩ := u
  let c := y/(σ*(-D))
  let a := deriv (elapsedAt (2*k)) t
  let H := elapsedAt (2*k) t
  have f : c*(σ*(-D))=y := div_mul_cancel₀ _ (mul_ne_zero h.ne (neg_ne_zero.mpr D_pos.ne'))
  have eq : ((0,((x,y),w)) : Base)=(0,axisX x)+c • (axisH a,axisY (σ*(-D)))+
      w • (axisH H,axisW 1)-(c*a+w*H) • (axisH 1,0) := by
    ext <;> simp [axisX,axisY,axisW,axisH,-mul_neg,f]
  refine ⟨-(c*a+w*H)*spike t,?_⟩
  rw [eq,map_sub,map_add,map_add,map_smul,map_smul,map_smul,
    column_phase h i v j,column_ratio h i v,column_scale h i v,column_time h i v]
  ext <;> simp [axisX,axisY,axisW,-mul_neg,f]
  ring

theorem square_zero {F : MapFamily} {σ t : ℝ} {k : ℕ} (h : Sign σ) (i : 0<t)
    (j : t≠1) (v : ReturnsAt F (launch σ t k)) (u : Body) :
    let A := linearPart F (launch σ t k) ⊤
    A (A u-u)=A u-u := by
  have e (w : Body) : linearPart F (launch σ t k) ⊤ w=
      differential F (launch σ t k) (0,w) := rfl
  obtain ⟨r,b⟩ := in_span h i j v u
  dsimp only
  rw [e u,b,e,column_phase h i v j]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.square_zero

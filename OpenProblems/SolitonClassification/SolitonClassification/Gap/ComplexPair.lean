import SolitonClassification.Gap.ObservedFlux

/-! # Real coordinate calculus for the rotating square -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

theorem coord_add (x y u v : ℝ) : coord (x+u) (y+v)=coord x y+coord u v := by
  simp only [coord,Complex.ofReal_add]
  ring

theorem coord_neg (x y : ℝ) : coord (-x) (-y)= -coord x y := by
  simp [coord,add_comm]

theorem coord_sub (x y u v : ℝ) : coord (x-u) (y-v)=coord x y-coord u v := by
  simp only [sub_eq_add_neg,coord_add,coord_neg]

theorem coord_mul (x y u v : ℝ) :
    coord (x*u-y*v) (x*v+y*u)=coord x y*coord u v := by
  apply Complex.ext <;> simp [coord]

theorem coord_scale (m x y : ℝ) : coord (m*x) (m*y)=(m:ℂ)*coord x y := by
  simp only [coord,Complex.ofReal_mul]
  ring

theorem coord_d {x y : ℝ → ℝ} {m u v t : ℝ}
    (a : HasDerivAt x (m*u) t) (b : HasDerivAt y (m*v) t) :
    HasDerivAt (fun t => coord (x t) (y t)) ((m:ℂ)*coord u v) t := by
  rw [←coord_scale]
  exact a.ofReal_comp.add (b.ofReal_comp.mul_const Complex.I)

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.coord_mul
#print axioms ClosedSimilarity.Limits.Selected.Gap.coord_d

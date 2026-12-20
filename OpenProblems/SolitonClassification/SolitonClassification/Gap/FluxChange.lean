import SolitonClassification.Gap.BoundedFlux

/-! # Convert the physical weighted source to a bounded flux per unit of signed angular time. -/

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

theorem change_flux (b : Cubic) {r q x y j : ℝ} (u : 0<r) (v : r*y=j*q) (w : j≠0)
    (s z : ℂ) (e : conj s*s=1) :
    conj (s*z)*s*↑((r*q)^4/r^2:ℝ)*coord (b.re x y) (b.im x y)=
      (y:ℂ)*normalizedFlux b q j r (r*x) (r*y) z := by
  have i : (r:ℂ)≠0 := by exact_mod_cast u.ne'
  have k : (j:ℂ)≠0 := by exact_mod_cast w
  have l : (r:ℂ)*y=(j:ℂ)*q := by exact_mod_cast v
  rw [map_mul,mul_right_comm (conj s),e,one_mul,normalizedFlux,source_at]
  push_cast
  field_simp
  linear_combination -((q:ℂ)^3*conj z*coord (b.re x y) (b.im x y))*l

theorem action_scale (b : Cubic) (k x y u v t : ℝ) :
    action b k x y (t*u) (t*v)=(t:ℂ)*action b k x y u v := by
  rw [action,action,(dFourth_linear ..).1,(dFourth_linear ..).2]
  push_cast
  ring

theorem scaled_potential (b : Cubic) (k : ℝ) {x y : ℝ → ℝ} {u v t m : ℝ}
    (a : HasDerivAt x (m*u) t) (c : HasDerivAt y (m*v) t) :
    HasDerivAt (fun t => potential b k (x t) (y t))
      ((m:ℂ)*action b k (x t) (y t) u v) t := by
  rw [←action_scale]
  exact potential_d a c b k

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.change_flux
#print axioms ClosedSimilarity.Limits.Selected.Gap.scaled_potential

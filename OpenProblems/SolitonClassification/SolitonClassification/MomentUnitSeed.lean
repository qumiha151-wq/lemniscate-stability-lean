import SolitonClassification.MomentStandard
import SolitonClassification.MomentPhysical

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

/-- The center is minus the offset vector. This calculation is valid
for zero angular rate and for either sign of angular rate. -/
structure Placement (m : Marked) where
  d : ℝ
  u : ℝ
  v : ℝ
  pos : 0<d
  scale : d^4=m.dil
  x : m.dil*u-m.rot*v=m.vx
  y : m.dil*v+m.rot*u=m.vy

theorem place (m : Marked) : Nonempty (Placement m) := by
  obtain ⟨d,p,e⟩ := m.scale_exists
  have a := m.positive
  have r : 0<m.dil^2+m.rot^2 := by positivity
  refine ⟨⟨d,(m.dil*m.vx+m.rot*m.vy)/(m.dil^2+m.rot^2),
    (m.dil*m.vy-m.rot*m.vx)/(m.dil^2+m.rot^2),p,e,?_,?_⟩⟩ <;> field_simp <;> ring

namespace Placement
variable {m : Marked} (l : Placement m)

def x0 (s : ℝ) := l.d*(m.curve.x (s/l.d)+l.u)
def y0 (s : ℝ) := l.d*(m.curve.y (s/l.d)+l.v)
def k0 (s : ℝ) := m.curve.k (s/l.d)/l.d

theorem dx : deriv l.x0 = fun s => m.curve.tx (s/l.d) := by
  funext s
  apply HasDerivAt.deriv
  apply ((((m.curve.dx _).comp s ((hasDerivAt_id' s).div_const l.d)).add_const l.u).const_mul
    l.d).congr_deriv
  field_simp [l.pos.ne']

theorem dy : deriv l.y0 = fun s => m.curve.ty (s/l.d) := by
  funext s
  apply HasDerivAt.deriv
  apply ((((m.curve.dy _).comp s ((hasDerivAt_id' s).div_const l.d)).add_const l.v).const_mul
    l.d).congr_deriv
  field_simp [l.pos.ne']

theorem bend (s : ℝ) :
    deriv l.x0 s*deriv (deriv l.y0) s-deriv l.y0 s*deriv (deriv l.x0) s=l.k0 s := by
  rw [l.dx,l.dy]
  have x := ((m.curve.dtx _).comp s ((hasDerivAt_id' s).div_const l.d)).deriv
  have y := ((m.curve.dty _).comp s ((hasDerivAt_id' s).div_const l.d)).deriv
  simp only [Function.comp_def] at x y
  rw [x,y,k0]
  linear_combination (m.curve.k (s/l.d)/l.d)*(m.curve.unit (s/l.d))

theorem ddk (s : ℝ) : deriv (deriv l.k0) s=m.curve.w (s/l.d)/l.d^3 := by
  have x : deriv l.k0=fun s => m.curve.v (s/l.d)/l.d^2 := by
    funext t
    apply HasDerivAt.deriv
    apply (((m.curve.dk _).comp t ((hasDerivAt_id' t).div_const l.d)).div_const l.d).congr_deriv
    ring
  rw [x]
  apply HasDerivAt.deriv
  apply (((m.curve.dv _).comp s ((hasDerivAt_id' s).div_const l.d)).div_const
    (l.d^2)).congr_deriv
  ring

end Placement

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.place
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.dx
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.bend
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.ddk

import Migration.FlowTurnCurve
import Migration.FlowTurnParam

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
namespace Code
variable (u : Code) (a : ℝ)

theorem dX : HasDerivAt (fun t => u.curve (u.coord t)) (u.G (u.coord a)) a := by
  have h := u.pos (u.coord a)
  convert (u.dcurve _).scomp a (u.dc a) using 1 <;> try rfl
  rw [G,smul_smul]
  congr 1
  change _ = (u.H (u.coord a)^3 * (1+u.coord a^2))⁻¹ * _
  field_simp

theorem dW : HasDerivAt (fun t => u.W (u.coord t))
    (‖u.G (u.coord a)‖^2 • (u.v • u.G (u.coord a) - 1)) a := by
  have h := u.pos (u.coord a)
  convert (u.dw _).scomp a (u.dc a) using 1 <;> try rfl
  rw [u.speed,smul_smul]
  congr 1
  change _ = (u.H (u.coord a)^3 * (1+u.coord a^2))⁻¹ * _
  field_simp

def build : Profile where
  X := fun a => u.curve (u.coord a)
  G := fun a => u.G (u.coord a)
  W := fun a => u.W (u.coord a)
  v := u.v
  dx := u.dX
  flux := fun t => u.dual (u.coord t)
  up := fun t => u.up (u.coord t)
  dw := u.dW

theorem height : u.build.h a = u.H (u.coord a) := by
  change (u.W (u.coord a)).im = _
  rw [W,Complex.smul_im,smul_eq_mul,show (T (u.coord a)).im = 1 from rfl,mul_one]

theorem ratio : u.build.z a = u.coord a := by
  change -(u.W (u.coord a)).re / (u.W (u.coord a)).im = _
  rw [W,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,
    show (T (u.coord a)).im = 1 from rfl,show (T (u.coord a)).re = -u.coord a from rfl]
  have g := u.pos (u.coord a)
  field_simp

theorem realized : u.build.code = u := by
  have e : u.build.offset 0 = u.h := by
    rw [Profile.offset,u.height,u.ratio,H,affine,show u.build.v = u.v from rfl,add_sub_cancel_right]
  have v : u.build.code.v = u.v := rfl
  have h : u.build.code.h = u.h := e
  have ext (r s : Code) (a : r.h = s.h) (b : r.v = s.v) : r = s := by
    cases r
    cases s
    simp only at a b
    subst_vars
    rfl
  exact ext _ _ h v
end Code

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Code.build
#print axioms MigrationGeometry.Chart.Turn.Code.realized

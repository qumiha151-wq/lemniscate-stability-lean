import Migration.Carrier.VectorCorrector

/-! # Exact scaled derivatives of the modulated velocity field, with no division by the small parameter -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation

/-- At a single point the velocity field is Z = z + e²f, its spatial
derivative is e(a+eg), the next two are e²b, e²c. The time velocity
of the plane curve is e(V+eW). All entries may depend on e. -/
structure Scale where
  z : ℂ
  a : ℂ
  f : ℂ
  g : ℂ
  b : ℂ
  c : ℂ
  V : ℂ
  W : ℂ

namespace Scale
variable (D : Scale) (e : ℝ)

def value := D.z + (e:ℂ)^2 * D.f
def slope := D.a + (e:ℂ)*D.g
def velocity := (e:ℂ) * (D.V + (e:ℂ)*D.W)

def q := D.slope e / D.value e
def q₁ := D.b / D.value e - (D.q e)^2
def q₂ := D.c / D.value e - 3*(e:ℂ)*(D.q e)*(D.b / D.value e) +
  2*(e:ℂ)*(D.q e)^3

theorem first_scale :
    first (D.value e) ((e:ℂ)*D.slope e) ((e:ℂ)^2*D.b) = (e:ℂ)^2*D.q₁ e := by
  simp only [q₁,q,first,div_eq_mul_inv]
  ring

theorem second_scale :
    second (D.value e) ((e:ℂ)*D.slope e) ((e:ℂ)^2*D.b) ((e:ℂ)^2*D.c) =
      (e:ℂ)^2*D.q₂ e := by
  simp only [q₂,q,second,div_eq_mul_inv]
  ring

theorem quotient_scale :
    (e:ℂ)*D.slope e / D.value e = (e:ℂ)*D.q e := mul_div_assoc _ _ _

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.first_scale
#print axioms MigrationGeometry.Carrier.Modulation.Scale.second_scale

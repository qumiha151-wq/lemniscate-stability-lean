import Migration.Carrier.Macro.OrderReadout

/-! # Read out the solution and its derivative in the original Fourier variables -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ} {D : Law a b d}
  {L K P : ContinuousData a b →L[ℂ] ContinuousData a b}
  {l : a ≤ b}

namespace Inverse
variable (R : Inverse D)

def yc (f : ContinuousData a b) (i : Slot) := raw 2 i (R.sup f)
def zc (f : ContinuousData a b) (i : Slot) := get i (f + R.Ac (R.sup f))
def ym (f : IntegralData a b) (i : Slot) := get i (R.trace f)
def zm (f : IntegralData a b) (i : Slot) := get i (f + R.Am (R.mass f))
def xm (f : IntegralData a b) (i : Slot) := incl a b (R.ym f i)

theorem xm_eq (f : IntegralData a b) (i : Slot) : R.xm f i = raw 2 i (R.mass f) :=
  ((R.integral f).trace i).symm

theorem continuous_equation (f : ContinuousData a b) (i : Slot) :
    Evolves (R.yc f i) (incl a b (R.zc f i)) ∧
    HasSum (fun j => D.matrix i j * R.yc f j) (R.zc f i - get i f) := by
  refine ⟨R.continuous f i,?_⟩
  rw [zc,map_add,add_sub_cancel_left]
  exact R.sup_map.action _ _

theorem integral_equation (f : IntegralData a b) (i : Slot) :
    Evolves (R.ym f i) (R.zm f i) ∧
    HasSum (fun j => incl a b (D.matrix i j * R.ym f j)) (R.zm f i - get i f) := by
  refine ⟨(R.integral f).evolves i,?_⟩
  rw [zm,map_add,add_sub_cancel_left]
  exact R.mass_map.integral_row _ _ (R.integral f).trace _

theorem common (f : ContinuousData a b) (i : Slot) :
    R.ym (R.inc f) i = R.yc f i ∧ R.zm (R.inc f) i = incl a b (R.zc f i) := by
  unfold ym yc zm zc
  rw [R.match_trace,R.drop_map,R.match_mass,spatial_incl R.sup_map R.mass_map R.inc_map,
    ← map_add,R.inc_map.plain]
  exact ⟨rfl,rfl⟩

end Inverse

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Inverse.common
#print axioms MigrationGeometry.Carrier.Macro.Inverse.integral_equation
#print axioms MigrationGeometry.Carrier.Macro.Inverse.continuous_equation

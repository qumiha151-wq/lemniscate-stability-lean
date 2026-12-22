import Migration.Carrier.PhaseLinear.PlaneOperator

/-! # An unnormalized frame and its pointwise inverse need no angle lift -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

namespace Tangent
variable (D : Tangent)

def multiply : Plane where
  fn p z := D.Z.fn p * z
  linear p := ⟨mul_add _,fun r z => by rw [Complex.real_smul,Complex.real_smul,mul_left_comm]⟩
  smooth z := ⟨D.Z.reg.smooth.mul contDiff_const,fun t x => by rw [D.Z.reg.period]⟩

def divide : Plane where
  fn p z := z / D.Z.fn p
  linear p := ⟨fun z w => add_div z w _,fun r z => by
    rw [Complex.real_smul,Complex.real_smul,mul_div_assoc]⟩
  smooth z := ⟨contDiff_iff_contDiffAt.mpr (fun p => Modulation.divC contDiffAt_const
      D.Z.reg.smooth.contDiffAt (D.nonzero p)),fun t x => by rw [D.Z.reg.period]⟩

def frame (k : Rate D.c a b d) : Frame a b d :=
  ⟨D.multiply.mat,D.divide.mat,D.c,k⟩

theorem cancel (k : Rate D.c a b d) (t x : ℝ) (v : Vec) :
    act (D.frame k).R t x (act (D.frame k).S t x v) = v :=
  D.multiply.inverse D.divide t x (fun z => mul_div_cancel₀ z (D.nonzero _)) v

theorem divided (t x : ℝ) (z : ℂ) :
    act D.divide.mat t x (pair z) = pair (z / D.Z.atTime t x) :=
  D.divide.apply t x z

theorem multiplied (t x : ℝ) (z : ℂ) :
    act D.multiply.mat t x (pair z) = pair (D.Z.atTime t x * z) :=
  D.multiply.apply t x z

end Tangent

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.cancel
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.divided
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.multiplied

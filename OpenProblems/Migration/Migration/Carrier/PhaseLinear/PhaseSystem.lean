import Migration.Carrier.PhaseLinear.PhaseCoefficient

/-! # The phase differential as a real two-component system -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

open Modulation

theorem low_linear (z w : ℂ) : IsLinearMap ℝ (fun h => rateD z w h 0) := by
  constructor
  · intro x y
    simp only [rateD,phaseRate,map_zero,zero_div,add_div,map_add]
    ring
  intro r x
  simp only [rateD,phaseRate,map_zero,zero_div,Complex.real_smul,mul_div_assoc,
    map_mul,Complex.conj_ofReal]
  ring

namespace Tangent
variable (D : Tangent)

def principal : Plane where
  fn p := phaseRate (D.Z.fn p)
  linear _ := phase_linear _
  smooth _ := ⟨D.rate_smooth contDiff_const,fun t x => by rw [D.Z.reg.period]⟩

def first : Plane where
  fn p z := rateD (D.Z.fn p) (D.Z.dx.fn p) z 0
  linear _ := low_linear _ _
  smooth z := ⟨D.lower_smooth z,fun t x => by rw [D.Z.reg.period,D.Z.dx.reg.period]⟩

def null : Plane where
  fn _ _ := 0
  linear _ := ⟨fun _ _ => (add_zero _).symm,fun _ _ => (smul_zero _).symm⟩
  smooth _ := ⟨contDiff_const,fun _ _ => rfl⟩

def system : MovingFrame.System := ⟨D.principal.mat,D.first.mat,null.mat⟩

theorem principal_apply (t x : ℝ) (z : ℂ) :
    act D.system.A t x (pair z) = pair (phaseRate (D.Z.atTime t x) z) :=
  D.principal.apply t x z

end Tangent

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.low_linear
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.principal_apply

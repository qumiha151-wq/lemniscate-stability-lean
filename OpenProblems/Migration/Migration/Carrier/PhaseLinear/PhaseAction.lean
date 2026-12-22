import Migration.Carrier.PhaseLinear.TangentFrame

/-! # The spatial action agrees with the first variation of the nonlinear phase law -/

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

open Modulation

theorem action (t x : ℝ) (v h j : ℂ) :
    D.system.action t x (pair v) (pair h) (pair j) =
      pair (rateD (D.Z.atTime t x) (D.Z.dx.atTime t x) h j) := by
  rw [MovingFrame.System.action,D.principal_apply]
  change _ + act D.first.mat t x (pair h) + act null.mat t x (pair v) = _
  rw [D.first.apply,null.apply,← pair_add,← pair_add]
  change pair (phaseRate _ j + rateD (D.Z.atTime t x) (D.Z.dx.atTime t x) h 0 + 0) = _
  congr 1
  simp [rateD,phaseRate,sub_eq_add_neg]

theorem Fits.action {D : Tangent} (g : D.Fits Y a b) (s : t ∈ Icc a b) (x : ℝ)
    (v h j : ℂ) : D.system.action t x (pair v) (pair h) (pair j) =
      pair (rateD (da Y t x) (da (da Y) t x) h j) := by
  rw [D.action,g t s,g.deriv s x]

theorem Fits.linearized {D : Tangent} (g : D.Fits Y a b) (s : t ∈ Icc a b)
    (x : ℝ) (v h j w : ℂ) :
    pair w - D.system.action t x (pair v) (pair h) (pair j) =
      pair (linearPhase (da Y t x) (da (da Y) t x) h j w) := by
  rw [g.action s,← pair_sub]
  rfl

end Tangent

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.action
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.Fits.linearized

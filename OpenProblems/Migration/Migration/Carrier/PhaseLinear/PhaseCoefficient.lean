import Migration.Carrier.PhaseLinear.PhaseDirections

/-! # Smoothness of both differential coefficients of the phase equation -/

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

theorem rat_smooth {f g : ℝ × ℝ → ℂ} (u : ContDiff ℝ ∞ f)
    (v : ContDiff ℝ ∞ g) (k : ∀ p, g p ≠ 0) :
    ContDiff ℝ ∞ (fun p => f p / g p) :=
  contDiff_iff_contDiffAt.mpr fun p => divC u.contDiffAt v.contDiffAt (k p)

theorem bar_smooth {f : ℝ × ℝ → ℂ} (u : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p => conj (f p)) :=
  Complex.conjCLE.contDiff.comp u

namespace Tangent
variable (D : Tangent)

theorem rate_smooth {f : ℝ × ℝ → ℂ} (u : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p => phaseRate (D.Z.fn p) (f p)) := by
  apply rat_smooth (bar_smooth u) (D.Z.reg.smooth.mul ((bar_smooth D.Z.reg.smooth).pow 3))
  intro p
  exact mul_ne_zero (D.nonzero p) (pow_ne_zero 3 (by simpa using D.nonzero p))

theorem lower_smooth (z : ℂ) :
    ContDiff ℝ ∞ (fun p => rateD (D.Z.fn p) (D.Z.dx.fn p) z 0) := by
  have h := rat_smooth (contDiff_const (c:=z)) D.Z.reg.smooth D.nonzero
  exact (D.rate_smooth contDiff_const).sub ((D.rate_smooth D.Z.dx.reg.smooth).mul
    (h.add (contDiff_const.mul (bar_smooth h))))

end Tangent

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.rate_smooth
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.lower_smooth

import Migration.Carrier.Evolution.CompactKernel
import Migration.Carrier.Frequency.RapidModes

/-! # Spatial differentiation of smooth periodic families with arbitrary parameter space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}
  {F : P × ℝ → ℂ}

def slice (F : P × ℝ → ℂ) (p : P) (x : ℝ) := F (p,x)
def spaceD (F : P × ℝ → ℂ) (z : P × ℝ) := fderiv ℝ F z (0,1)

structure SmoothFamily (F : P × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ F
  period : ∀ p x, F (p,x+2*π) = F (p,x)

namespace SmoothFamily
variable (h : SmoothFamily F)
include h

theorem cyc (p : P) : Cyclic (slice F p) := h.period p

theorem smooth_slice (p : P) : ContDiff ℝ ∞ (slice F p) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem space (p : P) (x : ℝ) :
    HasDerivAt (slice F p) (slice (spaceD F) p x) x := by
  have y := (hasDerivAt_const x p).prodMk (hasDerivAt_id' x)
  exact ((contDiff_infty_iff_fderiv.mp h.smooth).1 (p,x)).hasFDerivAt.comp_hasDerivAt x y

theorem next : SmoothFamily (spaceD F) := by
  refine ⟨(contDiff_infty_iff_fderiv.mp h.smooth).2.clm_apply contDiff_const,fun p x => ?_⟩
  have y := cyclic_zero.mp ((cyclic_zero.mpr (h.cyc p)).derivative (h.space p))
  exact y x

end SmoothFamily

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.SmoothFamily.space
#print axioms MigrationGeometry.Carrier.Evolution.SmoothFamily.next

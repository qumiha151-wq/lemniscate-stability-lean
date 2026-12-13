import LengthGrowth.ActualFlow.PureLabels
import LengthGrowth.ActualFlow.PureSpace

/-! The change of labels removes the tangential component before
returning to physical time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}
open scoped ContDiff

variable {Z : ℝ → ℝ → ℝ}

namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem pureX_time (hz : OdeTrace (labelRate l W) Z) (ht : 0 ≤ t) (u : ℝ) :
    HasDerivAt (fun r => physX l W r (pureZ Z r u))
      (elasticTerm (physSpeed l t) (physK W t) (pureZ Z t u) *
        Real.sin (physTheta l W t (pureZ Z t u))) t := by
  rw [h.phys_force ht]
  apply ((loopScale_deriv ht).mul
    ((h.carriedX hz (loopClock_ge ht) u).comp t (loopClock_deriv ht))).congr_deriv
  simp only [Function.comp_apply,physTheta,pureZ]
  have hp := loopScale_pos t
  field_simp
  ring

theorem pureY_time (hz : OdeTrace (labelRate l W) Z) (ht : 0 ≤ t) (u : ℝ) :
    HasDerivAt (fun r => physY l W r (pureZ Z r u))
      (-elasticTerm (physSpeed l t) (physK W t) (pureZ Z t u) *
        Real.cos (physTheta l W t (pureZ Z t u))) t := by
  rw [h.phys_force ht]
  apply ((loopScale_deriv ht).mul
    ((h.carriedY hz (loopClock_ge ht) u).comp t (loopClock_deriv ht))).congr_deriv
  simp only [Function.comp_apply,physTheta,pureZ]
  have hp := loopScale_pos t
  field_simp
  ring

theorem pure_flow (hz : OdeTrace (labelRate l W) Z) (hl : Labels (pureZ Z)) :
    FreeLoop (relabel (physX l W) (pureZ Z)) (relabel (physY l W) (pureZ Z))
      (relabel (physTheta l W) (pureZ Z)) (relabel (physK W) (pureZ Z))
      (relFirst (physSpeed l) (physK W) (pureZ Z))
      (relSecond (physSpeed l) (physK W) (pureZ Z)) (relSpeed (physSpeed l) (pureZ Z)) :=
  h.physical.to_pure hl fun _ ht u => ⟨h.pureX_time hz ht u,h.pureY_time hz ht u⟩

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.pure_flow

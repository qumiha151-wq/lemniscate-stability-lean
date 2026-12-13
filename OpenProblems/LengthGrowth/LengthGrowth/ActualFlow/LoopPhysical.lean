import LengthGrowth.ActualFlow.LoopTime
import LengthGrowth.ActualFlow.LoopClock

/-! Undo the dilation and the change of time. The tangential field is
kept explicit so that the normal law can be checked before any relabeling. -/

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

def physX (l : ℝ → ℝ) (W : LoopData) (t z : ℝ) := loopScale t * loopX l W (loopClock t) z
def physY (l : ℝ → ℝ) (W : LoopData) (t z : ℝ) := loopScale t * loopY l W (loopClock t) z
def physTheta (l : ℝ → ℝ) (W : LoopData) (t : ℝ) := loopTheta l W (loopClock t)
def physK (W : LoopData) (t z : ℝ) := (loopScale t)⁻¹ * loopK W (loopClock t) z
def physSpeed (l : ℝ → ℝ) (t : ℝ) := loopScale t * l (loopClock t)
def physA (l : ℝ → ℝ) (W : LoopData) (t z : ℝ) :=
  (loopScale t)⁻¹^3 * loopA l W (loopClock t) z

def elasticTerm (v : ℝ) (k : ℝ → ℝ) (z : ℝ) :=
  v⁻¹^2 * iteratedDeriv 2 k z + (k z)^3/2

theorem loopClock_pos (ht : 0 ≤ t) : 0 < loopClock t := zero_lt_one.trans_le (loopClock_ge ht)

namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem phys_force (ht : 0 ≤ t) (z : ℝ) :
    elasticTerm (physSpeed l t) (physK W t) z =
      (loopScale t)⁻¹^3 * loopF l W (loopClock t) z := by
  unfold elasticTerm physSpeed physK
  rw [iteratedDeriv_const_mul_field,h.loop_force (loopClock_pos ht),mul_inv_rev]
  ring

theorem physX_time (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (fun r => physX l W r z)
      (elasticTerm (physSpeed l t) (physK W t) z * Real.sin (physTheta l W t z) +
       physA l W t z * Real.cos (physTheta l W t z)) t := by
  rw [h.phys_force ht]
  apply ((loopScale_deriv ht).mul
    ((h.loopX_time (loopClock_pos ht) z).comp t (loopClock_deriv ht))).congr_deriv
  simp only [Function.comp_apply,loopDX,physA,physTheta]
  have hp := loopScale_pos t
  field_simp
  ring

theorem physY_time (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (fun r => physY l W r z)
      (-elasticTerm (physSpeed l t) (physK W t) z * Real.cos (physTheta l W t z) +
       physA l W t z * Real.sin (physTheta l W t z)) t := by
  rw [h.phys_force ht]
  apply ((loopScale_deriv ht).mul
    ((h.loopY_time (loopClock_pos ht) z).comp t (loopClock_deriv ht))).congr_deriv
  simp only [Function.comp_apply,loopDY,physA,physTheta]
  have hp := loopScale_pos t
  field_simp
  ring

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.phys_force
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.physX_time
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.physY_time

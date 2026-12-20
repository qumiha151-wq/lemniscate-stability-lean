import SolitonClassification.Sheets.HalfParity

/-! # The odd longitudinal response reduces to one oscillator derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
def stretch (θ : ℝ) (z : Frame) (t : ℝ) := atPhase (fast z.1.1.1 z.1.1.2) (probeAt θ t)

def speedCorrection (θ : ℝ) (z : Frame) (t : ℝ) :=
  widthTime/√z.1.2*(readV θ t*azimuth θ z t-
    readCos θ t*(depth θ z t/2+stretch θ z t)/z.1.2)

def factor (z : Frame) := 2*z.1.1.2/(3*z.1.2*√z.1.2)

theorem stretch_gap (θ : ℝ) (z : Frame) (t : ℝ) :
    stretch θ z t-stretch (θ+span) z t=z.1.1.2*(readU θ t*readCos θ t) := by
  have h (u) : stretch u z t=1/2*readU u t*load z u t := by
    simp only [stretch,fast,L,at_scale,at_mul,at_add,readU,readV,readCos,load,mul_assoc]
  rw [h,h]
  simp only [load,shift_V,shift_C,shift_U]
  ring

theorem speed_gap {θ : ℝ} (k : Zero θ) {z : Frame} (i : 0<z.1.2) (t : ℝ) :
    speedCorrection θ z t-speedCorrection (θ+span) z t=
      factor z*widthTime*(readU θ t*(readV θ t^2-readCos θ t^2)-widthTime*t*readV θ t) := by
  rw [speedCorrection,speedCorrection,shift_C,shift_V,factor]
  rw [show depth θ z t=_ from (sub_eq_iff_eq_add.mp (depth_gap k i t)),
    show azimuth θ z t=_ from (eq_sub_of_add_eq (azimuth_sum k i t)),
    show stretch θ z t=_ from (sub_eq_iff_eq_add.mp (stretch_gap θ z t))]
  ring
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.speed_gap

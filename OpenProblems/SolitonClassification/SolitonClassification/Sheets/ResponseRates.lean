import SolitonClassification.Sheets.ReferenceArc

/-! # Stress and angular components of the zero-duration displacement -/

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
def depth (θ : ℝ) (z : Frame) (t : ℝ) := (modelWave θ z t).1.2
def azimuth (θ : ℝ) (z : Frame) (t : ℝ) := (modelWave θ z t).2
def load (z : Frame) (θ t : ℝ) := z.1.1.1*readV θ t+z.1.1.2*readCos θ t

theorem depth_d (θ : ℝ) {z : Frame} (i : 0<z.1.2) (t : ℝ) :
    HasDerivAt (depth θ z) (-widthTime*readV θ t*load z θ t) t := by
  have d : HasDerivAt (depth θ z) (markedField θ 0 z t).1.2 t := (modelWave_d θ i t).fst.snd
  apply d.congr_deriv
  simp only [markedField,instantaneous,sample,W,L,at_mul,at_add,at_scale,readV,load,
    readCos,zero_mul,add_zero]
  field_simp

theorem azimuth_d (θ : ℝ) {z : Frame} (i : 0<z.1.2) (t : ℝ) :
    HasDerivAt (azimuth θ z) (-widthTime/z.1.2*readCos θ t*load z θ t) t := by
  have d : HasDerivAt (azimuth θ z) (markedField θ 0 z t).2 t := (modelWave_d θ i t).snd
  apply d.congr_deriv
  simp only [markedField,instantaneous,B₂,R,L,at_mul,at_add,at_scale,readV,load,
    readCos,zero_mul,add_zero]
  ring

theorem product_d (θ t : ℝ) :
    HasDerivAt (fun s => readU θ s*readCos θ s) (widthTime*(3*(readCos θ t*readV θ t))) t := by
  simpa only [at_mul,at_scale] using! wave_d _ _ Uu_d θ t

theorem moment_d (θ t : ℝ) :
    HasDerivAt (fun s => readU θ s*readV θ s) (widthTime*(1-3*readCos θ t^2)) t := by
  simpa only [at_mul,at_scale,at_sub,at_pow,G] using! wave_d _ _ G_d θ t
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.depth_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.azimuth_d

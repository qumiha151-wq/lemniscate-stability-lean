import SolitonClassification.Sheets.SpeedDerivative

/-! # Uniform limits of scaled speed readings at moving parameters -/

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
theorem read_cos_c (θ : ℝ) : Continuous (readCos θ) :=
  (at_c _).comp ((continuous_const.mul continuous_id').add continuous_const)

theorem read_v_c (θ : ℝ) : Continuous (readV θ) :=
  (at_c _).comp ((continuous_const.mul continuous_id').add continuous_const)

theorem read_u_c (θ : ℝ) : Continuous (readU θ) :=
  (at_c _).comp ((continuous_const.mul continuous_id').add continuous_const)

theorem stretch_eq (θ : ℝ) (z : Frame) (t : ℝ) :
    stretch θ z t=1/2*readU θ t*load z θ t := by
  simp only [stretch,fast,L,at_scale,at_mul,at_add,readU,readV,readCos,load,mul_assoc]

theorem stretch_c (θ : ℝ) : Continuous (fun x : Frame × ℝ => stretch θ x.1 x.2) := by
  simp_rw [stretch_eq,load]
  have a := read_cos_c θ
  have b := read_v_c θ
  have d := read_u_c θ
  fun_prop

theorem normalize_info (z : Frame) (θ t : ℝ) :
    info z θ t 0 z=(z.1.2,0,0,readCos θ t,readV θ t) := by simp [info]
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.stretch_c

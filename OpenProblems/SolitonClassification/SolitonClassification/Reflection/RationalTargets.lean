import SolitonClassification.Reflection.OddApproximation

/-! # Realizing the odd-denominator targets at a prescribed negative level -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def rationalLevel (d : ℝ) (j : ℕ) := -(j:ℝ)^2/copies d j

variable {d : ℝ} (h : d<0)
include h

theorem rational_error (j : ℕ) :
    ‖rationalLevel d j-d‖≤(-d)/(copies d j:ℝ) := by
  have u : 0< (copies d j:ℝ) := by exact_mod_cast copies_pos d j
  have e : rationalLevel d j-d=
      ((copies d j:ℝ)-(j:ℝ)^2/(-d))*((-d)/(copies d j:ℝ)) := by
    rw [rationalLevel]
    field_simp [h.ne];ring
  rw [e,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos (neg_pos.mpr h) u)]
  exact mul_le_of_le_one_left (div_pos (neg_pos.mpr h) u).le (nearest h j)

theorem rational_limit : Tendsto (rationalLevel d) atTop (𝓝 d) := by
  have v := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (copies_large h)
  have u := tendsto_const_nhds (x:=-d) |>.div_atTop v
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (rational_error h) u)

def rationalData {d : ℝ} (h : d<0) : Data ℝ where
  toFun := ENat.recTopCoe d (rationalLevel d)
  continuous_toFun := continuous_index (by
    simpa only [ENat.recTopCoe_natCast,ENat.recTopCoe_top] using! rational_limit h)

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.rational_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.rationalData

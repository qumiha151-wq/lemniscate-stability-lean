import SolitonClassification.Sheets.TravelTranslation
import SolitonClassification.Sheets.RisingCell

/-! # Fractional wave labels have unique interior preimages -/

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

def label (a : ℝ) := 1/2+2*travel a/(cycle*γ)

theorem advance_positive : 0<cycle*γ := mul_pos cycle_pos γ_pos

theorem label_c : Continuous label :=
  continuous_const.add ((continuous_const.mul travel_c).div_const _)

theorem label_strict : StrictMono label := by
  intro x y i
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (travel_strict i) (by norm_num)) advance_positive) _

theorem label_range : label (-crest)=0 ∧ label crest=1 := by
  have h := γ_pos
  have k := cycle_pos
  simp only [label,travel_odd,travel_edge]
  constructor <;> field_simp <;> ring

theorem label_eq (a r : ℝ) :
    label a=r ↔ 2*travel a=(r-1/2)*(cycle*γ) := by
  rw [label,←eq_sub_iff_add_eq',div_eq_iff advance_positive.ne']

theorem label_half (a : ℝ) : label a=1/2 ↔ a=0 := by
  have e : label 0=1/2 := by simp [label]
  exact e ▸ show label a=label 0 ↔ a=0 from label_strict.injective.eq_iff

theorem label_exists {r : ℝ} (i : r∈Ioo (0:ℝ) 1) :
    ∃! a : ℝ, a∈Ioo (-crest) crest ∧ label a=r := by
  have l := crest_positive
  obtain ⟨a,h,e⟩ := intermediate_value_Ioo (a:=-crest) (b:=crest) (by linarith)
    label_c.continuousOn (show r∈Ioo (label (-crest)) (label crest) by
      rw [label_range.1,label_range.2];exact i)
  exact ⟨a,⟨h,e⟩,fun y h => label_strict.injective (h.2.trans e.symm)⟩

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.label_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.label_exists

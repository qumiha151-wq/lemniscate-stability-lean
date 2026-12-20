import SolitonClassification.Sheets.CellMatching

/-! # The unique leading crossing and the unique exceptional fraction -/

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

theorem unique_match {r : ℝ} (i : r∈Ioo (0:ℝ) 1) :
    ∃! p : ℝ × ℝ, p.1∈Icc (-crest) crest ∧ Matches r p.1 p.2 := by
  obtain ⟨a,⟨ha,e⟩,_⟩ := label_exists i
  have j := Ioo_subset_Icc_self ha
  refine ⟨(a,-a-span),⟨j,(match_in_cell j i _).mpr ⟨e,rfl⟩⟩,?_⟩
  rintro ⟨x,y⟩ ⟨h,v⟩
  obtain ⟨u,z⟩ := (match_in_cell h i _).mp v
  have f : x=a := label_strict.injective (u.trans e.symm)
  exact Prod.ext f (by simpa only [f] using z)

theorem Matches.geometry {a b r : ℝ} (v : Matches r a b)
    (h : a∈Icc (-crest) crest) (i : r∈Ioo (0:ℝ) 1) :
    a∈Ioo (-crest) crest ∧ 0<V a ∧ V b= -V a ∧
      (M a=0 ↔ r=1/2) ∧ (M a^2*V b-M b^2*V a=0 ↔ r=1/2) := by
  obtain ⟨e,rfl⟩ := (match_in_cell h i b).mp v
  have k : a∈Ioo (-crest) crest := by
    rw [mem_Ioo,←label_strict.lt_iff_lt,←label_strict.lt_iff_lt (a:=a),
      label_range.1,label_range.2,e]
    exact i
  have t := rising k
  have u : M a=0 ↔ r=1/2 := by rw [zero_rise h,←label_half,e]
  refine ⟨k,t,(opposite_wave a).2,u,?_⟩
  rw [(opposite_wave a).1,(opposite_wave a).2,←u,
    show M a^2 * -V a-M a^2*V a= -2*M a^2*V a by ring]
  simp [t.ne']

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.unique_match
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Matches.geometry

import SolitonClassification.Reflection.InteriorGrid

/-! # No interval of constant limiting angle, including the minimum -/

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

namespace Axes

theorem varies {l a u : ℝ} (i : a∈Ioo l u) (h : Ioo l u⊆Ioo (0:ℝ) 1) :
    ∃ x∈Ioo l u, ∃ y∈Ioo l u, angle x<angle y := by
  obtain ⟨x,v,w⟩ := exists_between i.1
  obtain ⟨y,r,s⟩ := exists_between i.2
  have f : x∈Ioo l u := ⟨v,w.trans i.2⟩
  have g : y∈Ioo l u := ⟨i.1.trans r,s⟩
  by_contra! k
  have b := same_level (h i) (h f) (le_antisymm (k x f a i) (k a i x f)) w.ne'
  have c := same_level (h i) (h g) (le_antisymm (k y g a i) (k a i y g)) r.ne
  apply (w.trans r).ne
  apply ellipse_injective (h f) (h g)
  linarith only [mul_left_cancel₀ slope_pos.ne' (b.trans c.symm)]

variable {a t : ℝ} {g A : Heights} {Z : Pieces} {N : ℕ}
theorem value_limit (h : Turning g Z A N t) :
    Tendsto (fun j : ℕ => A t j) atTop (𝓝 (angle t)) := by
  rw [←h.limit]
  exact ((A t).continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top

theorem rotated (h : Turning g Z A N t) {j : ℕ} (k : N≤j) (y : 0<j) :
    rotation (slice (Z t) j)=π*(1+A t j/(j:ℝ)^2) := by
  rw [h.formula j k]
  change _=π*(1+((j:ℝ)^2*(rotation (slice (Z t) j)/π-1))/(j:ℝ)^2)
  field_simp
  ring

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.varies
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.rotated

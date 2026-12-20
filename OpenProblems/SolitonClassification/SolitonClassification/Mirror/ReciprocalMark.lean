import SolitonClassification.Mirror.SeveralQuarters

/-! # One scalar axis equation for the high mark and the reciprocal low mark -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def Axis (a : ℝ) := 0<a ∧ a≠1 ∧ Q (ellipseVariable a)=0

theorem reciprocal {a : ℝ} (i : 0<a) : ellipseVariable a⁻¹=ellipseVariable a := by
  rw [ellipseVariable,ellipseVariable]
  field_simp
  ring

theorem high : Axis target := ⟨target_bounds.1,target_bounds.2.ne,target_eq⟩

theorem Axis.swap {a : ℝ} (h : Axis a) : Axis a⁻¹ := by
  refine ⟨inv_pos.mpr h.1,?_,?_⟩
  · simpa using h.2.1
  rw [reciprocal h.1];exact h.2.2

theorem low : Axis target⁻¹ := high.swap

theorem axes {a : ℝ} : Axis a ↔ a=target ∨ a=target⁻¹ := by
  refine ⟨fun h => ?_,?_⟩
  · rcases lt_or_gt_of_ne h.2.1 with q|q
    · exact .inl (selected.unique ⟨⟨h.1,q⟩,h.2.2⟩ ⟨target_bounds,target_eq⟩)
    have e : a⁻¹=target := selected.unique
      ⟨⟨h.swap.1,inv_lt_one_of_one_lt₀ q⟩,h.swap.2.2⟩ ⟨target_bounds,target_eq⟩
    exact .inr (inv_eq_iff_eq_inv.mp e)
  rintro (rfl|rfl)
  · exact high
  exact low

theorem Axis.distinct {a : ℝ} (h : Axis a) : a⁻¹≠a := by
  intro f
  have y : a^2=1 := by simpa only [f,←sq] using inv_mul_cancel₀ h.1.ne'
  exact h.2.1 ((sq_eq_sq₀ h.1.le zero_le_one).mp (by rw [y,one_pow]))

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.axes
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Axis.distinct

import SolitonClassification.Reflection.PhaseCrossings

/-! # Exactly twice the phase count per support return -/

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

namespace Journey
variable (p : Journey)

open Phased

theorem counts {Z : Set ℝ} (i : crossings p.k ⊆ Z) (j : Z ⊆ {x|p.k x=0}) (n : ℕ) (s : ℝ) :
    (Ico s (s+n*p.length) ∩ Z).Finite ∧ (Ico s (s+n*p.length) ∩ Z).ncard=2*p.j*n := by
  have l := p.length_pos
  have m : StrictMono p.index := fun _ _ h => div_lt_div_of_pos_right
    (add_lt_add_left (p.phaseAt_mono h) _) (div_pos cycle_pos two_pos)
  have a : Continuous p.index := (p.phaseAt_c.add_const _).div_const _
  exact count_integral_advance (le_add_of_nonneg_right (by positivity)) a.continuousOn
    (m.strictMonoOn _) (fun x _ => p.index_zeros i j x) _ (p.index_drift s n)

theorem regular_crossings (n : ℕ) (s : ℝ) :
    (Ico s (s+n*p.length) ∩ crossings p.k).ncard=2*p.j*n :=
  (p.counts Subset.rfl (fun _ h => h.1) n s).2

theorem k_pos : 0<p.k 0 := by
  rw [k,Function.comp_apply,curvature,U0,U,at_scale,at_m,p.parameter_zero,p.phase_eq,
    mul_zero,zero_add,crest_data.1,mul_one]
  exact mul_pos (p.amp_pos _) (by positivity)

theorem k_varies : ¬∃ c, ∀ s, p.k s=c := by
  rintro ⟨c,h⟩
  have j := (p.zero_iff (p.clock (-crest/phase p.j))).mpr (by
    rw [phaseAt,parameter,p.clock.symm_apply_apply,mul_div_cancel₀ _ p.phase_pos.ne',
      neg_add_cancel]
    exact (M_zero_iff _).mpr ⟨0,by simp⟩)
  rw [h] at j
  exact p.k_pos.ne' ((h _).trans j)

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.counts
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.regular_crossings
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.k_varies

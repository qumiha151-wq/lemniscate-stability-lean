import SolitonClassification.Limits.PhaseIntegers

/-! # There are precisely two simple inflections per fast cycle from any starting point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem counts {Z : Set ℝ} (i : crossings r.k ⊆ Z) (j : Z ⊆ {x|r.k x=0}) (n : ℕ) (s : ℝ) :
    (Ico s (s+n*r.length) ∩ Z).Finite ∧ (Ico s (s+n*r.length) ∩ Z).ncard=2*n := by
  have l := r.length_pos
  have m : StrictMono r.index := fun _ _ h => div_lt_div_of_pos_right
    (add_lt_add_left (r.phaseAt.strictMono h) _) (div_pos cycle_pos two_pos)
  have a : Continuous r.index := (r.phaseAt.continuous.add_const _).div_const _
  exact count_integral_advance (le_add_of_nonneg_right (by positivity)) a.continuousOn
    (m.strictMonoOn _) (fun x _ => r.index_zeros i j x) _ (r.index_drift s n)

theorem regular_crossings (n : ℕ) (s : ℝ) :
    (Ico s (s+n*r.length) ∩ crossings r.k).ncard=2*n :=
  (r.counts Subset.rfl (fun _ h => h.1) n s).2

theorem k_pos : 0<r.k 0 := by
  rw [k,Function.comp_apply,r.phase_zero,curvature,zero_add,crest_data.1,mul_one]
  exact div_pos (mul_pos (by positivity) r.pos) (r.up _)

theorem k_varies : ¬∃ c, ∀ s, r.k s=c := by
  rintro ⟨c,h⟩
  have j := (r.zero_iff (r.clock (-crest))).mpr (by
    rw [phaseAt,r.clock.symm_apply_apply,neg_add_cancel]
    exact (M_zero_iff _).mpr ⟨0,by simp⟩)
  rw [h] at j
  exact r.k_pos.ne' ((h _).trans j)

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.regular_crossings
#print axioms ClosedSimilarity.Limits.Branch.ArcData.k_varies

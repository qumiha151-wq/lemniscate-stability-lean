import SolitonClassification.Limits.CyclicSpread

/-! # Normalize a pair by the largest difference in its common period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem normalize_peak {f g : ℝ → State} {s : ℝ} (p : 0<s)
    (a : Continuous f) (b : Continuous g) (u : Function.Periodic f s)
    (v : Function.Periodic g s) (w : f≠g) :
    ∃ c : ℝ, 0<c ∧ (∀ x, ‖c • (f x-g x)‖≤1) ∧
      ∃ t∈Icc 0 s, ‖c • (f t-g t)‖=1 := by
  have m : Function.Periodic (fun t => ‖f t-g t‖) s :=
    fun t => by simp only [u t,v t]
  obtain ⟨y,i⟩ := Pitch.peak (a.sub b).norm m p
  obtain ⟨z,j⟩ := Function.ne_iff.mp w
  have k := (norm_sub_pos_iff.mpr j).trans_le (i z)
  simp only [Pi.sub_apply] at k i
  obtain ⟨t,l,r⟩ := m.exists_mem_Ico p y 0
  rw [zero_add] at l
  refine ⟨‖f y-g y‖⁻¹,inv_pos.mpr k,fun x => ?_,t,Ico_subset_Icc_self l,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr k).le,inv_mul_le_iff₀ k,mul_one]
    exact i x
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr k).le,←r,inv_mul_cancel₀ k.ne']

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.normalize_peak

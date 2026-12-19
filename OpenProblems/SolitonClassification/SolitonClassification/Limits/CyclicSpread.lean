import SolitonClassification.Limits.GapEquation

/-! # Cyclic differences have a definite oscillation after normalization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem separated {g : ℕ → State} {k : ℕ} (i : 0<k)
    (m : ∑ j ∈ Finset.range k, g j=0) {x : State} (v : ‖x‖=1) :
    ∃ j∈Finset.range k, 1≤‖x-g j‖ := by
  by_contra! f
  have h := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr i.ne') f
  have b := (norm_sum_le _ _).trans_lt h
  rw [Finset.sum_sub_distrib,m,sub_zero,Finset.sum_const,Finset.card_range,
    ←Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast,v,mul_one,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at b
  exact b.false

theorem cyclic_separation {f : ℝ → State} {s c : ℝ} {k : ℕ}
    (p : 0<s) (i : 0<k) (b : Function.Periodic f (k*s))
    {x : State} (v : ‖x‖=1) :
    ∃ t∈Icc 0 (k*s), 1≤‖x-c • (f (t+s)-f t)‖ := by
  have m : ∑ j ∈ Finset.range k, c • (f (j*s+s)-f (j*s))=0 := by
    have j := Finset.sum_range_sub (fun n : ℕ => f (n*s)) k
    rw [←Finset.smul_sum]
    have d : f (k*s)=f 0 := by simpa only [zero_add] using b 0
    simp only [Nat.cast_succ,add_mul,one_mul,Nat.cast_zero,zero_mul,d,sub_self] at j
    rw [j,smul_zero]
  obtain ⟨j,h,g⟩ := separated i m v
  have w : (j:ℝ)≤k := by exact_mod_cast (Finset.mem_range.mp h).le
  exact ⟨j*s,⟨by positivity,by gcongr⟩,g⟩

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.cyclic_separation

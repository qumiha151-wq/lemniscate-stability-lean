import SolitonClassification.Limits.StressArgument

/-! # A real lift cannot change its winding while it avoids the antipode -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem spin_pi : spin π= -1 := by rw [spin_eq];simp
theorem spin_minus_pi : spin (-π)= -1 := by rw [spin_eq];simp

theorem spin_full (q : ℕ) : spin (q*(2*π))=1 := by
  rw [spin,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_mul,
    Complex.ofReal_ofNat,mul_assoc]
  exact Complex.exp_nat_mul_two_pi_mul_I q

theorem spin_eq_one_near {x : ℝ} (i : -(2*π)<x) (j : x<2*π)
    (u : spin x=1) : x=0 := by
  have e : cos x=1 := by
    have m := congrArg Complex.re u
    rw [spin_eq,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,Complex.one_re] at m
    linarith
  obtain ⟨n,h⟩ := (Real.cos_eq_one_iff _).mp e
  have b : (n:ℝ)<1 := lt_of_mul_lt_mul_right
    (by rw [h,one_mul];exact j : (n:ℝ)*(2*π)<1*(2*π)) (by positivity)
  have a : (-1:ℝ)<n := lt_of_mul_lt_mul_right
    (by rw [h,neg_one_mul];exact i : (-1:ℝ)*(2*π)<n*(2*π)) (by positivity)
  have r : n=0 := by
    have m : -1<n := by exact_mod_cast a
    have k : n<1 := by exact_mod_cast b
    omega
  rw [←h,r,Int.cast_zero,zero_mul]

theorem no_wrap {f : ℝ → ℝ} (c : Continuous f) (z : f 0=0)
    (h : ∀ t∈Icc (0:ℝ) 1, spin (f t)≠ -1) (e : spin (f 1)=1) : f 1=0 := by
  have v := pi_pos
  apply spin_eq_one_near _ _ e
  · by_contra! i
    obtain ⟨x,j,m⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
      (show -π∈Icc (f 1) (f 0) from ⟨by linarith,by linarith⟩)
    exact h x j (by rw [m,spin_minus_pi])
  by_contra! i
  obtain ⟨x,j,m⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show π∈Icc (f 0) (f 1) from ⟨by linarith,by linarith⟩)
  exact h x j (by rw [m,spin_pi])

theorem spin_sub (x y : ℝ) : spin (x-y)*spin y=spin x := by
  rw [←spin_add,sub_add_cancel]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.no_wrap
#print axioms ClosedSimilarity.Limits.spin_full

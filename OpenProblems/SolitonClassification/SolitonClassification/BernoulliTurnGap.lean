import SolitonClassification.BernoulliReverseLeaf

noncomputable section
open Set MeasureTheory Real
namespace ClosedSimilarity.PeriodicSupportProfile

/-- A zero of curvature makes the estimate strict at the energy threshold. -/
theorem strict_six_pi {a b L l : ℝ} (z : PeriodicSupportProfile a b L)
    (hL : 0 < L) (kl : z.k l = 0)
    (energy : L * (∫ s in (0:ℝ)..L, z.k s ^ 2) ≤ 36 * π ^ 2) :
    (∫ s in l..l+L, |z.k s|) < 6 * π := by
  have endp : l < l+L := by linarith
  have f := z.continuous_k.abs.const_mul (12*π*L)
  have g : Continuous (fun s => L^2*z.k s^2+36*π^2) :=
    ((z.continuous_k.pow 2).const_mul _).add continuous_const
  have le (s : ℝ) (_ : s ∈ Ioc l (l+L)) : 12*π*L*|z.k s| ≤ L^2*z.k s^2+36*π^2 := by
    have h := sq_nonneg (L*|z.k s|-6*π)
    rw [sub_sq,mul_pow,sq_abs] at h
    linarith only [h]
  have strict : 12*π*L*|z.k l| < L^2*z.k l^2+36*π^2 := by
    rw [kl,abs_zero,mul_zero]
    positivity
  have comp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    endp f.continuousOn g.continuousOn le ⟨l,left_mem_Icc.mpr endp.le,strict⟩
  have per : Function.Periodic (fun x => z.k x ^ 2) L := fun s => by simp only [z.periodic_k s]
  have shift := per.intervalIntegral_add_eq l 0
  rw [zero_add] at shift
  have hI : IntervalIntegrable (fun s => L^2*z.k s^2) volume l (l+L) :=
    ((z.continuous_k.pow 2).const_mul _).intervalIntegrable ..
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hI intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    smul_eq_mul,shift] at comp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 12*π*L by positivity)
  linarith only [comp,mul_le_mul_of_nonneg_left energy hL.le]

theorem leaf_turn_short {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (hL : 0 < L) (lr : l < r) (rL : r ≤ l+L)
    (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (energy : L * (∫ s in (0:ℝ)..L, z.k s ^ 2) ≤ 36 * π ^ 2) :
    (∫ s in l..r,z.k s) < 3 * π := by
  have sym (s : ℝ) : z.k (2*l-s) = -z.k s := (z.centered_inflection_reflection l kl pl ql s).1
  have zero : (∫ s in l-L/2..l+L/2,z.k s) = 0 := by
    have h : (∫ s in l-L/2..l+L/2,z.k s) = -(∫ s in l-L/2..l+L/2,z.k s) := by
      calc
        _ = ∫ s in l-L/2..l+L/2,z.k (2*l-s) := by
          rw [intervalIntegral.integral_comp_sub_left,show 2*l-(l+L/2)=l-L/2 by ring,
            show 2*l-(l-L/2)=l+L/2 by ring]
        _ = _ := by simp_rw [sym];rw [intervalIntegral.integral_neg]
    linarith
  have vanish := z.periodic_k.intervalIntegral_add_eq l (l-L/2)
  rw [show l - L/2 + L = l+L/2 by ring,zero] at vanish
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (z.continuous_k.intervalIntegrable l r) (z.continuous_k.intervalIntegrable r (l+L))
  have addabs := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (z.continuous_k.abs.intervalIntegrable l r) (z.continuous_k.abs.intervalIntegrable r (l+L))
  have first := intervalIntegral.integral_mono_on (μ:=volume) lr.le
    (z.continuous_k.intervalIntegrable ..) (z.continuous_k.abs.intervalIntegrable ..)
    (fun s _ => le_abs_self (z.k s))
  have second := intervalIntegral.integral_mono_on (μ:=volume) rL
    (z.continuous_k.neg.intervalIntegrable ..) (z.continuous_k.abs.intervalIntegrable ..)
    (fun s _ => neg_le_abs (z.k s))
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at second
  linarith only [z.strict_six_pi hL kl energy,first,second,add,addabs,vanish]

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.leaf_turn_short

import SolitonClassification.FrozenCancellation

/-! Pointwise control of the exponential factor inside the comparison strip. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace ClosedSimilarity.FrozenStress.Orbit

private theorem strip_estimate {h k B f g D : ℝ}
    (big : 4/3 ≤ h) (ks : k^2 ≤ 2*h+0.75*B^2)
    (ff : |f| ≤ 1) (gg : |g| ≤ 1) (dd : |D| ≤ 4/3)
    (small : |B+k*g/(3*h)+D/(9*h^2)| * Real.exp (-(k*f-3*B^2/2)/(6*h^2))
             ≤ 0.5*Real.sqrt h) :
    -3.3*h ≤ k*f-3*B^2/2 ∧ Real.exp (-(k*f-3*B^2/2)/(6*h^2)) ≤ 1.6 := by
  have hp : 0 < h := by linarith only [big]
  have hh := mul_le_mul_of_nonneg_right big hp.le
  have kf : |k*f| ≤ |k| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ff (abs_nonneg k)
  have pu : k*f-3*B^2/2 ≤ 0.96*h^2 := by
    have ku := (abs_le.mp kf).2
    nlinarith only [ku,ks,big,hh,sq_nonneg (|k|-1.64),sq_abs k,sq_nonneg B]
  have el : 0.84 ≤ Real.exp (-(k*f-3*B^2/2)/(6*h^2)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have a : -0.16 ≤ -(k*f-3*B^2/2)/(6*h^2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [pu])
    linarith only [a]
  have lb : |B+k*g/(3*h)+D/(9*h^2)| ≤ 0.596*Real.sqrt h := by
    have u := mul_le_mul_of_nonneg_left el (abs_nonneg (B+k*g/(3*h)+D/(9*h^2)))
    linarith only [small,u,Real.sqrt_nonneg h]
  have r := Real.sq_sqrt hp.le
  have rr : 1.15 ≤ Real.sqrt h := by nlinarith only [r,big,Real.sqrt_nonneg h]
  have e1 : |D/(9*h^2)| ≤ 0.073 * Real.sqrt h := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 9*h^2)]
    have u : |D| / (9*h^2) ≤ 1/12 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith only [dd,hh,big])
    linarith only [u,rr]
  have e2 : |k*g/(3*h)| ≤ |k|/4 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 3*h)]
    apply (div_le_iff₀ (by positivity : 0 < 3*h)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left gg (abs_nonneg k),
      mul_le_mul_of_nonneg_left big (abs_nonneg k)]
  have bb : |B| ≤ 1.1 * Real.sqrt h := by
    by_contra! high
    have a := pow_le_pow_left₀ (by positivity) high.le 2
    have b : 1.21*h ≤ B^2 := by rw [sq_abs,mul_pow,r] at a; linarith only [a]
    have kb : |k| ≤ 1.56*|B| := by
      nlinarith only [ks,b,sq_abs k,sq_abs B,abs_nonneg B,sq_nonneg B]
    rcases abs_le.mp e1 with ⟨d1,d2⟩
    rcases abs_le.mp e2 with ⟨t1,t2⟩
    rcases abs_le.mp lb with ⟨l1,l2⟩
    rcases le_total 0 B with bp|bn
    · rw [abs_of_nonneg bp] at kb high
      linarith only [high,kb,d1,t1,l2,rr]
    · rw [abs_of_nonpos bn] at kb high
      linarith only [high,kb,d2,t2,l1,rr]
  have b2 := pow_le_pow_left₀ (abs_nonneg B) bb 2
  rw [sq_abs,mul_pow,r] at b2
  have kh : |k| ≤ 1.48*h := by nlinarith only [ks,b2,hh,sq_abs k,hp]
  have pl : -3.3*h ≤ k*f-3*B^2/2 := by linarith only [(abs_le.mp kf).1,kh,b2,hp]
  refine ⟨pl,?_⟩
  let u := -(k*f-3*B^2/2)/(6*h^2)
  have ul : u ≤ 0.4125 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith only [pl,hh])
  have half : Real.exp (u/2) ≤ 1.26 := by
    have bl : 0.79375 ≤ Real.exp (-(u/2)) := by
      linarith only [ul,Real.add_one_le_exp (-(u/2))]
    rw [Real.exp_neg,← one_div] at bl
    linarith only [(le_div_iff₀ (Real.exp_pos _)).mp bl]
  change Real.exp u ≤ _
  conv_lhs => rw [show u = u/2+u/2 by ring,Real.exp_add]
  nlinarith only [half,Real.exp_pos (u/2)]

theorem q0_strip (z : Orbit) (s : ℝ) (big : 4/3 ≤ z.h s)
    (dd : |z.D s| ≤ 4/3) (lo : 0 ≤ z.q0 s) (hi : z.q0 s ≤ 0.5) :
    -3.3*z.h s ≤ z.P s ∧ Real.exp (-z.P s/(6*z.h s^2)) ≤ 1.6 := by
  have hp : 0 < z.h s := by linarith only [big]
  have ks : z.k s^2 ≤ 2*z.h s + 0.75*z.B s^2 := by
    have a : z.h s^2 + z.B s^2 = (z.k s^2/2)^2 + z.v s^2 := by
      rw [← z.amplitude_sq,← z.stress_unit]
      simp only [h,B,neg_sq]
    have b : (z.k s^2)^2 ≤ (2*z.h s + 0.75*z.B s^2)^2 := by
      nlinarith only [a,sq_nonneg (z.v s),sq_nonneg (z.B s^2),
        mul_le_mul_of_nonneg_right big (sq_nonneg (z.B s))]
    nlinarith only [b,hp,sq_nonneg (z.B s)]
  have uu : (z.f s)^2+(z.g s)^2=1 := by simpa only [f,g,neg_sq] using z.unit s
  have ff : |z.f s| ≤ 1 := by nlinarith only [uu,sq_abs (z.f s),sq_nonneg (z.g s)]
  have gg : |z.g s| ≤ 1 := by nlinarith only [uu,sq_abs (z.g s),sq_nonneg (z.f s)]
  apply strip_estimate big ks ff gg dd
  have bound : |z.q0 s| ≤ 0.5 := (abs_of_nonneg lo).le.trans hi
  rw [q0,cancelWeight,abs_mul,abs_neg,abs_div,abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.sqrt_pos.mpr hp),← mul_div_assoc] at bound
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mp bound

#print axioms q0_strip
end ClosedSimilarity.FrozenStress.Orbit

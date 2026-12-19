import BernoulliFlow.TubeRemainder

/-! # Closing the maximum estimate without dividing by the distance -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
theorem raw_le {f g : ℝ → ℝ} {m : ℝ} (n : 0≤m) (i : rms f ≤ m*rms g) :
    raw f ≤ m*raw g := by
  apply (sq_le_sq₀ (un _) (mul_nonneg n (un _))).mp
  rw [mul_pow,rscale,rscale]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rn _) i 2) tp.le]

namespace Tube
variable (a : Tube)

theorem raw_sq : raw a.h^2 ≤ 0.664 := by
  rw [rscale]
  have t : tau ≤ 6.284 := by unfold tau;linarith only [pi_lt_d20]
  linarith only [mul_le_mul t (pow_le_pow_left₀ (rn _) a.cap 2) (sq_nonneg _) (by norm_num)]

theorem two (p : a.Q ≤ 0.029*rms a.h^2) : ∀ x, |a.h x| ≤ 2 := by
  obtain ⟨s,m⟩ := periodic_max a.jet.pk a.ch
  intro x
  refine (m x).trans ?_
  let M := |a.h s|
  have n : 0≤M := abs_nonneg _
  by_contra! u
  have e : 16+6*M+M^2/2 ≤ 7.5*M^2 := by
    change 2<M at u
    linarith only [sq_nonneg (M-2),u]
  have i := raw_le (by positivity : 0 ≤ 7.5*M^2)
    ((g_upper m p).trans (mul_le_mul_of_nonneg_right e (rn _)))
  have j : raw a.y ≤ 2.75*M*raw a.h := by
    apply (sq_le_sq₀ (un _) (mul_nonneg (by positivity) (un _))).mp
    linarith only [a.jet.by_parts,mul_le_mul_of_nonneg_left i (un a.h),
      sq_nonneg (M*raw a.h)]
  have b : M^2 ≤ rms a.h^2+raw a.h*raw a.y := by unfold M;rw [sq_abs];exact a.jet.coarse s
  change 2<M at u
  linarith only [b,u,mul_le_mul_of_nonneg_left j (un a.h),
    mul_le_mul_of_nonneg_left a.raw_sq n,pow_le_pow_left₀ (rn _) a.cap 2,sq_nonneg (M-2)]

theorem peak (p : a.Q ≤ 0.029*rms a.h^2) (x : ℝ) : |a.h x| ≤ 1.64 := by
  have i : raw a.g ≤ 30*raw a.h :=
    raw_le (by norm_num) (by linarith only [g_upper (a.two p) p])
  have u : raw a.h ≤ 0.815 := by
    apply (sq_le_sq₀ (un _) (by norm_num)).mp
    linarith only [a.raw_sq]
  linarith only [a.jet.short_control x,i,u]

theorem coercive : 0.029*rms a.h^2 ≤ a.Q := by
  rcases le_total a.Q (0.029*rms a.h^2) with p|p
  · exact a.subcritical (a.peak p)
  exact p
end Tube
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Tube.peak
#print axioms BernoulliFlow.Contraction.Tube.coercive

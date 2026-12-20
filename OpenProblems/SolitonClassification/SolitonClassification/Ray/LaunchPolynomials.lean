import SolitonClassification.Ray.LaunchControl

/-! # Signed polynomial subsolutions before a possible curvature crossing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Launch

variable {S a m : ℝ} (l : Launch S a m) {x : Shot} (u : Near x S m)

include l u

variable {σ : ℝ} {s : ℝ} (p : s ∈ Icc 0 S) (g : ∀ t ∈ Icc 0 s, a/2 ≤ σ*x.k t)
    (lo : -(a/1000) ≤ σ*x.F 0)
include p g lo

theorem F_step : a*s^2/8 - a/1000 ≤ σ*x.F s := by
  have w := rises (f := fun t => σ*x.F t - a*t^2/8) p.1 (by
    intro t ht
    have h := l.G_lower u t ⟨ht.1,ht.2.trans p.2⟩
    have b := mul_le_mul (g t ht) h (by linarith [ht.1]) (by linarith [g t ht,l.pos])
    refine ⟨_,((x.dF t).const_mul σ).sub ((((hasDerivAt_id' t).pow 2).const_mul a).div_const 8),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linarith only [b])
  linarith only [w,lo]

theorem v_step (one : σ^2 = 1) : a*s^3/24 - a*s/500 ≤ σ*x.v s := by
  have w := rises (f := fun t => σ*x.v t - a*t^3/24 + a*t/500) p.1 (by
    intro t ht
    have k : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans p.2⟩
    have h := l.F_step u k (fun r hr => g r ⟨hr.1,hr.2.trans ht.2⟩) lo
    have b : σ*x.k t ^ 3 ≤ a/2000 := by
      apply (le_abs_self _).trans
      rw [abs_mul,← Real.sqrt_sq_eq_abs σ,one,Real.sqrt_one,one_mul,abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (u.k t k) 3).trans l.cubic
    have dt := hasDerivAt_id' t
    refine ⟨_,(((x.dv t).const_mul σ).sub (((dt.pow 3).const_mul a).div_const 24)).add
      ((dt.const_mul a).div_const 500),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub]
    linarith only [b,h,l.pos])
  rw [x.v0] at w
  linarith only [w]

theorem k_step (one : σ^2 = 1) (initial : σ*x.k 0 = a) : a/2 < σ*x.k s := by
  have w := rises (f := fun t => σ*x.k t - a*t^4/96 + a*t^2/1000) p.1 (by
    intro t ht
    have h := l.v_step u ⟨ht.1,ht.2.trans p.2⟩ (fun r hr => g r ⟨hr.1,hr.2.trans ht.2⟩) lo one
    have dt := hasDerivAt_id' t
    refine ⟨_,(((x.dk t).const_mul σ).sub (((dt.pow 4).const_mul a).div_const 96)).add
      (((dt.pow 2).const_mul a).div_const 1000),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linarith only [h])
  linarith only [w,initial,l.pos, mul_nonneg l.pos.le (sq_nonneg (s^2-1)),
    mul_nonneg l.pos.le (sq_nonneg (s^2))]
end Launch

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Launch.k_step

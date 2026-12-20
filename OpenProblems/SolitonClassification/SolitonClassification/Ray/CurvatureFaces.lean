import SolitonClassification.Ray.LaunchPolynomials

/-! # The two curvature faces point to opposite growing directions -/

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

theorem c_face {σ : ℝ} (one : σ^2 = 1) (initial : σ*x.k 0 = a) (f : |x.F 0| ≤ a/1000) :
    (∀ s ∈ Icc 0 S, a/2 < σ*x.k s) ∧ 0 < σ*x.v S ∧ 0 < σ*x.F S := by
  have lo : -(a/1000) ≤ σ*x.F 0 := by
    apply (neg_le.mpr _)
    apply (neg_le_abs _).trans
    rw [abs_mul,← Real.sqrt_sq_eq_abs σ,one,Real.sqrt_one,one_mul]
    exact f
  have e : ∀ s ∈ Icc 0 S, a/2 < σ*x.k s := by
    have c : Continuous x.k := continuous_iff_continuousAt.mpr (fun s => (x.dk s).continuousAt)
    have y := fence (f := fun s => -(σ*x.k s)) (a := 0) (b := S) (B := -(a/2))
      (continuous_const.mul c).neg.continuousOn (by linarith [l.pos]) (by
        intro s p g
        exact neg_lt_neg (l.k_step u p (fun t h => neg_le_neg_iff.mp (g t h)) lo one initial))
    exact fun s h => neg_lt_neg_iff.mp (y s h)
  have p : S ∈ Icc 0 S := ⟨zero_le_one.trans l.base,le_rfl⟩
  have g := fun t h => (e t h).le
  have sqb : 1 ≤ S^2 := one_le_pow₀ l.base
  refine ⟨e,?_,?_⟩
  · have b := l.v_step u p g lo one
    have j := mul_pos l.pos (zero_lt_one.trans_le l.base)
    linarith only [b,j,mul_le_mul_of_nonneg_left sqb j.le]
  · linarith only [l.F_step u p g lo,l.pos,mul_le_mul_of_nonneg_left sqb l.pos.le]

end Launch

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Launch.c_face

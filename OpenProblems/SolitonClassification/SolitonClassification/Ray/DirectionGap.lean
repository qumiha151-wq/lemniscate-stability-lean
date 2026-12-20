import SolitonClassification.Ray.ReturnLimit
import SolitonClassification.Limits.LiftConvergence

/-! # A strict directional separation from the outgoing ray during the turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem direction_gap {S X E : ℂ} {N : ℝ} (p : 0 < N)
    (h : (S*conj X).re < 0) (c : ‖X-N*E‖ ≤ N/4) :
    1/2 < ‖S/(‖S‖:ℂ) - E‖ := by
  have j := norm_pos_iff.mpr (show S ≠ 0 by intro e; simp [e] at h)
  let u := S/(‖S‖:ℂ)
  have a : ‖u‖ = 1 := by
    rw [show u = S/(‖S‖:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos j,div_self j.ne']
  have d : (u*conj X).re < 0 := by
    unfold u
    rw [div_mul_eq_mul_div,Complex.div_ofReal_re]
    exact div_neg_of_neg_of_pos h j
  have b : N < ‖(N:ℂ)*u - X‖ := by
    have f := Complex.re_le_norm (u*conj ((N:ℂ)*u-X))
    rw [norm_mul,a,one_mul,RCLike.norm_conj,map_sub,map_mul,Complex.conj_ofReal,
      mul_sub,mul_left_comm u,Complex.mul_conj,Complex.normSq_eq_norm_sq,a] at f
    simp only [one_pow,Complex.ofReal_one,mul_one,Complex.sub_re,Complex.ofReal_re] at f
    linarith only [d,f]
  have g := norm_sub_le_norm_sub_add_norm_sub ((N:ℂ)*u) ((N:ℂ)*E) X
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,norm_sub_rev ((N:ℂ)*E) X] at g
  change 1/2 < ‖u-E‖
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [b,g,c,p]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.direction_gap

import SolitonClassification.Ray.ExitDerivative

/-! # Two exponential weights adapted to the cubic change of variable -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
def clock4 (r : ℝ) := r^4/4
def fade (a b : ℝ) := Real.exp (clock4 a - clock4 b)

theorem dphase (r : ℝ) : HasDerivAt clock4 (r^3) r := by
  convert ((hasDerivAt_id' r).pow 4).div_const 4 using 1 <;> try rfl
  push_cast
  ring

theorem fade_pos (a b : ℝ) : 0 < fade a b := Real.exp_pos _

@[simp] theorem fade_self (a : ℝ) : fade a a = 1 := by simp [fade]

theorem fade_mul (a b c : ℝ) : fade a b * fade b c = fade a c := by
  unfold fade
  rw [← Real.exp_add]
  ring_nf

theorem fade_le {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : fade a b ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha h 4) (by norm_num)))

theorem fade_left (a b : ℝ) : HasDerivAt (fun t => fade t b) (a^3*fade a b) a := by
  convert ((dphase a).sub_const (clock4 b)).exp using 1 <;> try rfl
  unfold fade
  ring

theorem fade_right (a b : ℝ) : HasDerivAt (fade a) (-(b^3)*fade a b) b := by
  convert ((dphase b).const_sub (clock4 a)).exp using 1 <;> try rfl
  unfold fade
  ring

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.fade_left
#print axioms ClosedSimilarity.Limits.Ray.fade_right

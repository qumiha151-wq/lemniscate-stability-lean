import CentroidEscape.ShortTables
import CentroidEscape.ResidualFlow
import CentroidEscape.MetricResidual

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- A step amplifies the incoming error by at most two in the
    fixed diagonal metric. The tolerance also absorbs the defect. -/
def budget (n : ℕ) := ((2:ℝ)^n-1)/10^33

theorem budget_zero : budget 0 = 0 := by norm_num [budget]
theorem budget_small {n : ℕ} (h : n ≤ 24) : budget n ≤ (1:ℝ)/10^25 := by
  have k := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  unfold budget
  norm_num at k
  linarith
theorem budget_step (n : ℕ) : budget (n+1) = 2 * budget n + 1/10^33 := by
  rw [budget,budget,pow_succ]
  ring

theorem exp_double {x : ℝ} (low : 0 ≤ x) (high : x ≤ 5/8) : exp x ≤ 2 := by
  have a := Real.exp_bound_div_one_sub_of_interval
    (show 0 ≤ x/4 by positivity) (show x/4 < 1 by linarith)
  have e : exp (x/4) ≤ 32/27 := a.trans ((div_le_iff₀ (by linarith : 0 < 1-x/4)).mpr (by linarith))
  have w := pow_le_pow_left₀ (exp_pos _).le e 4
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(x/4)=x by push_cast; ring] at w
  exact w.trans (by norm_num)

theorem advance {t e : ℝ} {n : ℕ} (lo : 0 ≤ t) (hi : t ≤ 5/16) (ne : 0 ≤ e)
    (old : e ≤ budget n) :
    gronwallBound e (39/20) (34*(1/10^35)) t ≤ budget (n+1) := by
  have h := exp_double (show 0 ≤ (39/20)*t by positivity)
    (show (39/20)*t ≤ 5/8 by linarith)
  have q := gronwallBound_le_residual e (39/20) (34*(1/10^35)) t (by norm_num) (by norm_num)
  rw [budget_step]
  refine q.trans ?_
  have m := mul_le_mul_of_nonneg_left h ne
  have b := mul_le_mul_of_nonneg_left h lo
  linarith only [m,b,hi,old]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.budget_small
#print axioms CentroidEscape.Short.advance

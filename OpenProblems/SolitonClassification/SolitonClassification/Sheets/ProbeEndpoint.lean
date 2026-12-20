import SolitonClassification.Sheets.ProbeSpeed

/-! # The projected two-launch endpoint difference tends to the analytic boundary term -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
variable {θ : ℝ} {z : Frame} {J K : Window} {c : ℕ → ℝ} {x y : ℕ → ℝ → Frame}
    (i : 0<z.1.2) (u : ProbeSeries θ z J c x) (v : ProbeSeries (θ+span) z K c y)

def gapError (z : Frame) (θ : ℝ) (c : ℕ → ℝ) (x y : ℕ → ℝ → Frame) (n : ℕ) (t : ℝ) :=
  c n^2*(longitudinalAt z.2 (x n t)-longitudinalAt z.2 (y n t))-correction θ z t

include u v i

theorem projection_d (k : Zero θ) :
    ∀ᶠ n in atTop, ∀ t∈Icc (0:ℝ) 1,
      HasDerivWithinAt (gapError z θ c x y n) (gapRate z θ c x y n t) (Icc 0 1) t := by
  filter_upwards [u.projected,v.projected,u.high.eventually (eventually_gt_atTop 0)]
    with n a b h t j
  apply ((((a t j).sub (b t j)).const_mul (c n^2)).sub
    (correction_d k i t).hasDerivWithinAt).congr_deriv
  rw [gapRate,←mul_sub,←mul_assoc,pow_two,mul_assoc (c n) (c n) (c n)⁻¹,
    mul_inv_cancel₀ h.ne',mul_one]

theorem projection_limit (k : Zero θ) :
    Tendsto (fun n => c n^2*(longitudinalAt z.2 (x n 1)-longitudinalAt z.2 (y n 1)))
      atTop (𝓝 (2*coefficient θ z)) := by
  rw [←boundary_gap k]
  apply Metric.tendsto_nhds.mpr
  intro ε j
  have b : ∀ᶠ n in atTop, ∀ t∈Icc (0:ℝ) 1, ‖gapRate z θ c x y n t‖≤ε/2 := by
    apply compact_test isCompact_Icc
    intro t r
    exact (probe_speed_limit i u v r).norm.eventually_le_const (by rw [norm_zero];positivity)
  filter_upwards [b,projection_d i u v k,u.equation,v.equation] with n a d m r
  have l := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le d a
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [gapError,gapError,m.1.init,r.1.init,sub_self,mul_zero,sub_zero,norm_one,mul_one,
    show ∀ x y z : ℝ, x-y-(0-z)=x-(y-z) by intros;ring] at l
  rw [dist_eq_norm]
  exact l.trans_lt (half_lt_self j)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.projection_limit

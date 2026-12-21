import PenalizedMigration.Carrier.IntegralMargin

/-! # A bounded continuous test of a half plane and its primitive -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}
variable {f g k : ℝ → ℝ} {x y H : ℝ}

def cap (a t : ℝ) := ramp t - ramp (t-a)
def value (a t : ℝ) := ramp t ^ 2 - ramp (t-a) ^ 2

theorem cap_cont (a : ℝ) : Continuous (cap a) :=
  ramp_cont.sub (ramp_cont.comp (continuous_id.sub continuous_const))

theorem value_d (a t : ℝ) : HasDerivAt (value a) (2 * cap a t) t := by
  apply ((ramp_square t).sub ((ramp_square _).comp t ((hasDerivAt_id' t).sub_const a))).congr_deriv
  rw [cap,mul_one,mul_sub]

theorem cap_bounds (p : 0 < a) (t : ℝ) : 0 ≤ cap a t ∧ cap a t ≤ a := by
  unfold cap ramp
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,max_eq_right (by linarith : t-a ≤ 0)]
    exact ⟨by linarith,by linarith⟩
  rw [max_eq_left h]
  rcases le_total t a with k|k
  · rw [max_eq_right (by linarith : t-a ≤ 0)]
    exact ⟨by linarith,by linarith⟩
  rw [max_eq_left (by linarith : 0 ≤ t-a)]
  exact ⟨by linarith,by linarith⟩

theorem high_value (p : 0 < a) (h : a ≤ x) : a^2 ≤ value a x := by
  rw [value,ramp,ramp,max_eq_left (p.le.trans h),max_eq_left (sub_nonneg.mpr h)]
  nlinarith

theorem low_value (p : 0 < a) (h : cap a x < a) : value a x = (cap a x)^2 := by
  rcases le_total x a with k|k
  · have b : ramp (x-a) = 0 := max_eq_right (sub_nonpos.mpr k)
    rw [value,cap,b]
    ring
  rw [cap,ramp,ramp,max_eq_left (p.le.trans k),max_eq_left (sub_nonneg.mpr k)] at h
  linarith

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.value_d
#print axioms MigrationGeometry.Carrier.Gap.Penalty.cap_bounds

import Migration.ClockworkLandau
import Migration.ClockworkLift

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open Flow PhysicalModes
set_option backward.isDefEq.respectTransparency false

theorem shiftCost_A : shiftCost (7/4) 8 7 ≤ 1/100 := by
  norm_num [shiftCost]

theorem shiftCost_B : shiftCost (3/2) 4 4 ≤ 1/250 := by
  norm_num [shiftCost]

/-- The length determines the physical scale. Only the curvature itself
is compared with the reference, with a separate bound on its second derivative. -/
def Matches (Y : ℝ → ℂ) (k : ℝ) : Prop :=
  let σ := HeightWeight.moment 0 Y / (period*k)
  ∃ r : Baseline Y σ, (∀ x, |σ * curvature Y x - r.u.val x| ≤ 4/100000) ∧
    (∀ x, |σ^3 * curvatureSecond Y x| ≤ 8)

theorem Matches.controls {Y : ℝ → ℂ} {k ρ : ℝ} (h : Matches Y k)
    (sm : ContDiff ℝ ∞ Y) (reg : ∀ x, deriv Y x ≠ 0) (per : Function.Periodic Y period)
    (uniform : ∃ R : ℝ, 0 < R ∧ ∀ x, speed Y x = R) (kp : 0 < k) (rp : 0 < ρ)
    (low : period * ρ * (999/1000) ≤ HeightWeight.moment 0 Y) :
    Controls Y (Panel.rate k / ρ^4) := by
  let σ := HeightWeight.moment 0 Y / (period*k)
  have le : ρ * (999/1000) / k ≤ σ := by
    apply (le_div_iff₀ (mul_pos period_pos kp)).mpr
    exact le_trans (le_of_eq (by field_simp [kp.ne'] : ρ * (999/1000) / k * (period*k) =
      period * ρ * (999/1000))) low
  have pos : 0 < σ := lt_of_lt_of_le (by positivity) le
  obtain ⟨r,close,cap⟩ := h
  obtain ⟨v,w,hv,hw,hj,link⟩ := current_fields pos sm reg per
  have gap : ∀ x, |v.val x - r.u.val x| ≤ 4/100000 := by rw [hv]; exact close
  have top : ∀ x, |w.grad x| ≤ 8 := by rw [hj]; exact cap
  have grad := gradient_gap pos v r.u w r.t link r.link uniform gap top r.jet
  refine ⟨σ, ⟨r.lift pos v w link gap grad (congrFun hv) (congrFun hw)⟩, ?_⟩
  calc
    (2:ℝ) ≤ 2 * (1005/1000) * (999/1000)^4 := by norm_num
    _ = Panel.rate k / ρ^4 * (ρ * (999/1000) / k)^4 := by
      unfold Panel.rate
      field_simp [kp.ne',rp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 4)
      (by unfold Panel.rate; positivity)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.shiftCost_A
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.shiftCost_B
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Matches.controls

import PenalizedMigration.BasinCompact
import PenalizedMigration.BasinArcBound

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow
namespace Four

variable {γ y : ℝ → ℂ} {r ε d : ℝ} {f : ℝ → ℝ}

def variation (γ : ℝ → ℂ) (r : ℝ) (y : ℝ → ℂ) (u : ℝ) : Increment :=
  (scaleOf y - r, distanceAlong y u - r*u, read y u - read γ u)

theorem match_value (p : Loop y) (γ : ℝ → ℂ) (r x : ℝ) :
    error γ r (variation γ r y (label y x),label y x) =
      (profile y - curvatureJet γ r) x := by
  dsimp only [error,variation,Pi.sub_apply,profile]
  rw [show r+(scaleOf y-r) = scaleOf y by ring,
    show r*label y x + (distanceAlong y (label y x)-r*label y x) =
      distanceAlong y (label y x) by ring,
    show read γ (label y x) + (read y (label y x)-read γ (label y x)) =
      read y (label y x) by abel,←recover p,label_scaled p]

theorem variation_bound (c : Chart γ r f) (n : Within γ ε y)
    (small : ε < d) (arc : ε*period < d) {u : ℝ} (hu : u ∈ Icc 0 period) :
    ‖variation γ r y u‖ < d := by
  change max ‖scaleOf y - r‖ (max ‖distanceAlong y u - r*u‖ ‖read y u-read γ u‖) < d
  simp only [Real.norm_eq_abs,max_lt_iff]
  exact ⟨(scale_bound c n).trans_lt small,(arc_bound c n hu).trans_lt arc,
    (by rw [←dist_eq_norm]; exact (n.read_near c.loop.smooth u).trans small)⟩

theorem profile_cont (p : Loop y) : Continuous (profile y) :=
  continuous_const.mul
    ((curvatureSecond_smooth p.smooth p.regular).continuous.comp p.label_smooth.continuous)

theorem profile_window (c : Chart γ r f) {a : ℝ} (pos : 0<a) :
    ∃ d : ℝ, 0<d ∧ ∀ (ε : ℝ) (y : ℝ → ℂ),
      Within γ ε y → Loop y → ε<d → ε*period<d → energy (profile y - curvatureJet γ r) < a^2 := by
  obtain ⟨b,hb,m⟩ := small_on_circle (error_cont c) (error_zero c) (half_pos pos)
  refine ⟨b,hb,?_⟩
  intro e z n p ed ep
  have cq : Continuous (curvatureJet γ r) :=
    continuous_const.mul (curvatureSecond_smooth c.loop.smooth c.loop.regular).continuous
  have le : energy (profile z - curvatureJet γ r) ≤ (a/2)^2 := by
    apply energy_bound ((profile_cont p).sub cq)
    intro x hx
    rw [←match_value p]
    have h := label_mem p hx
    exact (m _ (variation_bound c n ed ep h) _ h).le
  exact le.trans_lt (by nlinarith [sq_pos_of_pos pos])

end Four

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.match_value
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.profile_window

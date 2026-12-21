import PenalizedMigration.Carrier.ArclengthLimit

/-! # The minimum projection converges even if the terminal curve has self intersections -/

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
variable {W : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}

theorem cap_pos (a : ℝ) (p : 0 < a) (e : 0 < x) : 0 < cap a x := by
  rw [cap,ramp,max_eq_left e.le,sub_pos,ramp]
  exact max_lt (by linarith) e

theorem sensor_pos (d : ContDiff ℝ 1 Y) (q : ∀ x, deriv Y x ≠ 0)
    (p : 0 < a) (k : bottom v Y < H) : 0 < measure Y (sensor v H (cap a)) := by
  obtain ⟨x,i,m⟩ := (has_bottom v d.continuous).1
  apply intervalIntegral.integral_pos period_pos
  · exact (((sensor_cont v H (cap_cont a)).comp d.continuous).mul
      (d.continuous_deriv le_rfl).norm).continuousOn
  · exact fun t _ => mul_nonneg (cap_bounds p _).1 (norm_nonneg _)
  rw [m] at k
  exact ⟨x,i,mul_pos (cap_pos a p (sub_pos.mpr k)) (norm_pos_iff.mpr (q x))⟩

theorem Weak.minimum (h : Weak W Y) (u : ‖v‖ = 1) (d : ContDiff ℝ 1 Y)
    (q : ∀ x, deriv Y x ≠ 0)
    (i : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Function.Periodic (W γ) (2*π) ∧ ContDiff ℝ 1 (W γ)) :
    Tendsto (fun γ => Gap.bottom v (W γ)) (𝓝[≥] 0) (𝓝 (Gap.bottom v Y)) := by
  refine tendsto_order.mpr ⟨fun _ j => h.bottom u d.continuous (length_pos d q) i j,?_⟩
  intro r k
  have b : ∃ C : ℝ, ∀ z, |sensor v r (cap 1) z| ≤ C := by
    refine ⟨1,fun z => ?_⟩
    obtain ⟨m,n⟩ := cap_bounds one_pos (r-height v z)
    rw [sensor,abs_of_nonneg m]
    exact n
  have t := h _ (sensor_cont v r (cap_cont 1)) b
  filter_upwards [t.eventually (lt_mem_nhds (sensor_pos d q one_pos k)),i] with γ j w
  exact lt_of_not_ge fun l => ne_of_gt j (sensor_zero w.2.continuous one_pos l)

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.Weak.minimum

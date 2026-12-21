import PenalizedMigration.Carrier.BoundedHalfPlane

/-! # Convergence against bounded continuous functions forces a lower bound on the minimum -/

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

/-- Weak convergence of arclength distributions as the coefficient decreases to zero. -/
def Weak (W : ℝ → ℝ → ℂ) (Y : ℝ → ℂ) :=
  ∀ φ : ℂ → ℝ, Continuous φ → (∃ C : ℝ, ∀ z, |φ z| ≤ C) →
    Tendsto (fun γ => measure (W γ) φ) (𝓝[≥] 0) (𝓝 (measure Y φ))

theorem mass_eq (X : ℝ → ℂ) : measure X (fun _ => 1) = length X := by
  simp only [measure,prim,one_mul,length]

theorem Weak.mass (h : Weak W Y) :
    Tendsto (fun γ => length (W γ)) (𝓝[≥] 0) (𝓝 (length Y)) := by
  simpa only [mass_eq] using
    h (fun _ => 1) continuous_const ⟨1,fun _ => le_of_eq abs_one⟩

theorem Weak.stat (h : Weak W Y) (c : Continuous Y) (p : 0 < length Y)
    (k : H ≤ bottom v Y) (e : 0 < a) :
    Tendsto (fun γ => statistic v H a (W γ)) (𝓝[≥] 0) (𝓝 0) := by
  have b : ∃ C : ℝ, ∀ z, |sensor v H (cap a) z| ≤ C := by
    refine ⟨a,fun z => ?_⟩
    obtain ⟨i,j⟩ := cap_bounds e (H-height v z)
    rw [sensor,abs_of_nonneg i]
    exact j
  have j := h _ (sensor_cont v H (cap_cont a)) b
  rw [sensor_zero c e k] at j
  simpa only [statistic,Pi.div_apply,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using
    j.add ((j.div h.mass p.ne').pow 2)

theorem Weak.bottom (h : Weak W Y) (u : ‖v‖ = 1) (c : Continuous Y) (p : 0 < length Y)
    (i : ∀ᶠ γ : ℝ in 𝓝[≥] 0, Function.Periodic (W γ) (2*π) ∧ ContDiff ℝ 1 (W γ))
    (j : H < bottom v Y) : ∀ᶠ γ : ℝ in 𝓝[≥] 0, H < Gap.bottom v (W γ) := by
  have e := sub_pos.mpr j
  have t := h.stat c p le_rfl e (v := v)
  filter_upwards [t.eventually_lt_const (pow_pos e 2),i,h.mass.eventually (lt_mem_nhds p)]
    with γ s z l
  simpa only [sub_sub_cancel] using bounded_test u z.1 z.2 l e s

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.Weak.stat
#print axioms MigrationGeometry.Carrier.Gap.Penalty.Weak.bottom

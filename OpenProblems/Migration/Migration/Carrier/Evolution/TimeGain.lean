import Migration.Carrier.Evolution.SignedComparison

/-! # One time derivative yields the integrated gain without changing the order of integration -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν t s M : ℝ} {f : ℝ → ℂ}

theorem control_integral (d ν : ℝ) (v : a ≤ b) (j : Continuous f) :
    d*|ν| * (∫ t in a..b, |control d ν a b f t|) ≤ timeMass a b f := by
  have c := control_cont d ν a b j
  have m : Continuous (fun t => d*ν*control d ν a b f t) := continuous_const.mul c
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => control_deriv d ν a b j t)
    ((j.norm.sub m).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (j.norm.intervalIntegrable ..)
    (m.intervalIntegrable ..)] at h
  rw [← intervalIntegral.integral_const_mul]
  have e : (∫ t in a..b, d*|ν| * |control d ν a b f t|) =
      ∫ t in a..b, d*ν*control d ν a b f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le v] at ht
    dsimp only
    rw [mul_assoc,control_sign d ν f ht,← mul_assoc]
  rw [e]
  unfold timeMass
  linarith only [h,control_boundary d ν f v]

theorem control_mass (p : 0 ≤ d) (ν : ℝ) (j : Continuous f) (w : t ∈ Icc a b) :
    |control d ν a b f t| ≤ timeMass a b f := by
  have r : Continuous (fun x => fade d ν t x*‖f x‖) := (fade_left _ _ _).mul j.norm
  have k (x) (h : x ∈ uIcc (start ν a b) t) :
      fade d ν t x*‖f x‖ ≤ ‖f x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (fade_one p (forward w h).2)
  have y : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun x => ‖f x‖) :=
    Filter.Eventually.of_forall fun _ => norm_nonneg _
  by_cases e : 0 ≤ ν
  · rw [abs_of_nonneg (control_positive e _ _ w.1),control,start,if_pos e]
    rw [start,if_pos e,uIcc_of_le w.1] at k
    exact (intervalIntegral.integral_mono_on w.1 (r.intervalIntegrable ..)
      (j.norm.intervalIntegrable ..) k).trans
      (intervalIntegral.integral_mono_interval le_rfl w.1 w.2 y (j.norm.intervalIntegrable ..))
  rw [abs_of_nonpos (control_negative e _ _ w.2),control,start,if_neg e,
    ← intervalIntegral.integral_symm]
  rw [start,if_neg e,uIcc_of_ge w.2] at k
  exact (intervalIntegral.integral_mono_on w.2 (r.intervalIntegrable ..)
    (j.norm.intervalIntegrable ..) k).trans
    (intervalIntegral.integral_mono_interval w.1 w.2 le_rfl y (j.norm.intervalIntegrable ..))

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.control_integral
#print axioms MigrationGeometry.Carrier.Evolution.control_mass

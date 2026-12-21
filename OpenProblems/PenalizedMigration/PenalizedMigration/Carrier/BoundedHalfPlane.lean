import PenalizedMigration.Carrier.BoundedProbe

/-! # The bounded arclength test retains the same quadratic threshold -/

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

def statistic (v : ℂ) (H a : ℝ) (X : ℝ → ℂ) :=
  measure X (sensor v H (cap a)) + (measure X (sensor v H (cap a)) / length X)^2

theorem bounded_test (u : ‖v‖ = 1) (p : Function.Periodic X (2*π))
    (d : ContDiff ℝ 1 X) (q : 0 < length X) (e : 0 < a)
    (k : statistic v H a X < a^2) : H - a < bottom v X := by
  let φ := sensor v H (cap a)
  have c := sensor_cont v H (cap_cont a)
  have j (z : ℂ) : 0 ≤ φ z := (cap_bounds e _).1
  have b : 0 ≤ measure X φ := intervalIntegral.integral_nonneg period_pos.le
    (fun _ _ => mul_nonneg (j _) (norm_nonneg _))
  change measure X φ + (measure X φ / length X)^2 < a^2 at k
  obtain ⟨x,i,l⟩ := below_average c d q
  have m := pow_le_pow_left₀ (j _) l 2
  have s : cap a (H-height v (X x)) < a := by
    change φ (X x) < a
    change (φ (X x))^2 ≤ (measure X φ / length X)^2 at m
    nlinarith
  obtain ⟨y,r,z⟩ := (has_bottom v d.continuous).1
  have h := potential u H p d i r (cap_cont a) (fun _ => (cap_bounds e _).1) (value_d a)
  change value a (H-height v (X y)) - value a (H-height v (X x)) ≤ measure X φ at h
  rw [low_value e s] at h
  change cap a (H-height v (X x))^2 ≤ (measure X φ / length X)^2 at m
  rw [z]
  by_contra! t
  linarith [high_value e (show a ≤ H-height v (X y) by linarith)]

theorem sensor_zero (d : Continuous X) (e : 0 < a) (m : H ≤ bottom v X) :
    measure X (sensor v H (cap a)) = 0 := by
  unfold measure prim
  have t : EqOn (fun x => sensor v H (cap a) (X x) * ‖deriv X x‖)
      (fun _ => 0) (uIcc 0 (2*π)) := by
    rw [uIcc_of_le period_pos.le]
    intro x i
    have q := m.trans ((has_bottom v d).2 x i)
    have r : H - height v (X x) - a ≤ 0 := by linarith
    simp only [sensor,cap,ramp,max_eq_right (sub_nonpos.mpr q),max_eq_right r,sub_self,zero_mul]
  rw [intervalIntegral.integral_congr t]
  simp

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.bounded_test
#print axioms MigrationGeometry.Carrier.Gap.Penalty.sensor_zero

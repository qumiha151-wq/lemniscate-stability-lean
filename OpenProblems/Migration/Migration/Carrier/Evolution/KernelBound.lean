import Migration.Carrier.Evolution.SupGain

/-! # A scalar kernel majorized on the relevant time triangle inherits the comparison solution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν t s M : ℝ} {f : ℝ → ℂ}
variable {L : ℝ → ℝ → ℂ}

structure KernelBound (d ν a b M : ℝ) (L : ℝ → ℝ → ℂ) : Prop where
  cont : Continuous (Function.uncurry L)
  pos : 0 < d
  nn : 0 ≤ M
  bound : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, 0 ≤ ν*(t-s) → ‖L t s‖ ≤ M*fade d ν t s

namespace KernelBound
variable (h : KernelBound d ν a b M L)
include h

theorem compare (j : Continuous f) (w : t ∈ Icc a b) :
    ‖response L (start ν a b) f t‖ ≤ M * |control d ν a b f t| := by
  have y (x) (e : x ∈ uIcc (start ν a b) t) :
      ‖L t x * f x‖ ≤ M*(fade d ν t x * ‖f x‖) := by
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.bound t w x (forward w e).1 (forward w e).2)
      (norm_nonneg _)
  have r : Continuous (fun x => M*(fade d ν t x * ‖f x‖)) :=
    continuous_const.mul ((fade_left ..).mul j.norm)
  have z := oriented_bound y r
  rwa [intervalIntegral.integral_const_mul,abs_mul,abs_of_nonneg h.nn] at z

theorem point (j : Continuous f) (w : t ∈ Icc a b) :
    ‖response L (start ν a b) f t‖ ≤ M * timeMass a b f :=
  (h.compare j w).trans (mul_le_mul_of_nonneg_left (control_mass h.pos.le ν j w) h.nn)

theorem sup (j : Continuous f) {H : ℝ} (u : ∀ s ∈ Icc a b, ‖f s‖ ≤ H)
    (w : t ∈ Icc a b) :
    d*|ν| * ‖response L (start ν a b) f t‖ ≤ M * H := by
  apply (mul_le_mul_of_nonneg_left (h.compare j w) (mul_nonneg h.pos.le (abs_nonneg ν))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (control_sup h.pos.le ν u w) h.nn

theorem mass (v : a ≤ b) (j : Continuous f) :
    d*|ν| * timeMass a b (response L (start ν a b) f) ≤ M * timeMass a b f := by
  have y : Continuous (fun t => M * |control d ν a b f t|) :=
    continuous_const.mul (control_cont d ν a b j).abs
  have z := intervalIntegral.integral_mono_on (μ := volume) v
    ((response_cont h.cont j (start ν a b)).norm.intervalIntegrable ..)
    (y.intervalIntegrable ..) (fun _ e => h.compare j e)
  rw [intervalIntegral.integral_const_mul] at z
  apply (mul_le_mul_of_nonneg_left z (mul_nonneg h.pos.le (abs_nonneg ν))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (control_integral d ν v j) h.nn
end KernelBound

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.point
#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.sup
#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.mass

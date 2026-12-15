import Migration.SpectralCapModes

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem sign_carrier {k : ℤ} (h : k%2 = 1) (x : ℝ) :
    carrier k (x+Real.pi) = -carrier k x := by
  have e : (k:ℝ)*(x+Real.pi) = k*x+Real.pi+((k/2:ℤ):ℝ)*(2*Real.pi) := by
    have p : 1+((k/2:ℤ):ℝ)*2=(k:ℝ) := by exact_mod_cast (show 1+k/2*2=k by omega)
    linear_combination -Real.pi*p
  rw [carrier_trig,carrier_trig,e,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,
    Real.cos_add_pi,Real.sin_add_pi,Complex.ofReal_neg,Complex.ofReal_neg]
  ring

theorem odd_signal {k : ℤ} {t : Table} (h : oddOffsets t = true) (p : k%2=1) (x : ℝ) :
    t.signal k (x+Real.pi) = -t.signal k x := by
  induction t generalizing k with
  | entry r i =>
    simp only [Table.signal,Table.wave_entry,sign_carrier p,mul_neg]
  | join n a b l r =>
    simp only [oddOffsets,Bool.and_eq_true,decide_eq_true_eq] at h
    have j : (k+n)%2=1 := by omega
    have g := l h.1.2 p
    have f := r h.2 j
    simp only [Table.signal,Table.wave_join] at g f ⊢
    rw [g,f,neg_add]

theorem sign_change {t : Table} (h : oddOffsets t = true) (x : ℝ) :
    realPart t (x+Real.pi) = -realPart t x := by
  rw [realPart,realPart,odd_signal h (by decide : (1:ℤ)%2=1),
    Complex.neg_re,mul_neg]

theorem periodic {t : Table} (h : oddOffsets t = true) :
    Function.Periodic (realPart t) period := by
  intro x
  rw [show x+period = x+Real.pi+Real.pi by unfold period;ring,
    sign_change h,sign_change h,neg_neg]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.sign_change
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.periodic

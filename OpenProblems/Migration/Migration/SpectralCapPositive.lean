import Migration.SpectralCapLane

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Lane

/-- Drop each negative digit and remove the offset on positive digits. -/
def positive (w v r : ℕ) := v &&& ((2^w-1)*signs w v r)

def center (w : ℕ) (a : ℤ) := (a+(2:ℤ)^w).toNat

theorem center_spec {a : ℤ} {w : ℕ} (h : a.natAbs < 2^w) :
    (center w a : ℤ) = a+(2:ℤ)^w ∧ center w a < radix w := by
  rw [center,radix_eq]
  have u : (0:ℤ) < 2^w := by positivity
  have v : |a| < (2:ℤ)^w := by
    simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_lt (α:=ℤ)).mpr h
  have ⟨s,t⟩ := abs_lt.mp v
  have e : ((2^w:ℕ):ℤ)=(2:ℤ)^w := by simp
  omega

theorem pos_head {a : ℤ} {w : ℕ} (h : a.natAbs < 2^w) :
    (2^w-1)*(center w a/2^w) < radix w ∧
    center w a &&& ((2^w-1)*(center w a/2^w)) = a.toNat := by
  have p : (0:ℕ)<2^w := by positivity
  have c := (center_spec h).1
  have e : ((2^w:ℕ):ℤ)=(2:ℤ)^w := by simp
  rw [radix_eq]
  by_cases v : a < 0
  · rw [Nat.div_eq_of_lt (show center w a < 2^w by omega),mul_zero,Nat.and_zero]
    omega
  · have y : center w a = a.toNat + 2^w := by omega
    have t : a.toNat < 2^w := by omega
    rw [y,Nat.add_div_right _ p,Nat.div_eq_of_lt t,zero_add,mul_one,
      Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_right,Nat.mod_eq_of_lt t]
    omega

theorem positive_step {a : ℤ} {w : ℕ} (h : a.natAbs < 2^w) (z r : ℕ) :
    positive w (center w a+radix w*z) (1+radix w*r) =
    a.toNat+radix w*positive w z r := by
  have c := (center_spec h).2
  rw [positive,signs_step c,mul_add,mul_left_comm _ (radix w) (signs w z r),
    split c (pos_head h).1,(pos_head h).2,positive]

end Lane

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.center_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.positive_step

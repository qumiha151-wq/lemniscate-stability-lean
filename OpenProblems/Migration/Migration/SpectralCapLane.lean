import Migration.FineDigit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Lane
/-- Signed data in base 2^(w+1), centered on digit 2^w. -/
def radix (w : ℕ) := 2^(w+1)

theorem radix_pos (w : ℕ) : 1 < radix w := by unfold radix;exact one_lt_pow₀ (by decide) (by omega)

theorem radix_eq (w : ℕ) : radix w = 2^w*2 := pow_succ ..

theorem low {a : ℕ} {w : ℕ} (h : a < radix w) (z : ℕ) :
    (a+radix w*z)%radix w = a := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem high {a : ℕ} {w : ℕ} (h : a < radix w) (z : ℕ) :
    (a+radix w*z)/radix w = z := by
  rw [Nat.add_mul_div_left _ _ (by have := radix_pos w;omega),Nat.div_eq_of_lt h,zero_add]

theorem split {a b : ℕ} {w : ℕ} (ha : a < radix w) (hb : b < radix w) (u v : ℕ) :
    ((a+radix w*u) &&& (b+radix w*v)) = (a &&& b)+radix w*(u &&& v) := by
  rw [←Nat.mod_add_div ((a+radix w*u) &&& (b+radix w*v)) (radix w)]
  have m (x y : ℕ) : (x &&& y)%radix w = x%radix w &&& y%radix w :=
    Nat.and_mod_two_pow
  have d (x y : ℕ) : (x &&& y)/radix w = x/radix w &&& y/radix w :=
    Nat.and_div_two_pow
  rw [m,d,low ha,low hb,high ha,high hb]

def signs (w v r : ℕ) := (v >>> w) &&& r

theorem signs_step {a w : ℕ} (h : a < radix w) (z r : ℕ) :
    signs w (a+radix w*z) (1+radix w*r) = a/2^w+radix w*signs w z r := by
  have p : 0 < (2:ℕ)^w := by positivity
  have q : a/2^w < 2 := (Nat.div_lt_iff_lt_mul p).mpr (by rw [radix_eq] at h;omega)
  have high' : (a+radix w*z)/2^w/radix w=z/2^w := by
    rw [Nat.div_div_eq_div_mul,mul_comm (2^w) (radix w),←Nat.div_div_eq_div_mul,high h]
  have low' : (a+radix w*z)/2^w%radix w &&& 1 = a/2^w := by
    rw [radix_eq,Nat.and_one_is_mod]
    rw [show a+2^w*2*z=a+2^w*(2*z) by ring,Nat.add_mul_div_left _ _ p,
      mul_comm (2^w) 2,Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q]
  unfold signs
  simp only [Nat.shiftRight_eq_div_pow]
  rw [←Nat.mod_add_div ((a+radix w*z)/2^w) (radix w),split (Nat.mod_lt _ (by
    have := radix_pos w;omega)) (radix_pos w),high',low']

end Lane

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.split
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.signs_step

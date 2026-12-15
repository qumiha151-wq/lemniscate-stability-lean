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

def repeatOne (w n : ℕ) :=
  (((1:ℕ) <<< ((w+1)*n))-1)/(((1:ℕ) <<< (w+1))-1)

private theorem geom (w n : ℕ) :
    (radix w)^n = 1 + (radix w-1)*∑ j ∈ Finset.range n, (radix w)^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,←add_assoc,←ih,pow_succ,←one_add_mul,
      Nat.add_sub_of_le (Nat.le_of_lt (radix_pos w)),mul_comm]

theorem repeat_sum (w n : ℕ) :
    repeatOne w n = ∑ j ∈ Finset.range n, (radix w)^j := by
  have p := radix_pos w
  simp only [repeatOne,Nat.shiftLeft_eq,one_mul,pow_mul]
  change (radix w^n-1)/(radix w-1) = _
  rw [geom w n,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

theorem repeat_succ (w n : ℕ) :
    repeatOne w (n+1) = 1+radix w*repeatOne w n := by
  rw [repeat_sum,repeat_sum,Finset.sum_range_succ',pow_zero,add_comm,Finset.mul_sum]
  simp_rw [pow_succ']

@[simp] theorem repeat_zero (w : ℕ) : repeatOne w 0 = 0 := by rw [repeat_sum];simp

end Lane

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.repeat_succ

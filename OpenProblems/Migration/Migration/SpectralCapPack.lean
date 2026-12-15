import Migration.SpectralCapRepeat
import Migration.SpectralCapPositive

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Lane

def offset (w n : ℕ) (x : ℤ) := x + (2:ℤ)^w*(repeatOne w n:ℤ)

def part (w n : ℕ) (x : ℤ) := positive w (offset w n x).toNat (repeatOne w n)

def absSum (w n : ℕ) (x : ℤ) :=
  (part w n x + part w n (-x)) % (((1:ℕ) <<< (w+1))-1)

theorem offset_step (w n : ℕ) (a z : ℤ) :
    offset w (n+1) (a+radix w*z) = a+2^w+(radix w:ℤ)*offset w n z := by
  unfold offset
  rw [repeat_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  ring

theorem part_step {w n : ℕ} {a z : ℤ} (h : a.natAbs < 2^w)
    (hz : 0 ≤ offset w n z) :
    0 ≤ offset w (n+1) (a+radix w*z) ∧
    part w (n+1) (a+radix w*z) = a.toNat + radix w*part w n z := by
  have e := offset_step w n a z
  rw [←(center_spec h).1] at e
  refine ⟨by rw [e];positivity,?_⟩
  have q : (offset w (n+1) (a+radix w*z)).toNat =
      center w a + radix w*(offset w n z).toNat := by
    rw [e,Int.toNat_add (by positivity) (by positivity),Int.toNat_natCast,
      Int.toNat_mul (by positivity) hz,Int.toNat_natCast]
  rw [part,q,repeat_succ,positive_step h,part]

theorem split_part {w n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, (f i).natAbs < 2^w) :
    let x := ∑ i ∈ Finset.range n, f i*(radix w:ℤ)^i
    0 ≤ offset w n x ∧
    part w n x = ∑ i ∈ Finset.range n, (f i).toNat*(radix w)^i := by
  induction n generalizing f with
  | zero => simp [offset,part,positive]
  | succ n ih =>
    obtain ⟨p,e⟩ := ih (f:=fun i=>f (i+1)) (fun i hi => h (i+1) (by omega))
    have g := part_step (h 0 (by omega)) p
    dsimp only at g ⊢
    rw [e] at g
    rw [Finset.sum_range_succ',Finset.sum_range_succ',pow_zero,pow_zero,mul_one,mul_one,
      add_comm _ (f 0),add_comm _ (f 0).toNat]
    simp only [pow_succ',mul_left_comm (f _) (radix w:ℤ),
      mul_left_comm (f _).toNat (radix w),←Finset.mul_sum]
    exact g

end Lane

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.part_step
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.split_part

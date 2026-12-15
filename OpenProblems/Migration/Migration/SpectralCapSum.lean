import Migration.SpectralCapPack

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Lane
open Finset

theorem reduction (w n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range n, f i*(radix w)^i) ≡ (∑ i ∈ range n, f i) [MOD radix w-1] := by
  have p : radix w ≡ 1 [MOD radix w-1] := by
    change radix w%(radix w-1) = 1%(radix w-1)
    conv_lhs =>
      lhs
      rw [show radix w = 1+(radix w-1) by have := radix_pos w;omega]
    rw [Nat.add_mod_right]
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact ih.add (by simpa using ((Nat.ModEq.refl (n:=radix w-1) (f n)).mul (p.pow n)))

theorem abs_sum {w n : ℕ} {f : ℕ → ℤ}
    (h : ∀ i < n, (f i).natAbs < 2^w)
    (g : (∑ i ∈ range n, (f i).natAbs) < radix w-1) :
    absSum w n (∑ i ∈ range n, f i*(radix w:ℤ)^i) = ∑ i ∈ range n, (f i).natAbs := by
  have h' : ∀ i < n, (-(f i)).natAbs < 2^w := by simpa using h
  have v := (split_part h').2
  simp only [neg_mul,sum_neg_distrib] at v
  rw [absSum,(split_part h).2,v,Nat.shiftLeft_eq,one_mul]
  have e := (reduction w n (fun i => (f i).toNat)).add
    (reduction w n (fun i => (-f i).toNat))
  unfold Nat.ModEq at e
  rw [←sum_add_distrib (s:=range n) (f:=fun i => (f i).toNat)] at e
  have t (i : ℕ) : (f i).toNat + (-f i).toNat = (f i).natAbs := by omega
  simp only [t,Nat.mod_eq_of_lt g] at e
  exact e

end Lane

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.abs_sum

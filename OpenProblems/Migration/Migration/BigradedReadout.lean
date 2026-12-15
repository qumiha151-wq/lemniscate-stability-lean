import Migration.BigradedIndex

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Polynomial

def sample (W : ℕ) (X Y : ℂ) (n : ℕ) (a : ℤ) :=
  (a:ℂ)*X^(n%W)*Y^(n/W)

def readout (W : ℕ) (X Y : ℂ) : ℤ[X] →+ ℂ where
  toFun p := p.sum (sample W X Y)
  map_zero' := by simp
  map_add' p q := sum_add_index p q _ (by simp [sample]) (by simp [sample,add_mul])

theorem Reads.value {W d : ℕ} {X Y z : ℂ} {p : ℤ[X]}
    (h : Reads W d X Y p z) (s : d < W) :
    readout W X Y p = z := by
  rw [←mul_one z]
  apply h
  intro i j ij a
  have e := lt_of_le_of_lt ij s
  change (monomial (i+W*j) a).sum (sample W X Y) = _
  rw [sum_monomial_index _ _ (by simp [sample]),sample,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt e,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt e,zero_add,mul_one]

theorem Reads.bound {W d w : ℕ} {X Y z : ℂ} {p : Expr}
    (h : Reads W d X Y p.poly z) (s : d < W) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1)
    (b : Lane.ready w (summary (w+1) p) = true) :
    ‖z‖ ≤ (Lane.charge w (summary (w+1) p):ℝ) := by
  rw [←h.value s,Lane.coeff_sum _ _ b]
  change ‖p.poly.sum (sample W X Y)‖ ≤ _
  rw [sum_over_range' _ (by simp [sample]) _ (Nat.lt_succ_of_le p.bounded.degree_le),
    Nat.cast_sum]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [sample,norm_mul,norm_mul,norm_pow,norm_pow,hx,hy,one_pow,one_pow,mul_one,mul_one,
    Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Reads.value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Reads.bound

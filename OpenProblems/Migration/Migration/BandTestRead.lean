import Migration.SpinTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Polynomial

/-- The truncation by k is invisible on valid columns. It allows
every single readout character to have frequency bounded by k. -/
def freq (W k n : ℕ) : ℤ := 2*(min (n%W) k:ℕ)-(k:ℤ)

def weight (W k : ℕ) (t x : ℝ) (n : ℕ) (a : ℤ) :=
  (a:ℂ)*(carrier 1 t)^(n/W)*carrier (freq W k n) x

def functional (W k : ℕ) (t x : ℝ) : ℤ[X] →+ ℂ where
  toFun p := p.sum (weight W k t x)
  map_zero' := by simp
  map_add' p q := sum_add_index p q _ (by simp [weight]) (by simp [weight,add_mul])

theorem cap (W k n : ℕ) : |freq W k n| ≤ (k:ℤ) := by
  unfold freq
  rw [abs_le]
  constructor <;> omega

theorem twice (i : ℕ) (x : ℝ) :
    carrier (2*(i:ℤ)) x = (carrier 2 x)^i := by
  induction i with
  | zero => simp
  | succ i h => rw [Nat.cast_succ,mul_add,mul_one,carrier_add,h,pow_succ]

theorem read {W k : ℕ} {t x : ℝ} {p : ℤ[X]} {z : ℂ}
    (h : Reads W k (carrier 2 x) (carrier 1 t) p z) (s : k < W) :
    functional W k t x p = z*carrier (-(k:ℤ)) x := by
  apply h
  intro i j ij a
  have e := lt_of_le_of_lt ij s
  change (monomial (i+W*j) a).sum (weight W k t x) = _
  rw [sum_monomial_index _ _ (by simp [weight]),weight,freq,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt e,min_eq_left ij,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt e,
    zero_add,sub_eq_add_neg,carrier_add,twice]
  ring

theorem read_pair {W k l : ℕ} {p : Pair} {t x : ℝ} {z : ℂ}
    (h : Codes W t x k l k p z) (a : k < W) :
    functional W k t x p.1.poly + functional W k t x p.2.poly*Complex.I = carrier l t*z := by
  obtain ⟨b,c,u,v,h⟩ := h
  rw [read u a,read v a,mul_right_comm c,←add_mul,←h]
  rw [mul_right_comm _ z,mul_right_comm _ (carrier l t),←carrier_add,add_neg_cancel,
    carrier_zero,one_mul]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.cap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.read
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.read_pair

import Migration.BigradedHalve

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem star_carrier (k : ℤ) (x : ℝ) :
    star (carrier k x) = carrier (-k) x := by
  rw [carrier,Complex.star_def,←Complex.exp_conj,carrier]
  simp

theorem negative {n : ℕ} {a : Table} (o : oddOffsets a = true)
    (h : extent (half a) ≤ n) (W : ℕ) (t x : ℝ) :
    Codes W t x (2*n) 0 n (flip n (half a)) (star (a.signal 0 x)) := by
  induction a generalizing n with
  | entry r i =>
    have y := (Codes.const (W:=W) (t:=t) (x:=x) r (-i)).shift n 0
    simpa [Table.signal,Table.wave_entry,half,SpectralCap.flip,Complex.star_def] using y
  | join j a b l r =>
    simp only [oddOffsets,decide_eq_true_eq,Bool.and_eq_true] at o
    simp only [half,extent,max_le_iff] at h
    have g := r o.2 (n:=n-j/2) (by omega)
    have e : Codes W t x (2*n) 0 (n-j/2) (flip (n-j/2) (half b))
        (star (b.signal (0+j) x)) := by
      unfold Codes at g ⊢
      rw [zero_add,signal_zero,star_mul,star_carrier,carrier_zero,mul_one,
        ←mul_assoc,mul_right_comm,←carrier_add,show (2:ℤ)*n + -(j:ℤ) = 2*((n-j/2:ℕ):ℤ) by omega]
      simpa only [carrier_zero,mul_one] using g
    have f := ((l o.1.2 h.1).add e).mono (show max n (n-j/2) ≤ n by omega)
    simpa only [half,SpectralCap.flip,Table.signal,Table.wave_join,star_add] using f

/-- A real trigonometric row encoded at half the full spatial width.
The integer a gives the first physical frequency, normally 0 or 1. -/
def realCode (n a : ℕ) (b : Table) :=
  pairAdd (pairShift (n+a) (asPair (half b))) (flip n (half b))

def realRow (a : ℕ) (b : Table) (x : ℝ) := 2*(b.signal a x).re

theorem spatial {n : ℕ} {b : Table} (o : oddOffsets b = true)
    (h : extent (half b) ≤ n) (a W : ℕ) (t x : ℝ) :
    Codes W t x (2*n+a) 0 (2*n+a) (realCode n a b) (realRow a b x:ℂ) := by
  have u := ((positive o W t x).shift (n+a) 0).mono
    (show extent (half b)+(n+a) ≤ 2*n+a by omega)
  have v := (negative o h W t x).mono (show n ≤ 2*n+a by omega)
  have l : Codes W t x (2*n+a) 0 (2*n+a)
      (pairShift (n+a) (asPair (half b))) (b.signal a x) := by
    unfold Codes
    rw [signal_zero,carrier_zero,mul_one,←mul_assoc,←carrier_add,
      show (2:ℤ)*n+a+a = 2*((n+a:ℕ):ℤ) by omega]
    simpa only [Codes,carrier_zero,zero_add,mul_zero,add_zero,mul_one,Nat.cast_zero] using u
  have r : Codes W t x (2*n+a) 0 (2*n+a)
      (flip n (half b)) (star (b.signal a x)) := by
    unfold Codes
    rw [signal_zero,star_mul,star_carrier,carrier_zero,mul_one,←mul_assoc,mul_right_comm,←carrier_add,
      add_neg_cancel_right]
    simpa only [Codes,carrier_zero,mul_one] using v
  simpa only [max_self,Complex.star_def,Complex.add_conj,realRow,
    Complex.ofReal_mul,Complex.ofReal_ofNat,realCode] using l.add r

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.negative
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.spatial

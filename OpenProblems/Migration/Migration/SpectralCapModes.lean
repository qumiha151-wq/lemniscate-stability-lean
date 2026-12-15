import Migration.FineFinal
import Migration.ScalarPath

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The table contains only positive frequencies, starting at 1.
All internal offsets must be even. -/
def oddOffsets : Table → Bool
  | .entry _ _ => true
  | .join n a b => decide (n%2 = 0) && oddOffsets a && oddOffsets b

def diff (k : ℤ) : Table → Table
  | .entry r i => .entry (-k*i) (k*r)
  | .join n a b => .join n (diff k a) (diff (k+n) b)

def jet (t : Table) : ℕ → Table
  | 0 => t
  | n+1 => diff 1 (jet t n)

def realPart (t : Table) (x : ℝ) := 2*(t.signal 1 x).re

theorem diff_signal (k : ℤ) (t : Table) : (diff k t).signal k = t.dsignal k := by
  funext x
  induction t generalizing k with
  | entry r i =>
    simp only [diff,Table.signal,Table.dsignal,Table.wave_entry,Int.cast_mul,Int.cast_neg]
  | join n a b h g =>
    simp only [diff,Table.signal,Table.dsignal,Table.wave_join] at h g ⊢
    rw [h,g]

theorem diff_odd (k : ℤ) (t : Table) : oddOffsets (diff k t) = oddOffsets t := by
  induction t generalizing k with
  | entry _ _ => rfl
  | join n a b h g => simp only [diff,oddOffsets,h,g]

theorem jet_odd (t : Table) (n : ℕ) : oddOffsets (jet t n) = oddOffsets t := by
  induction n with
  | zero => rfl
  | succ n h => rw [jet,diff_odd,h]

theorem derivative (t : Table) (x : ℝ) :
    HasDerivAt (realPart t) (realPart (diff 1 t) x) x := by
  unfold realPart
  rw [diff_signal]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Table.signal_deriv 1 t x)).const_mul 2

theorem smooth (t : Table) : ContDiff ℝ ∞ (realPart t) := by
  have g (k : ℤ) (t : Table) : ContDiff ℝ ∞ (t.signal k) := by
    induction t generalizing k with
    | entry r i =>
      rw [show (Table.entry r i).signal k = fun x =>
        ((r:ℂ)+(i:ℂ)*Complex.I)*carrier k x from funext (fun x=>Table.wave_entry ..)]
      unfold carrier
      have v : ContDiff ℝ ∞ (fun y : ℝ => (y:ℂ)) := Complex.ofRealCLM.contDiff
      fun_prop
    | join n a b p q =>
      rw [show (Table.join n a b).signal k = fun x => a.signal k x + b.signal (k+n) x from
        funext (fun x=>Table.wave_join ..)]
      exact (p _).add (q _)
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (g 1 t))

theorem iterated (t : Table) (n : ℕ) :
    iteratedDeriv n (realPart t) = realPart (jet t n) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,jet]
  | succ n h =>
    rw [iteratedDeriv_succ,h,jet]
    exact funext fun x => (derivative _ x).deriv

theorem absolute (t : Table) (x : ℝ) : |realPart t x| ≤ 2*(t.mass:ℝ) := by
  rw [realPart,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (t.signal_norm_le 1 x))
    (by norm_num)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.diff_signal
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.jet_odd
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.derivative
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.iterated
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.absolute

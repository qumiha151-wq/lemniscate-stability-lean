import Migration.BigradedFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Scaled even-frequency trial fields. The constant coefficient in
each spatial table has half weight. -/
abbrev FieldRows (m : ℕ) := Fin (m+1) → Table

def scaleA : ℕ := 4*unit
theorem scale_pos : 0 < (scaleA:ℝ) := by
  rw [scaleA,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_pos (by norm_num) unit_pos

variable {m n : ℕ}

def field (a : FieldRows m) (s x : ℝ) :=
  line (fun j => realRow 0 (a j) x) s / scaleA

def slopeRows (a : FieldRows m) : FieldRows m := fun j => SpectralCap.diff 0 (a j)

theorem realRow_zero (a : Table) (x : ℝ) :
    realRow 0 a x = 2*(a.signal 0 x).re := rfl

theorem row_deriv (a : Table) (x : ℝ) :
    HasDerivAt (realRow 0 a) (realRow 0 (SpectralCap.diff 0 a) x) x := by
  simp only [realRow,Nat.cast_zero,diff_signal]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Table.signal_deriv 0 a x)).const_mul 2

theorem field_deriv (a : FieldRows m) (s x : ℝ) :
    HasDerivAt (field a s) (field (slopeRows a) s x) x := by
  have v (i : Fin m) := (row_deriv (a i.succ) x).const_mul
    (2*pathCheb (i.val+1) (1-2*s))
  exact ((row_deriv (a 0) x).add (HasDerivAt.fun_sum fun i _ => v i)).div_const _

theorem derivative_eq (a : FieldRows m) (s : ℝ) :
    deriv (field a s) = field (slopeRows a) s :=
  funext fun x => (field_deriv a s x).deriv

structure Fits (a : FieldRows m) (n : ℕ) : Prop where
  skip : ∀ j, oddOffsets (a j) = true
  room : ∀ j, extent (half (a j)) ≤ n+1

def code (W n : ℕ) (a : FieldRows m) :=
  column W (fun j => realCode (n+1) 0 (a j))

namespace Fits
variable {a : FieldRows m} (h : Fits a n)
include h

theorem slope : Fits (slopeRows a) n := by
  refine ⟨fun j => ?_,fun j => ?_⟩
  · rw [slopeRows,diff_odd];exact h.skip j
  · rw [slopeRows,diff_extent];exact h.room j

theorem cert (W : ℕ) : Cert W (2*n+2) m (code W n a)
    (fun s x => (scaleA:ℝ)*field a s x) := by
  intro s t x hs
  dsimp only [field,code]
  rw [mul_div_cancel₀ _ scale_pos.ne']
  apply column_value (b:=fun j => realRow 0 (a j) x) _ hs
  intro j
  have y := spatial (h.skip j) (h.room j) 0 W t x
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_zero,
    mul_add,mul_one,add_zero] using y

theorem slope_cert (W : ℕ) : Cert W (2*n+2) m (code W n (slopeRows a))
    (fun s x => (scaleA:ℝ)*deriv (field a s) x) := by
  simp_rw [derivative_eq]
  exact h.slope.cert W

end Fits

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.field_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fits.cert
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Fits.slope_cert

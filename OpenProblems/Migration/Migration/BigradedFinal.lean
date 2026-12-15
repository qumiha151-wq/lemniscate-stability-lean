import Migration.BigradedCert

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Room
variable {p : Arc} {n m : ℕ} (r : Room p n m)
include r

theorem spatial_jet (W j : ℕ) : Cert W (2*n+1) m (rawCode W n m j p)
    (fun s x => 4*p.row j s x) := fun _ _ x h => r.raw h W j x

theorem time_jet (W j : ℕ) : Cert W (2*n+1) m (rateCode W n m j p)
    (fun s x => 4*rawRate p j s x) := fun _ _ x h => r.speed h W j x

theorem spatial_scaled (W j : ℕ) : Cert W (2*n+1) m (rawCode W n m j p)
    (fun s x => (4*unit:ℝ)*iteratedDeriv j (p.pure s) x) := by
  have e (s x : ℝ) : (4*unit:ℝ)*iteratedDeriv j (p.pure s) x = 4*p.row j s x := by
    rw [p.row_eq]
    field_simp [unit_pos.ne']
  simp_rw [e]
  exact r.spatial_jet W j

theorem speed_scaled (W : ℕ) : Cert W (2*n+1) m (rateCode W n m 0 p)
    (fun s x => (4*unit:ℝ)*deriv (fun u => p.pure u x) s) := by
  have e (s x : ℝ) : (4*unit:ℝ)*deriv (fun u => p.pure u x) s = 4*rawRate p 0 s x := by
    have t : HasDerivAt (fun u => p.pure u x) (rawRate p 0 s x / unit) s :=
      (time_deriv p 0 s x).div_const _
    rw [t.deriv]
    field_simp [unit_pos.ne']
  simp_rw [e]
  exact r.time_jet W 0

end Room

def data {m : ℕ} (a : Fin (m+1) → ℤ) : ℝ → ℝ :=
  line (fun i => (a i:ℝ))

def numbers {m : ℕ} (a : Fin (m+1) → ℤ) := fun i => pairScalar (a i)

theorem numeral (W : ℕ) {m : ℕ} (a : Fin (m+1) → ℤ) :
    Cert W 0 m (column W (numbers a)) (fun s _ => data a s) := by
  intro s t x h
  rw [Nat.cast_zero]
  apply column_value (b:=fun i => (a i:ℝ)) _ h
  intro i
  rw [Complex.ofReal_intCast]
  exact Codes.scalar _

theorem numeral_speed (W : ℕ) {m : ℕ} (a : Fin (m+1) → ℤ) :
    Cert W 0 m (columnSpeed W (numbers a)) (fun s _ => deriv (data a) s) := by
  intro s t x h
  dsimp only [data]
  rw [(line_deriv _ _).deriv,Nat.cast_zero]
  apply column_speed (b:=fun i => (a i:ℝ)) _ h
  intro i
  rw [Complex.ofReal_intCast]
  exact Codes.scalar _

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Room.spatial_scaled
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Room.speed_scaled
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.numeral
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.numeral_speed

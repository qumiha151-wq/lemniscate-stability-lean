import Migration.TimeCalcFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ} (p : Piece n m) (e : Errors) (δ k : ℚ)

def j := (e.j.cap:ℚ)/scaleA^2+2^11*δ
def d := (e.d.cap:ℚ)/scaleA^2+2^22*δ
def h := (e.h.cap:ℚ)/(2*scaleA^2)+2^22*δ
def z := (e.z.cap:ℚ)/(4*2^50*scaleA^2)+(1+Time.duration p*(1+2^36))*δ
def tol := h e δ + j e δ*(2*k^2+j e δ)/2

theorem d_eq : (d e δ:ℝ) = (p.residuals e (δ:ℝ)).d := by
  simp only [d,Piece.residuals,Errors.slope]
  push_cast
  rfl

theorem z_eq : (z p e δ:ℝ) = (p.residuals e (δ:ℝ)).z := by
  simp only [z,Piece.residuals,Errors.force]
  push_cast
  rw [Time.duration_eq]

theorem tol_eq : (tol e δ k:ℝ) = (p.residuals e (δ:ℝ)).tol k := by
  simp only [tol,j,h,Piece.residuals,Record.tol,tolerance,Errors.square,Errors.stress]
  push_cast
  rfl

def basic (ε : ℚ) := decide (0 < k ∧
    Time.duration p * tol e δ k ≤ 1/10^12 ∧
    z p e δ + Time.duration p*k*(16*tol e δ k+5/4*d e δ) ≤ ε)

theorem basic_spec {ε : ℚ} (a : basic p e δ k ε = true) :
    0 < (k:ℝ) ∧
    p.S * (p.residuals e (δ:ℝ)).tol k ≤ 1/10^12 ∧
    (p.residuals e (δ:ℝ)).z + p.S*k*(16*(p.residuals e (δ:ℝ)).tol k+
      5/4*(p.residuals e (δ:ℝ)).d) ≤ (ε:ℝ) := by
  simp only [basic,decide_eq_true_eq] at a
  have b := (Rat.cast_le (K:=ℝ)).mpr a.2.1
  have c := (Rat.cast_le (K:=ℝ)).mpr a.2.2
  push_cast at b c
  rw [Time.duration_eq,tol_eq p] at b
  rw [Time.duration_eq,z_eq,tol_eq p,d_eq p] at c
  exact ⟨by exact_mod_cast a.1,b,c⟩

def lower := 8*(Time.lo p.μ:ℚ)/(scaleA:ℚ)^2

theorem lower_bound {s : ℝ} (hs : s ∈ Icc 0 1) : (lower p:ℝ) ≤ p.M s := by
  rw [lower,Piece.M]
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Time.box p.μ hs).1
    (by norm_num)) (sq_nonneg _)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.d_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.z_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.tol_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.basic_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Budget.lower_bound

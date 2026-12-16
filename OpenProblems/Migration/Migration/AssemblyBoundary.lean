import Migration.TimeCalcFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Equality of the actual balanced trees, including every frequency. -/
def same : Table → Table → Bool
  | .entry r i,.entry s j => decide (r=s ∧ i=j)
  | .join n a b,.join m c d => decide (n=m) && same a c && same b d
  | _,_ => false

theorem same_eq (t u : Table) : same t u = true ↔ t=u := by
  induction t generalizing u with
  | entry r i => cases u <;> simp [same]
  | join n a b l r => cases u <;> simp [same,l,r,and_assoc]

structure Boundary where
  t : Table
  r : ℤ
  z : ℤ

namespace Boundary

def radius (x : Boundary) := (x.r:ℝ)/Time.base
def height (x : Boundary) := (x.z:ℝ)/Time.base
def angle (x : Boundary) (c y : ℝ) :=
  realPart x.t y/unit - c*Real.sin y - Real.pi/2

def agrees (x : Boundary) (p : Table) (f : Time.Frame) (v : ℤ) :=
  same x.t p && decide (x.r=Time.value f.r v) && decide (x.z=Time.value f.z v)

theorem agreement {x : Boundary} {p : Table} {f : Time.Frame} {v : ℤ}
    (h : x.agrees p f v = true) :
    x.t=p ∧ x.radius=(Time.point f.r Time.base v:ℝ) ∧
    x.height=(Time.point f.z Time.base v:ℝ) := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,same_eq] at h
  simp only [radius,height,Time.point,h.1.1,h.1.2,h.2,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_intCast,and_self]

end Boundary

def cap (i : ℕ) := ((slot i).2:ℚ)/64
def quota (i : ℕ) := (1:ℚ)/2^bits i
def correction (a : ℝ) (i : ℕ) := if i=453 then a-Seed.Fine.alpha else 0
def error (i : ℕ) : ℚ := if i=453 then 1/2^210 else 0

theorem cap_eq (i : ℕ) : (cap i:ℝ) = K i := by simp [cap,K]

theorem quota_eq (i : ℕ) : (quota i:ℝ) = limit i := by simp [quota,limit]

theorem close {a : ℝ} (h : Seed.Root a) (i : ℕ) :
    |correction a i| ≤ (error i:ℝ) := by
  by_cases g : i = 453
  · simp only [correction,error,if_pos g,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
    exact Seed.Fine.enclosure h
  · simp [correction,error,g]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.same_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.Boundary.agreement
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.cap_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.quota_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.close

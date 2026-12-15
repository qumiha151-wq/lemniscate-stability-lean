import Migration.SpectralCapFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Polynomial

/-- Spatial degree i and time degree j occupy the position i + W*j.
The assertion is phrased for every additive test map. This allows
products to be formed before a width restriction is imposed. -/
def Reads (W d : ℕ) (X Y : ℂ) (p : ℤ[X]) (z : ℂ) : Prop :=
  ∀ (L : ℤ[X] →+ ℂ) (u : ℂ),
  (∀ (i j : ℕ), i ≤ d → ∀ a : ℤ,
    L (monomial (i+W*j) a) = (a:ℂ)*X^i*Y^j*u) → L p = z*u

namespace Reads
variable {W d e : ℕ} {p q : ℤ[X]} {X Y z y : ℂ}

theorem mono (h : Reads W d X Y p z) (a : d ≤ e) : Reads W e X Y p z :=
  fun L u g => h L u (fun i j h₁ => g i j (h₁.trans a))

theorem add (h : Reads W d X Y p z) (g : Reads W e X Y q y) :
    Reads W (max d e) X Y (p+q) (z+y) := by
  intro L u t
  rw [map_add,(h.mono (le_max_left d e)) L u t,(g.mono (le_max_right d e)) L u t,add_mul]

theorem neg (h : Reads W d X Y p z) : Reads W d X Y (-p) (-z) := by
  intro L u t
  rw [map_neg,h L u t,neg_mul]

theorem single (i j : ℕ) (a : ℤ) :
    Reads W i X Y (monomial (i+W*j) a) ((a:ℂ)*X^i*Y^j) :=
  fun _ _ t => t i j le_rfl a

theorem scalar (a : ℤ) : Reads W 0 X Y (Polynomial.C a) (a:ℂ) := by
  simpa using (single (W:=W) (X:=X) (Y:=Y) 0 0 a)

theorem shift (i j : ℕ) : Reads W i X Y (Polynomial.X^(i+W*j) : ℤ[X]) (X^i*Y^j) := by
  simpa only [monomial_one_right_eq_X_pow,Int.cast_one,one_mul] using
    (single (W:=W) (X:=X) (Y:=Y) i j 1)

theorem mul (h : Reads W d X Y p z) (g : Reads W e X Y q y) :
    Reads W (d+e) X Y (p*q) (z*y) := by
  intro L u t
  let A : ℤ[X] →+ ℂ := ⟨⟨fun f => L (f*q),by simp⟩,fun f f' => by simp [add_mul]⟩
  change A p = _
  rw [mul_assoc]
  apply h
  intro i j hi a
  let m := monomial (i+W*j) a
  let B : ℤ[X] →+ ℂ := ⟨⟨fun f => L (m*f),by simp⟩,fun f f' => by simp [mul_add]⟩
  change B q = _
  rw [show (a:ℂ)*X^i*Y^j*(y*u) = y*((a:ℂ)*X^i*Y^j*u) by ring]
  apply g
  intro k l hk b
  change L (monomial (i+W*j) a * monomial (k+W*l) b) = _
  rw [monomial_mul_monomial,show i+W*j+(k+W*l) = i+k+W*(j+l) by ring,
    t (i+k) (j+l) (Nat.add_le_add hi hk),Int.cast_mul,pow_add,pow_add]
  ring

end Reads

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Reads.scalar
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Reads.shift
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Reads.mul

import Migration.TimeDataRegular

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ}

structure Sample (p : Piece n m) where
  q : Coeff (p.a.tail.length+1)
  v : Coeff (p.a.tail.length+1)
  w : Coeff (p.a.tail.length+1)
  t : Coeff (p.a.tail.length+1)

namespace Sample
variable {p : Piece n m} (b : Sample p)

def consistent := sample p.a 0 b.q && sample p.a 1 b.v && sample p.a 2 b.w && sample p.a 3 b.t

def test (δ : ℚ) := b.consistent &&
  decide ((spread b.q:ℚ) < |(b.q 0:ℚ)| ∨ (spread b.v:ℚ)+unit*δ < |(b.v 0:ℚ)|) &&
  decide (size b.q ≤ 3*(unit:ℤ))

structure Good (δ : ℝ) : Prop where
  q : sample p.a 0 b.q = true
  v : sample p.a 1 b.v = true
  w : sample p.a 2 b.w = true
  t : sample p.a 3 b.t = true
  away : (spread b.q:ℝ) < |(b.q 0:ℝ)| ∨ (spread b.v:ℝ)+unit*δ < |(b.v 0:ℝ)|
  size : Time.size b.q ≤ 3*(unit:ℤ)

theorem good {δ : ℚ} (a : b.test δ = true) : b.Good (δ:ℝ) := by
  simp only [test,consistent,Bool.and_eq_true,decide_eq_true_eq] at a
  refine ⟨a.1.1.1.1.1,a.1.1.1.1.2,a.1.1.1.2,a.1.1.2,?_,a.2⟩
  rcases a.1.2 with h|h
  · exact Or.inl (by simpa using (Rat.cast_lt (K:=ℝ)).mpr h)
  · exact Or.inr (by simpa using (Rat.cast_lt (K:=ℝ)).mpr h)

namespace Good
variable {b} {δ : ℝ} (a : b.Good δ)
include a

theorem regular {c : ℝ} (sz : 0 < p.S) (o : p.a.odd) (sh : p.Shift c δ) :
    p.Regular c := Time.regular sz o sh a.q a.v a.away

theorem phase (s : ℝ) : p.ang s 0 = eval b.q unit s := by
  simpa only [Piece.q,iteratedDeriv_zero] using jet_value (p:=p) a.q s

theorem bound {s : ℝ} (h : s ∈ Icc 0 1) : |p.ang s 0| ≤ 3 := by
  rw [a.phase,eval,abs_div,abs_of_pos unit_pos,div_le_iff₀ unit_pos]
  exact (total b.q h).trans (by exact_mod_cast a.size)

end Good
end Sample

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Sample.good
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Sample.Good.regular
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Sample.Good.phase
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Sample.Good.bound

import Migration.DiscountRoute
import Migration.ClockworkPeakBridge

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open LocalRate

/-- A finite-series specialization. An unrestricted continuous-in-time
alternative is Reference.crossing, with the two tests in Errors. -/
structure PolynomialTest (F : ℕ → AngularPiece) (k : ℕ → ℝ) (A : ℕ → Series) : Prop where
  real_form : ∀ i ≤ 453, ∀ s x, (F i).f s x = realVal (A i) (1-2*s/(F i).S) x + Real.pi
  deg : ∀ i ≤ 453, ∀ z ∈ loadS (F i).S (A i), z.1 ≤ 80
  bound : ∀ i ≤ 453, moment (loadS (F i).S (A i)) ≤ quota (path F) k i ^ 2

variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {a : ℝ} {A : ℕ → Series}

theorem PolynomialTest.errors (t : PolynomialTest F k A) (h : Reference F k a) :
    Errors F k := by
  constructor
  · intro i hi
    exact (defect_moment (t.real_form i hi)).trans_le (t.bound i hi)
  · intro i hi s hs
    exact defect_peak (h.qp i hi) (t.deg i hi) (t.bound i hi) (t.real_form i hi) s hs

theorem PolynomialTest.crossing (t : PolynomialTest F k A) (h : Reference F k a) :
    ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ x, 1/100 ≤ (B.position 0 x).im) ∧ ∀ x, (B.position T x).im < -(1/1000) :=
  h.crossing (t.errors h)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.PolynomialTest.errors
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.PolynomialTest.crossing

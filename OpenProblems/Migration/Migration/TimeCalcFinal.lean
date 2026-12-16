import Migration.TimeCalcMotion

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def duration {m n : ℕ} (p : Piece n m) := (p.d:ℚ)/2^50
theorem duration_eq {m n : ℕ} (p : Piece n m) : (duration p:ℝ) = p.S := by
  simp only [duration,Piece.S,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]

namespace Frame
variable {m n : ℕ} {p : Piece n m} (x : Frame) (a : Sample p) (δ : ℚ)

def heightTest : Bool :=
  let f := x.heightError a
  let d := duration p
  f.fits && decide (f.cost+d*15*a.cap*(1/10^9)+d*15*2^28*δ ≤ 6/10^7)

def test : Bool :=
  x.turnsTest a && inside x.r && (x.sizeError p).test (5/10^11) && x.heightTest a δ

variable {x a δ}

theorem inputs (h : a.Good (δ:ℝ)) (t : x.test a δ = true) :
    Spin.Inputs p (δ:ℝ) (read x.r) (read x.z) (read x.u) (read x.v) (a.cap:ℝ) := by
  simp only [test,heightTest,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨rotation h t.1.1.1,smooth _ _,smooth _ _,fun _ hs => band t.1.1.2 hs,
    fun _ hs => ?_,fun _ hs => h.charge hs,fun _ hs => ?_⟩
  · simpa using (x.size_spec p).bound t.1.2 hs
  · have e := (Rat.cast_le (K:=ℝ)).mpr t.2.2
    push_cast at e
    rw [duration_eq] at e
    exact (add_le_add (add_le_add ((x.height_spec h).cap t.2.1 hs) le_rfl) le_rfl).trans e

theorem scalar (h : a.Good (δ:ℝ)) (t : x.test a δ = true) :
    p.Scalar (δ:ℝ) (read x.r) (read x.z) := (inputs h t).scalar

end Frame

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.duration_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Frame.inputs
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Frame.scalar

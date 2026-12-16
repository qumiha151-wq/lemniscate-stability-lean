import Migration.TimeDataFinal
import Migration.CompactTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A single real time polynomial, with an integer denominator.
Each operation defines its own numerator and degree. -/
structure Block where
  m : ℕ
  d : ℕ
  code : StatsPair

namespace Block
def bits : ℕ := 3071
def radixBits := bits+1

def Models (a : Block) (f : ℝ → ℝ) : Prop :=
  0 < (a.d:ℝ) ∧ ∃ p : Pair, summaryPair radixBits p = a.code ∧
    Cert 1 0 a.m p (fun s _ => (a.d:ℝ)*f s)

def fits (a : Block) : Bool := Lane.ok bits a.code

def cost (a : Block) : ℚ :=
  ((Compact.charge bits a.code.1+Compact.charge bits a.code.2:ℕ):ℚ) / a.d

def test (a : Block) (e : ℚ) : Bool :=
  a.fits && decide (a.cost ≤ e)

variable {a : Block} {f : ℝ → ℝ}

theorem Models.cap (h : a.Models f) (b : a.fits = true) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |f s| ≤ (a.cost:ℝ) := by
  obtain ⟨d,p,r,c⟩ := h
  have z : admissible bits p = true := by rw [admissible,show bits+1=radixBits from rfl,r];exact b
  have v := c.uniform (by decide) z hs 0
  change |(a.d:ℝ)*f s| ≤ (Lane.total bits (summaryPair radixBits p):ℝ) at v
  rw [r,abs_mul,abs_of_pos d,mul_comm] at v
  rw [cost,Compact.charge_eq,Compact.charge_eq,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact (le_div_iff₀ d).mpr v

theorem Models.bound (h : a.Models f) {e : ℚ} (b : a.test e = true) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |f s| ≤ (e:ℝ) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at b
  exact (h.cap b.1 hs).trans (Rat.cast_le.mpr b.2)

theorem Models.congr (h : a.Models f) {g : ℝ → ℝ} (e : ∀ s, f s = g s) : a.Models g :=
  (funext e : f = g) ▸ h
end Block

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.cap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.congr

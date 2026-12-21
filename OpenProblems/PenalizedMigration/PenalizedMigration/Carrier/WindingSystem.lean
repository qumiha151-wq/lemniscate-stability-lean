import PenalizedMigration.Carrier.WindingMode

/-! # The coupled Fourier equation for an arbitrary real angle increment -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 1700000
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}

def slope (m : ℝ) (x : Spectrum h) := Field.tangentRate x + bias h m
def squareK (m : ℝ) (x : Spectrum h) := product (slope m x) (slope m x)
def strain (m : ℝ) (x : Spectrum h) :=
  product (Field.secondRate x) (Field.secondRate x) +
    (-1/2:ℝ) • product (squareK m x) (squareK m x)
def unforced (m : ℝ) (x : Spectrum h) :=
  (-(5/2):ℝ) • product (squareK m x) (Field.secondRate x) +
    product (slope m x) (Field.primitive (strain m x))
def correction (m : ℝ) (x : Spectrum h) :=
  Field.secondRate x + product (slope m x) (Field.primitive (squareK m x))
def loss (m : ℝ) (z : State h) :=
  strain m z.1 + product (meanSpec z.2) (squareK m z.1)
def drive (m : ℝ) (z : State h) :=
  unforced m z.1 + product (meanSpec z.2) (correction m z.1)
def scalar (m : ℝ) (z : State h) :=
  (-2:ℝ) • product (meanSpec z.2) (meanSpec (loss m z))
def model (m : ℝ) (z : State h) : State h := (drive m z,scalar m z)

theorem law (h m : ℝ) : Law (drive (h:=h) m) ∧ Law (scalar (h:=h) m) := by
  have v := ((Law.one h).mult firstSymbol firstSmall (by intro n; simp [firstSymbol]; ring)).add
    (bias_law m h)
  have w := (Law.one h).mult secondSymbol secondSmall (by intro n; simp [secondSymbol])
  have pr (n : ℤ) : conj (primitiveSymbol (-n)) = primitiveSymbol n := by simp [primitiveSymbol]
  have ke (n : ℤ) : conj (keep (-n)) = keep n := by simp [keep,apply_ite (starRingEnd ℂ)]
  have a := (Law.two h).mult keep keep_small ke
  have b := v.mul v
  have s := (w.mul w).add ((b.mul b).smul (-1/2))
  have j := ((b.mul w).smul (-(5/2))).add (v.mul (s.mult primitiveSymbol primitiveSmall pr))
  have q := w.add (v.mul (b.mult primitiveSymbol primitiveSmall pr))
  exact ⟨j.add (a.mul q),(a.mul ((s.add (a.mul b)).mult keep keep_small ke)).smul (-2)⟩

theorem model_smooth (h m : ℝ) : ContDiff ℝ ∞ (model (h:=h) m) :=
  (law h m).1.smooth.prodMk (law h m).2.smooth

theorem model_instant (h m : ℝ) : Instant (model (h:=h) m) :=
  (law h m).1.join (law h m).2

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.law
#print axioms MigrationGeometry.Carrier.Winding.model_smooth
#print axioms MigrationGeometry.Carrier.Winding.model_instant

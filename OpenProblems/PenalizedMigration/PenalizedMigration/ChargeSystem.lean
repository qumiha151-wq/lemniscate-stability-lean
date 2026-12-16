import PenalizedMigration.ChargeLaw

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ}

def keep (n : ℤ) : ℂ := if n=0 then 1 else 0

theorem keep_small (n : ℤ) : ‖keep n‖ ≤ 1 := by
  unfold keep
  split <;> simp

def meanSpec (x : Spectrum h) := multiplier keep keep_small x

def square (x : Spectrum h) := product (Field.tangentRate x) (Field.tangentRate x)

def perturbation (x : Spectrum h) :=
  Field.secondRate x + product (Field.tangentRate x) (Field.primitive (square x))

def totalLoss (z : State h) :=
  Field.stressSpectrum z.1 + product (meanSpec z.2) (square z.1)

def phaseForce (z : State h) :=
  angleRhs z.1 + product (meanSpec z.2) (perturbation z.1)

def chargeForce (z : State h) :=
  (-2:ℝ) • product (meanSpec z.2) (meanSpec (totalLoss z))

/-- The second state records the dimensionless coefficient μ = λρ²
in its constant mode. At μ = 0 the first component is the free flow. -/
def system (z : State h) : State h := (phaseForce z,chargeForce z)

theorem laws (h : ℝ) : Law (phaseForce (h:=h)) ∧ Law (chargeForce (h:=h)) := by
  have v := (Law.one h).mult firstSymbol firstSmall (by intro n;simp [firstSymbol];ring)
  have w := (Law.one h).mult secondSymbol secondSmall (by intro n;simp [secondSymbol])
  have pr (n : ℤ) : conj (primitiveSymbol (-n))=primitiveSymbol n := by simp [primitiveSymbol]
  have ke (n : ℤ) : conj (keep (-n))=keep n := by simp [keep,apply_ite (starRingEnd ℂ)]
  have a := (Law.two h).mult keep keep_small ke
  have b := v.mul v
  have s := (w.mul w).add ((b.mul b).smul (-1/2))
  have p := ((b.mul w).smul (-(5/2))).add (v.mul (s.mult primitiveSymbol primitiveSmall pr))
  have q := w.add (v.mul (b.mult primitiveSymbol primitiveSmall pr))
  exact ⟨p.add (a.mul q),(a.mul ((s.add (a.mul b)).mult keep keep_small ke)).smul (-2)⟩

theorem smooth_system (h : ℝ) : ContDiff ℝ ∞ (system (h:=h)) :=
  (laws h).1.smooth.prodMk (laws h).2.smooth

theorem instant_system (h : ℝ) : Instant (system (h:=h)) :=
  (laws h).1.join (laws h).2

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.laws
#print axioms MigrationGeometry.RestartDuhamel.Charge.smooth_system
#print axioms MigrationGeometry.RestartDuhamel.Charge.instant_system

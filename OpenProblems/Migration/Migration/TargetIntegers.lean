import Migration.TargetTables

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def odePair : Pair :=
  pairAdd (pairAdd (pairShift 500 (pairScale (2^89) (angularDerivative 144 tan)))
    (pairNeg (pairMul (baseSymbol data) (asPair tan)))) (pairNeg (asPair odeRes))

def capPair : Pair :=
  pairAdd (pairAdd (pairScale (-(2^51)) (pairAdd (asPair tan) (asPair conjTan)))
    (pairShift 104 (pairAdd
      (pairMul (angularDerivative 20 fac) (asPair conjFac))
      (pairMul (asPair fac) (angularDerivative 20 conjFac)))))
    (pairNeg (asPair capRes))

private def odePacked : StatsPair :=
  plusPair (plusPair (shiftPair 192 500 (scalePair (2^89) (directDeriv 192 144 tan)))
    (minusPair (timesPair (summaryPair 192 (baseSymbol data)) (directPair 192 tan))))
    (minusPair (directPair 192 odeRes))

private def capPacked : StatsPair :=
  plusPair (plusPair (scalePair (-(2^51)) (plusPair (directPair 192 tan) (directPair 192 conjTan)))
    (shiftPair 192 104 (plusPair
      (timesPair (directDeriv 192 20 fac) (directPair 192 conjFac))
      (timesPair (directPair 192 fac) (directDeriv 192 20 conjFac)))))
    (minusPair (directPair 192 capRes))

private theorem vanish (p : Pair) (s : StatsPair) (eq : summaryPair 192 p = s)
    (hr : s.1.cap < 2^192) (hi : s.2.cap < 2^192) (zr : s.1.val=0) (zi : s.2.val=0) :
    p.1.poly=0 ∧ p.2.poly=0 := by
  have a : summary 192 p.1=s.1 := congrArg Prod.fst eq
  have b : summary 192 p.2=s.2 := congrArg Prod.snd eq
  exact ⟨zero_of_summary _ 192 (by rw [a];exact hr) (by rw [a];exact zr),
    zero_of_summary _ 192 (by rw [b];exact hi) (by rw [b];exact zi)⟩

theorem ode_zero : odePair.1.poly=0 ∧ odePair.2.poly=0 := by
  apply vanish odePair odePacked
  · simp only [odePair,summaryPair_add,summaryPair_neg,summaryPair_mul,summaryPair_shift,
      summaryPair_scale,asPair_direct,angular_direct,odePacked]
  all_goals decide +kernel

theorem cap_zero : capPair.1.poly=0 ∧ capPair.2.poly=0 := by
  apply vanish capPair capPacked
  · simp only [capPair,summaryPair_add,summaryPair_neg,summaryPair_mul,summaryPair_shift,
      summaryPair_scale,asPair_direct,angular_direct,capPacked]
  all_goals decide +kernel

theorem ode_bound : odeRes.mass * 10^8 ≤ 2^141 := by decide +kernel
theorem cap_bound : capRes.mass * 20000 ≤ 2^104 := by decide +kernel

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.ode_zero
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.cap_zero
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.ode_bound
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.cap_bound

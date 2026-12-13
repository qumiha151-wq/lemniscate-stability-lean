import Migration.FactorPacking
import Migration.FactorMirror

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open GeometricRate ExactInitial.Packed
namespace Fejer


def reality (g : Table) := passed (diff (pack g) (pack (mirror 128 g)))
def tangentTest (g w r : Table) :=
  passed (diff (diff (shiftPair 176 64 (scalePair (2^50) (prime w)))
    (timesPair (iStats (prime g)) (pack w))) (pack r))
def squareTest (z a : Table) :=
  passed (diff (timesPair (pack z) (pack (mirror 128 z))) (shiftPair 176 64 (pack a)))
def slopeTest (a w v : Table) :=
  passed (diff (diff (scalePair 2 (iStats (prime a)))
    (scalePair (2^50) (diff (pack w) (pack (mirror 128 w))))) (pack v))

private theorem shifted (t : Table) (x : ℝ) :
    carrier (-64) x * pairValue (asPair t) x = t.signal (-64) x := Table.asPair_value _ _ _

private theorem dx (t : Table) (x : ℝ) :
    carrier (-64) x * pairValue (angularDerivative 64 t) x = t.dsignal (-64) x := by
  simpa using Table.derivative_value 64 t x

private theorem neg_split (x : ℝ) : carrier (-128) x = carrier (-64) x * carrier (-64) x := by
  rw [←carrier_add]; norm_num

private theorem inverse (x : ℝ) : carrier (-64) x * carrier 64 x = 1 := by
  rw [←carrier_add]; norm_num

theorem real_signal (g : Table) (size : maxShift g ≤ 128) (h : reality g = true) (x : ℝ) :
    g.signal (-64) x = star (g.signal (-64) x) := by
  have ok : valid (sub (asPair g) (asPair (mirror 128 g))) = true := by
    rw [valid,reduce_sub,reduce_base,reduce_base]; exact h
  have eq := vanish ok x
  rw [sub_value,sub_eq_zero] at eq
  apply Eq.trans (b := (mirror 128 g).signal (-64) x)
  · rw [← shifted g,eq,shifted]
  simpa using mirror_signal 64 g size x

theorem tangent_identity (g w r : Table) (h : tangentTest g w r = true) (x : ℝ) :
    (2:ℂ)^50 * w.dsignal (-64) x - Complex.I*g.dsignal (-64) x*w.signal (-64) x =
      r.signal (-128) x := by
  have ok : valid (sub (sub (pairShift 64 (pairScale (2^50) (angularDerivative 64 w)))
      (pairMul (turn (angularDerivative 64 g)) (asPair w))) (asPair r)) = true := by
    simp only [valid,reduce_sub,reduce_mul,reduce_shift,reduce_scale,reduce_turn,reduce_base,reduce_der]
    exact h
  have eq := vanish ok x
  simp only [sub_value,value_pairShift,value_pairScale,turn_value,value_pairMul,sub_eq_zero,
    Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat] at eq
  rw [← Table.asPair_value (-128),← eq,neg_split,← dx,← dx,← shifted]
  linear_combination -(2:ℂ)^50 * carrier (-64) x *
    pairValue (angularDerivative 64 w) x * inverse x

theorem square_identity (z a : Table) (size : maxShift z ≤ 128) (h : squareTest z a = true)
    (x : ℝ) : a.signal (-64) x = z.signal (-64) x * star (z.signal (-64) x) := by
  have ok : valid (sub (pairMul (asPair z) (asPair (mirror 128 z)))
      (pairShift 64 (asPair a))) = true := by
    simp only [valid,reduce_sub,reduce_mul,reduce_base,reduce_shift]
    exact h
  have eq := vanish ok x
  simp only [sub_value,value_pairShift,value_pairMul,sub_eq_zero,Nat.cast_ofNat] at eq
  have mir : (mirror 128 z).signal (-64) x = star (z.signal (-64) x) := by
    simpa using mirror_signal 64 z size x
  rw [← mir,← shifted,← shifted,← shifted,mul_mul_mul_comm (carrier (-64) x)
    (pairValue (asPair z) x),eq]
  linear_combination -carrier (-64) x * pairValue (asPair a) x * inverse x

theorem slope_identity (a w v : Table) (size : maxShift w ≤ 128) (h : slopeTest a w v = true)
    (x : ℝ) : (2:ℂ)*Complex.I*a.dsignal (-64) x -
      2^50*(w.signal (-64) x - star (w.signal (-64) x)) = v.signal (-64) x := by
  have ok : valid (sub (sub (pairScale 2 (turn (angularDerivative 64 a)))
      (pairScale (2^50) (sub (asPair w) (asPair (mirror 128 w))))) (asPair v)) = true := by
    simp only [valid,reduce_sub,reduce_scale,reduce_turn,reduce_base,reduce_der]
    exact h
  have eq := vanish ok x
  simp only [sub_value,value_pairScale,turn_value,sub_eq_zero,Int.cast_pow,Int.cast_ofNat] at eq
  have mir : (mirror 128 w).signal (-64) x = star (w.signal (-64) x) := by
    simpa using mirror_signal 64 w size x
  rw [← mir,← shifted v,← eq,← dx,← shifted,← shifted]
  ring

end Fejer

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.real_signal
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.tangent_identity
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.square_identity
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.slope_identity

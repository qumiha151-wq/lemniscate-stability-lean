import Migration.Carrier.LongPeriod.LineMultiplier

/-! # One row formula for both the physical and frozen Jacobi operators -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {z w ξ τ : ℝ}

def row (z : ℝ) (t : ℤ) :=
  (if t = 0 then ((z^4 : ℝ):ℂ) else 0) + Frozen.term z 0 t

theorem row_explicit (z : ℝ) (t : ℤ) :
    row z t = (if t = 0 then ((z^4 : ℝ):ℂ) else 0) +
      (cf 0 jacU t - z * ((z:ℂ) - t) * cf 0 jacV t) := by
  simp only [row,Frozen.term,Frequency.entry,symbol,Int.cast_zero,zero_add,
    Int.cast_sub,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_intCast,
    Complex.ofReal_zero]
  ring

theorem row_cell (ξ : ℝ) (l t : ℤ) :
    row (l+ξ) t = (if t = 0 then Frozen.diagonal ξ l else 0) + Frozen.term ξ l t := by
  unfold row
  have e : (((l:ℝ)+ξ)^4:ℝ) = freq ξ l ^ 4 := ((show Even (4:ℕ) from by decide).pow_abs _).symm
  rw [e]
  unfold Frozen.diagonal Frozen.term Frequency.entry symbol
  simp only [Int.cast_zero,zero_add,Int.cast_sub]
  rw [show (0:ℝ)-t+(l+ξ)=l-t+ξ by ring]

theorem row_total (z : ℝ) : Summable (fun t => ‖row z t‖) := by
  have v := hasSum_ite_eq (0:ℤ) ((z^4:ℝ):ℂ)
  exact (v.summable.add (Frozen.term_sum z 0).of_norm).norm

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.row_cell
#print axioms MigrationGeometry.Carrier.LongPeriod.row_total
#print axioms MigrationGeometry.Carrier.LongPeriod.row_explicit

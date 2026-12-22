import Migration.Carrier.Evolution.RestoreEquation

/-! # Every Fourier row of the physical Jacobi operator including nodes of the eigenfunction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ}

def term (ξ : ℝ) (l m : ℤ) :=
  Frequency.entry (cf 0 jacU) (cf 0 jacV) ξ l m

def diagonal (ξ : ℝ) (l : ℤ) : ℂ := (freq ξ l ^ 4 : ℝ)

theorem term_sum (ξ : ℝ) (l : ℤ) : Summable (fun m => ‖term ξ l m‖) := by
  have r := major_rapid jacU_smooth.fast jacV_smooth.fast
  have v : Summable (major (cf 0 jacU) (cf 0 jacV)) := by simpa using r.summable 0
  exact (v.mul_left ((1+freq ξ l)^2)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => entry_bound ..)

theorem jacobi_row (D : JacobiBasis ξ) (i : D.I) (l : ℤ) :
    HasSum (fun m => term ξ l m * cf ξ (D.F i) (l-m))
      (((D.μ i:ℂ) - diagonal ξ l) * cf ξ (D.F i) l) := by
  obtain ⟨_,_,_,_,_,b,d,r,t⟩ := (D.eigen i).equation
  rw [diagonal,← Complex.ofReal_sub]
  exact b.eigen_row (D.eigen i).twist D.potential D.multiplier d r t l

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.term_sum
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.jacobi_row

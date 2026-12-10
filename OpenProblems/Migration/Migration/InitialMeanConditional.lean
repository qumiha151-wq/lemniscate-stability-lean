import Migration.InitialMeanWitness
import Migration.InitialMeanMass
import Migration.InitialMeanRows
import Migration.InitialMeanRealization
import Migration.ClosureResidualBound

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Packed Packed.Certificate

private theorem signal_rows (t:Table) (k:ℤ) (x:ℝ) :
    t.signal k x=ResidualL2.signal (t.rows k) x := by
  unfold Table.signal Table.wave ResidualL2.signal
  congr 1

/-- Absolute closure correction for the reference angle with all 500 modes
and both dyadic adjustments. -/
theorem discarded_from_polynomial_identities
    (hr:(equation 10000 155 trial residual).1.poly=0)
    (hi:(equation 10000 155 trial residual).2.poly=0) : ‖discarded‖≤1296/(10:ℝ)^36 := by
  let v:=Table.rows (-10500) residual
  apply discarded_of_residual_energy v
  · apply Table.nodup_indices
    decide +kernel
  · have eq:=mean_eq_finite_residual 10000 155 trial residual hr hi
    simpa only [v,signal_rows,show -(↑(10000:ℕ):ℤ)-500= -10500 by decide,
      show (115+155:ℕ)=270 by decide] using eq
  · change ((residual.rows (-10500)).map (fun m=>m.2.1^2+m.2.2^2)).sum=_
    norm_num only [Table.energy_rows,residual_energy,Nat.cast_ofNat]

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.discarded_from_polynomial_identities

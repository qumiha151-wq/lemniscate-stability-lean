import Migration.ContinuationPairing
import Migration.ContinuationBending

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.first_rate (p : PhasePath h θ) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun r => jetEn 1 (θ r)) (-2 * (∫ x in (0:ℝ)..period,
      iteratedDeriv 2 (θ t) x * phaseRate (θ t) x)) t := by
  have eq (u v : ℝ) : (∫ x in (0:ℝ)..period,
      iteratedDeriv 1 (θ u) x * iteratedDeriv 1 (θ v) x) =
      -1*(∫ x in (0:ℝ)..period, θ u x * iteratedDeriv 2 (θ v) x) := by
    have a := jet_parts (p.smooth u) (p.periodic u) (p.smooth v) (p.periodic v) 0 1
    simp only [iteratedDeriv_zero, Nat.reduceAdd] at a
    rw [a]
    ring
  apply (p.en_rate eq ht).congr_deriv
  rw [show (∫ x in (0:ℝ)..period, phaseRate (θ t) x * iteratedDeriv 2 (θ t) x) =
    ∫ x in (0:ℝ)..period, iteratedDeriv 2 (θ t) x * phaseRate (θ t) x from
    intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)]
  ring

theorem PhasePath.second_rate (p : PhasePath h θ) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun r => jetEn 2 (θ r)) (2 * (∫ x in (0:ℝ)..period,
      phaseRate (θ t) x * iteratedDeriv 4 (θ t) x)) t := by
  have eq (u v : ℝ) : (∫ x in (0:ℝ)..period,
      iteratedDeriv 2 (θ u) x * iteratedDeriv 2 (θ v) x) =
      1*(∫ x in (0:ℝ)..period, θ u x * iteratedDeriv 4 (θ v) x) := by
    have a := jet_parts (p.smooth u) (p.periodic u) (p.smooth v) (p.periodic v) 0 3
    have b := jet_parts (p.smooth u) (p.periodic u) (p.smooth v) (p.periodic v) 1 2
    simp only [iteratedDeriv_zero, Nat.reduceAdd] at a b
    rw [a,b,neg_neg,one_mul]
  simpa only [one_mul] using p.en_rate eq ht

/-- Every interior point of a native trajectory satisfies the exact physical
bending dissipation identity, with time differentiated in the native clock. -/
theorem PhasePath.bending_rate (p : PhasePath h θ) {r : ℝ} (hr : 0<r)
    {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun u => jetEn 1 (θ u) / radiusFromPhase r θ u)
      ((-2 * (∫ x in (0:ℝ)..period, (normalRate (θ t) x)^2)) / radiusFromPhase r θ t) t := by
  have rp := metric_positive hr θ t
  apply ((p.first_rate ht).div (p.r_rate r t) rp.ne').congr_deriv
  rw [←phase_bending_identity (p.smooth t) (p.periodic t)]
  field_simp
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.bending_rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.second_rate

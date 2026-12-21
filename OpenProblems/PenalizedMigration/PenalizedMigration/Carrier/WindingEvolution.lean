import PenalizedMigration.Carrier.LiftedRate

/-! # The full angle and dimensionless coefficient solve the strong time equations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
variable {z : State h} {f : ℝ → ℝ} {m μ : ℝ}
  {pf : Function.Periodic f period} {sf : ContDiff ℝ ∞ f}

theorem Solution.derivatives (p : Solution hh m (start (realData f pf sf) μ) z)
    (sm : ∀ t, ContDiff ℝ ∞ (nativePhase hh z.1 t)) {t : ℝ} (ht : t∈Ioo 0 h) :
    (∀ s, HasDerivAt (fun u => nativePhase hh z.1 u s)
      (Charge.rate (angle m (nativePhase hh z.1 t)) (amount hh z t) s) t) ∧
    HasDerivAt (amount hh z) (-2*amount hh z t*Charge.drift (angle m (nativePhase hh z.1 t)) (amount hh z t)) t := by
  let u := projIcc 0 h hh.le t
  obtain ⟨rep,sc⟩ := real_angles (p.real (start_real _ (data_symm f pf sf) μ)) hh t
  constructor
  · let d := realData f pf sf
    have init : Summable (fun n : ℤ => ((n:ℝ)^4/(1+(n:ℝ)^2))*‖d n‖) :=
      phaseData_fourth (fun s => (f s:ℂ)) (fun x => congrArg Complex.ofReal (pf x))
        (Complex.ofRealCLM.contDiff.comp sf)
    obtain ⟨y,fy⟩ := spectrum_fourth hh d z.1 (drive m z) init p.fixed.1
    have jj := Field.spatial_four_jets z.1 y fy u
    have four : iteratedDeriv 4 (reconstructedAngle z.1 u)=Field.field y u := by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero]
      rw [show deriv (reconstructedAngle z.1 u)=_ from funext (fun s => (Field.first_angle_deriv z.1 _ s).deriv),
        show deriv (Field.field (Field.tangentRate z.1) u)=_ from funext (fun s => (Field.second_angle_deriv z.1 _ s).deriv),
        show deriv (Field.field (Field.secondRate z.1) u)=_ from funext (fun s => (jj s).1.deriv)]
      exact funext (fun s => (jj s).2.deriv)
    intro s
    have time := strong_time_rate hh d z.1 y (drive m z) p.fixed.1 fy ht s
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t time).congr_deriv
    exact congrArg Complex.re (drive_field m (sm t) rep sc four s)
  · exact (p.scalar_rate ht).congr_deriv (congrArg Complex.re (scalar_mean m (sm t) rep sc))

theorem Solution.lifted (p : Solution hh m (start (realData f pf sf) μ) z)
    (sm : ∀ t, ContDiff ℝ ∞ (nativePhase hh z.1 t)) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    (∀ s, HasDerivAt (fun u => angle m (nativePhase hh z.1 u) s)
      (Charge.rate (angle m (nativePhase hh z.1 t)) (amount hh z t) s) t) ∧
    HasDerivAt (amount hh z) (-2*amount hh z t*Charge.drift
      (angle m (nativePhase hh z.1 t)) (amount hh z t)) t := by
  obtain ⟨i,j⟩ := p.derivatives sm ht
  exact ⟨fun s => (i s).add_const (m*s),j⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Solution.derivatives
#print axioms MigrationGeometry.Carrier.Winding.Solution.lifted

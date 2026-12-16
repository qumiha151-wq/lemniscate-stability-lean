import PenalizedMigration.ChargeStrong
import PenalizedMigration.ChargeNative
import PenalizedMigration.ChargeRegular
import PenalizedMigration.ChargeForcing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {hh : 0<h} {z : State h} {f : ℝ → ℝ} {m : ℝ}
  {pf : Function.Periodic f period} {sf : ContDiff ℝ ∞ f}

theorem Solves.initial (p : Solves hh (start (realData f pf sf) m) z) :
    nativePhase hh z.1 0 = f ∧ amount hh z 0 = m := by
  have i : (0:ℝ)∈Icc 0 h := ⟨le_rfl,hh.le⟩
  have q : reconstructedAngle z.1 ⟨0,i⟩ = (fun s => (f s:ℂ)) := by
    symm
    exact Field.angle_of_weighted_coeff _ _ _ (Complex.continuous_ofReal.comp sf.continuous)
      (fun s => congrArg Complex.ofReal (pf s)) (fun n => p.first n)
  constructor
  · funext s
    rw [nativePhase,projIcc_of_mem hh.le i,q];rfl
  · rw [amount,p.scalar _ i,start_zero,mode,intervalIntegral.integral_same,add_zero]
    rfl

theorem Solves.derivatives (p : Solves hh (start (realData f pf sf) m) z)
    (sm : ∀ t, ContDiff ℝ ∞ (nativePhase hh z.1 t)) {t : ℝ} (ht : t∈Ioo 0 h) :
    (∀ s, HasDerivAt (fun u => nativePhase hh z.1 u s)
      (rate (nativePhase hh z.1 t) (amount hh z t) s) t) ∧
    HasDerivAt (amount hh z) (-2*amount hh z t*drift (nativePhase hh z.1 t) (amount hh z t)) t := by
  let u := projIcc 0 h hh.le t
  let a := nativePhase hh z.1 t
  have ss : ContDiff ℝ 4 a := (sm t).of_le (by decide)
  obtain ⟨rep,sc⟩ := real_angles (p.real (start_real _ (data_symm f pf sf) m)) hh t
  constructor
  · let d := realData f pf sf
    have init : Summable (fun n : ℤ => ((n:ℝ)^4/(1+(n:ℝ)^2))*‖d n‖) :=
      phaseData_fourth (fun s => (f s:ℂ)) (fun x => congrArg Complex.ofReal (pf x))
        (Complex.ofRealCLM.contDiff.comp sf)
    obtain ⟨y,fy⟩ := spectrum_fourth hh d z.1 (phaseForce z) init p.fixed.1
    have jj := Field.spatial_four_jets z.1 y fy u
    have four : iteratedDeriv 4 (reconstructedAngle z.1 u)=Field.field y u := by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero]
      rw [show deriv (reconstructedAngle z.1 u)=_ from funext (fun s => (Field.first_angle_deriv z.1 _ s).deriv),
        show deriv (Field.field (Field.tangentRate z.1) u)=_ from funext (fun s => (Field.second_angle_deriv z.1 _ s).deriv),
        show deriv (Field.field (Field.secondRate z.1) u)=_ from funext (fun s => (jj s).1.deriv)]
      exact funext (fun s => (jj s).2.deriv)
    intro s
    have time := strong_time_rate hh d z.1 y (phaseForce z) p.fixed.1 fy ht s
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t time).congr_deriv
    exact congrArg Complex.re (phase_field z u a (amount hh z t) ss rep sc y four s)
  · exact (p.scalar_rate ht).congr_deriv (congrArg Complex.re (charge_zero z u a (amount hh z t) ss rep sc))

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Solves.initial
#print axioms MigrationGeometry.RestartDuhamel.Charge.Solves.derivatives

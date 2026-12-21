import PenalizedMigration.Carrier.WindingParameter

/-! # Initial trace of the periodic angle remainder and the scalar coefficient equation -/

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
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}

theorem Solution.first (p : Solution hh m d z) (n : ℤ) :
    z.1 n ⟨0,le_rfl,hh.le⟩ = d.1 n := by
  have e := congrArg (fun x : Spectrum h => x n ⟨0,le_rfl,hh.le⟩) p.fixed.1.symm
  change _=(Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d.1 n+(1+(n:ℝ)^2:ℝ) • RestartDuhamel.mode n _ 0 at e
  simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,RestartDuhamel.mode,
    intervalIntegral.integral_same,smul_zero,add_zero] using e

theorem Solution.value (p : Solution hh m d z) (t : ℝ) (ht : t ∈ Icc 0 h) :
    z.2 0 (projIcc 0 h hh.le t) = d.2 0 +
      RestartDuhamel.mode 0 (IccExtend hh.le (scalar m z 0)) t := by
  rw [projIcc_of_mem hh.le ht]
  have e := congrArg (fun x : Spectrum h => x 0 ⟨t,ht⟩) p.fixed.2.symm
  change _=(Real.exp (-t*((0:ℤ):ℝ)^4):ℂ)*d.2 0+
    (1+((0:ℤ):ℝ)^2:ℝ) • RestartDuhamel.mode (((0:ℤ):ℝ)) (IccExtend hh.le (scalar m z 0)) t at e
  simpa using e

theorem Solution.scalar_rate (p : Solution hh m d z) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (amount hh z) (scalar m z 0 (projIcc 0 h hh.le t)).re t := by
  let g := IccExtend hh.le (scalar m z 0)
  have cg : Continuous g := continuous_IccExtend_iff.mpr (scalar m z 0).continuous
  have md : HasDerivAt (fun u => d.2 0 + RestartDuhamel.mode 0 g u) (g t) t := by
    simpa using (mode_deriv 0 cg t).const_add (d.2 0)
  have ad : HasDerivAt (fun u => z.2 0 (projIcc 0 h hh.le u)) (g t) t := by
    apply md.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact p.value u (Ioo_subset_Icc_self hu)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ ad

variable {f : ℝ → ℝ} {μ : ℝ} {pf : Function.Periodic f period} {sf : ContDiff ℝ ∞ f}

theorem Solution.initial (p : Solution hh m (start (realData f pf sf) μ) z) :
    nativePhase hh z.1 0 = f ∧ amount hh z 0 = μ := by
  have i : (0:ℝ)∈Icc 0 h := ⟨le_rfl,hh.le⟩
  have q : reconstructedAngle z.1 ⟨0,i⟩ = (fun s => (f s:ℂ)) := by
    symm
    exact Field.angle_of_weighted_coeff _ _ _ (Complex.continuous_ofReal.comp sf.continuous)
      (fun s => congrArg Complex.ofReal (pf s)) (fun n => p.first n)
  constructor
  · funext s
    rw [nativePhase,projIcc_of_mem hh.le i,q];rfl
  · rw [amount,p.value _ i,start_zero,RestartDuhamel.mode,intervalIntegral.integral_same,add_zero]
    rfl

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Solution.initial
#print axioms MigrationGeometry.Carrier.Winding.Solution.scalar_rate

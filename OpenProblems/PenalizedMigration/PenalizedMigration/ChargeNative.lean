import PenalizedMigration.ChargeStart
import PenalizedMigration.ChargeProjection

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {hh : 0<h} {z : State h} {d : Launch}

def amount (hh : 0<h) (z : State h) (s : ℝ) :=
  (z.2 0 (projIcc 0 h hh.le s)).re

theorem Solves.first (p : Solves hh d z) (n : ℤ) :
    z.1 n ⟨0,le_rfl,hh.le⟩ = d.1 n := by
  have e := congrArg (fun x : Spectrum h => x n ⟨0,le_rfl,hh.le⟩) p.fixed.1.symm
  change _=(Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d.1 n+(1+(n:ℝ)^2:ℝ) • mode n _ 0 at e
  simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,mode,
    intervalIntegral.integral_same,smul_zero,add_zero] using e

theorem Solves.scalar (p : Solves hh d z) (t : ℝ) (ht : t ∈ Icc 0 h) :
    z.2 0 (projIcc 0 h hh.le t) = d.2 0 +
      mode 0 (IccExtend hh.le (chargeForce z 0)) t := by
  rw [projIcc_of_mem hh.le ht]
  have e := congrArg (fun x : Spectrum h => x 0 ⟨t,ht⟩) p.fixed.2.symm
  change _=(Real.exp (-t*((0:ℤ):ℝ)^4):ℂ)*d.2 0+
    (1+((0:ℤ):ℝ)^2:ℝ) • mode (((0:ℤ):ℝ)) (IccExtend hh.le (chargeForce z 0)) t at e
  simpa using e

theorem Solves.scalar_rate (p : Solves hh d z) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (amount hh z) (chargeForce z 0 (projIcc 0 h hh.le t)).re t := by
  let g := IccExtend hh.le (chargeForce z 0)
  have cg : Continuous g := continuous_IccExtend_iff.mpr (chargeForce z 0).continuous
  have md : HasDerivAt (fun u => d.2 0 + mode 0 g u) (g t) t := by
    simpa using (mode_deriv 0 cg t).const_add (d.2 0)
  have ad : HasDerivAt (fun u => z.2 0 (projIcc 0 h hh.le u)) (g t) t := by
    apply md.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact p.scalar u (Ioo_subset_Icc_self hu)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ ad

theorem real_angles (sym : conjugate z = z) (hh : 0<h) (t : ℝ) :
    reconstructedAngle z.1 (projIcc 0 h hh.le t) = (fun x => (nativePhase hh z.1 t x:ℂ)) ∧
    z.2 0 (projIcc 0 h hh.le t) = (amount hh z t:ℂ) := by
  have e (n : ℤ) (u : Icc (0:ℝ) h) : conj (z.1 (-n) u) = z.1 n u :=
    congrArg (fun y : State h => y.1 n u) sym
  have r := reconstructedAngle_im_zero z.1 e
  refine ⟨funext (fun _ => Complex.ext rfl (r _ _)),?_⟩
  let u := projIcc 0 h hh.le t
  have k : conj (z.2 0 u) = z.2 0 u := by
    simpa only [conjugate,reflect_apply,neg_zero] using congrArg (fun y : State h => y.2 0 u) sym
  have v := congrArg Complex.im k
  rw [Complex.conj_im] at v
  refine Complex.ext rfl ?_
  change (z.2 0 u).im = 0
  linarith only [v]

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Solves.scalar_rate
#print axioms MigrationGeometry.RestartDuhamel.Charge.real_angles

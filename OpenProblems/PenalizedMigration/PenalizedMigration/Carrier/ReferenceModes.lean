import PenalizedMigration.Carrier.AngularReference

/-! # Project the strong equation with nonzero angle increment onto the weighted modes -/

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
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ}

theorem Reference.stress_cont (p : Reference h m θ) :
    Continuous (fun z : ℝ × ℝ => AngleRecovery.stress (θ z.1) z.2) :=
  ((p.joint 2).pow 2).sub (((p.joint 1).pow 4).div_const 2)

theorem Reference.mean_cont (p : Reference h m θ) :
    Continuous (fun t => AngleRecovery.average (AngleRecovery.stress (θ t))) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun t x => AngleRecovery.stress (θ t) x) p.stress_cont 0 period).div_const _

theorem Reference.nonlin_cont (p : Reference h m θ) :
    Continuous (fun z : ℝ × ℝ => phaseNonlin (θ z.1) z.2) := by
  have c : Continuous (fun z : ℝ×ℝ => integralStress (θ z.1) z.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=fun t s => AngleRecovery.stress (θ t) s-AngleRecovery.average (AngleRecovery.stress (θ t)))
      (p.stress_cont.sub (p.mean_cont.comp continuous_fst))
  have a : Continuous (fun t => AngleRecovery.average (integralStress (θ t))) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun t x => integralStress (θ t) x) c 0 period).div_const _
  exact ((continuous_const.mul ((p.joint 1).pow 2)).mul (p.joint 2)).add
    ((p.joint 1).mul (c.sub (a.comp continuous_fst)))

theorem Reference.data_deriv (p : Reference h m θ) (n : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun s => realData (remainder m θ s) (p.periodic s) (p.regular s) n)
      ((1+(n:ℝ)^2) • coeff (fun x => (phaseNonlin (θ t) x:ℂ)) n -
        (n:ℝ)^4 • realData (remainder m θ t) (p.periodic t) (p.regular t) n) t := by
  let F := fun t x => (remainder m θ t x:ℂ)
  let N := fun t x => (phaseNonlin (θ t) x:ℂ)
  have eq (s : ℝ) (hs : s ∈ Ioo 0 h) (x : ℝ) (_ : x ∈ Icc 0 period) :
      HasDerivAt (fun r => F r x) (N s x - iteratedDeriv 4 (F s) x) s := by
    apply ((p.rate s hs x).sub_const (m*x)).ofReal_comp.congr_deriv
    unfold F N
    rw [phaseRate_split,p.complex_fourth,Complex.ofReal_add,Complex.ofReal_neg]
    ring
  exact project_pde (F:=F) (N:=N) isOpen_Ioo
    (Complex.continuous_ofReal.comp p.renorm).continuousOn
    (Complex.continuous_ofReal.comp p.nonlin_cont).continuousOn p.continuous_fourth.continuousOn
    (fun s _ x => congrArg Complex.ofReal (p.periodic s x))
    (fun s _ => (Complex.ofRealCLM.contDiff.comp (p.regular s)).of_le (by decide))
    (fun s _ => Complex.continuous_ofReal.comp (phaseNonlin_cont (p.smooth s)))
    eq n ht

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Reference.data_deriv

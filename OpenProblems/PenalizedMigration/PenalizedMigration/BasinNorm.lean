import PenalizedMigration.BasinSobolev
import Migration.AngularRealLaw

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngleRecovery
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false

private theorem data_sum (x : Data) : ∑' n, ‖x n‖ = ‖x‖ := by
  simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal) x).symm

private theorem data_summable (x : Data) : Summable (fun n => ‖x n‖) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (1:ENNReal).toReal)

theorem norm_bound {d : Data} {f : ℝ → ℂ} (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (rep : ∀ n : ℤ, d n = (1+(n:ℝ)^2) • coeff f n)
    {a : ℝ} (ha : 0<a) (h : size f < a^2) : ‖d‖ < factor*a := by
  have point (n : ℤ) : a * ‖d n‖ ≤ a^2 * weight n +
      (‖coeff f n‖^2 + (|(n:ℝ)|^3 * ‖coeff f n‖)^2) := by
    rw [rep,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1+(n:ℝ)^2)]
    exact mode_young _ _ _
  have eh := has_energy pf sf
  have sq := weight_sum.mul_left (a^2)
  have v := ((data_summable d).mul_left a).tsum_le_tsum point (sq.add eh.summable)
  rw [tsum_mul_left,data_sum,sq.tsum_add eh.summable,eh.tsum_eq,tsum_mul_left] at v
  apply lt_of_mul_lt_mul_left _ ha.le
  exact v.trans_lt (by unfold factor; linarith)

def deviation (φ : ℝ → ℝ) : ℝ :=
  period⁻¹ * (∫ x in (0:ℝ)..period, (φ x)^2) +
  period⁻¹ * (∫ x in (0:ℝ)..period, (iteratedDeriv 3 φ x)^2)

theorem size_eq {φ : ℝ → ℝ} (sm : ContDiff ℝ ∞ φ) :
    size (fun x => (φ x:ℂ)) = deviation φ := by
  rw [size,cast_angular_jet (sm.of_le (by decide)) (show 3 ≤ 4 by decide)]
  simp only [deviation,Laurent.circleEnergy,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem data_close {f g : ℝ → ℝ} (pf : Function.Periodic f period)
    (sf : ContDiff ℝ ∞ f) (pg : Function.Periodic g period) (sg : ContDiff ℝ ∞ g)
    {a : ℝ} (ha : 0<a) (h : deviation (f-g) < a^2) :
    dist (realData f pf sf) (realData g pg sg) < factor*a := by
  have hc : ContDiff ℝ ∞ (fun x => ((f-g) x:ℂ)) := Complex.ofRealCLM.contDiff.comp (sf.sub sg)
  have hp : Function.Periodic (fun x => ((f-g) x:ℂ)) period := by
    intro x
    simp only [Pi.sub_apply,pf x,pg x]
  rw [dist_eq_norm]
  apply norm_bound hp hc _ ha
  · rwa [size_eq (φ:=f-g) (sf.sub sg)]
  intro n
  change realData f pf sf n - realData g pg sg n = _
  rw [realData_apply,realData_apply,←smul_sub,←coeff_sub (f:=fun s => (f s:ℂ)) (g:=fun s => (g s:ℂ))
    (Complex.continuous_ofReal.comp sf.continuous) (Complex.continuous_ofReal.comp sg.continuous)]
  simp only [Pi.sub_apply,Complex.ofReal_sub]

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.norm_bound
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.size_eq
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.data_close

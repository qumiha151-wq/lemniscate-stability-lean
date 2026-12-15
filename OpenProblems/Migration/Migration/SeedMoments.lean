import Migration.SeedPhase

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem lower_shift (t : Table) (x : ℝ) :
    -Complex.I*(Real.sin x:ℂ)*t.signal (-704) x =
    (t.signal (-705) x - t.signal (-703) x)/2 := by
  have u : -Complex.I*(Real.sin x:ℂ) = (carrier (-1) x-carrier 1 x)/2 := by
    simp [carrier_trig,Real.cos_neg,Real.sin_neg]
    ring
  rw [u,← Table.asPair_value,← Table.asPair_value,← Table.asPair_value]
  rw [show (-705:ℤ)= -1+ -704 by decide, show (-703:ℤ)=1+ -704 by decide,carrier_add,carrier_add]
  ring

theorem mean_shift :
    average (shift model) = (zpair (moment true (-705) tan)-zpair (moment true (-703) tan))/(2:ℂ)^53 := by
  have e : shift model = fun x => (tan.signal (-705) x-tan.signal (-703) x)/(2:ℂ)^53 := by
    funext x
    change -Complex.I*(Real.sin x:ℂ)*(tan.signal (-704) x/(2:ℂ)^52) = _
    rw [←mul_div_assoc,lower_shift]
    ring
  rw [e,←mean_signal,←mean_signal,average,average,average,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (f:=tan.signal (-705)) (g:=tan.signal (-703))
      ((Table.wave_continuous _ _ _).intervalIntegrable ..)
      ((Table.wave_continuous _ _ _).intervalIntegrable ..),←smul_sub,smul_div_assoc]

theorem mean_plain : average model = zpair (moment true (-704) tan)/(2:ℂ)^52 := by
  rw [←mean_signal]
  unfold average model trialPrimitive
  rw [intervalIntegral.integral_div,smul_div_assoc]
  rfl

set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem constant_term : (moment true (-704) tan).1 = -39781149 := by decide +kernel
private theorem minus_one : (moment true (-703) tan).1 = 1969780603103862 := by decide +kernel
private theorem plus_one : (moment true (-705) tan).1 = -1969780603103862 := by decide +kernel

theorem mean_small : |(average model).re| ≤ 1/10^6 := by
  rw [mean_plain]
  norm_num [zpair,constant_term,Complex.div_re,Complex.normSq_apply]

theorem mean_neg : (average (shift model)).re ≤ -2/5 := by
  rw [mean_shift]
  norm_num [zpair,minus_one,plus_one,Complex.div_re,Complex.normSq_apply]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.mean_shift
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.mean_plain
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.mean_small
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.mean_neg

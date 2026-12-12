import Migration.QuarterReferenceGeometry

/-! Compare the positions relative to one common base point. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes GeometricRate AngleRecovery
set_option maxHeartbeats 1200000

def referenceChord (u r x : ℝ) : ℂ :=
  ∫ y in 0..x, (r:ℂ) * direction (realArchive u y)

theorem PhysicalRun.chord {z : Spectrum width} {clock : ℝ → ℝ}
    {X : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ} (run : PhysicalRun z clock X A)
    (t : ℝ) (ht : t ∈ Icc 0 (physicalTime z)) (x : ℝ)
    (hx : x ∈ Icc 0 PhysicalModes.period) :
    ‖X t (label x) - X t (label 0) -
      referenceChord (clock t) (metric z (clock t)) x‖ < 0.00000032 := by
  obtain ⟨hc,_,d⟩ := run.data t ht
  let u := clock t
  let r := metric z u
  let a := density (metric z) (θ z) u
  let b := fun y => (r:ℂ) * direction (realArchive u y)
  have pos : 0 < r := run.tracked.native.2.2.2.1 _
  have cap : r ≤ 8.45 := (run.tracked.metric_bounds _ hc).2
  have cd : Continuous direction := by unfold direction; fun_prop
  have ca : Continuous a :=
    continuous_const.mul (cd.comp (run.tracked.native.2.2.2.2.1.slice _ hc).continuous)
  have cb : Continuous b :=
    continuous_const.mul (cd.comp (Complex.continuous_re.comp (archive_cont u)))
  have bound (y : ℝ) : ‖a y - b y‖ ≤ 8.45*(6/10^9) := by
    obtain ⟨T,_,_⟩ := run.frame t ht y
    have e := (run.geometry t ht y).tangent_error
    rw [T] at e
    change ‖(r:ℂ)*direction (θ z u y) - (r:ℂ)*direction (realArchive u y)‖ ≤ _
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact mul_le_mul cap e.le (norm_nonneg _) (by norm_num)
  have v := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=x)
    (f:=fun y => a y - b y) (fun y _ => bound y)
  have h : (∫ y in 0..x, a y) = (X t ∘ label) x - (X t ∘ label) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y) (ca.intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (f:=a) (g:=b) (ca.intervalIntegrable ..)
    (cb.intervalIntegrable ..),h,sub_zero,abs_of_nonneg hx.1] at v
  have p : x ≤ 2 * Real.pi := hx.2
  exact v.trans_lt (by linarith only [p,Real.pi_lt_d4])

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.PhysicalRun.chord

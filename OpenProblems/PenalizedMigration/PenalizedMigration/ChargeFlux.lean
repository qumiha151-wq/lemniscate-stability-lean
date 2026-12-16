import PenalizedMigration.ChargeJets

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate

variable {h : ℝ} {n : ℕ} {θ : ℝ → ℝ → ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

variable {f : ℝ → ℝ}

theorem frame_rates (sm : ContDiff ℝ ∞ f) (m x : ℝ) :
    HasDerivAt (tangential f m) (-drift f m+perpendicular f m x*iteratedDeriv 1 f x) x ∧
    HasDerivAt (perpendicular f m) (rate f m x-tangential f m x*iteratedDeriv 1 f x) x := by
  have s : ContDiff ℝ 4 f := sm.of_le (by decide)
  obtain ⟨a,b⟩ := frame_rate_derivatives s x
  have j := (cumulative_deriv s x).sub_const (AngleRecovery.average (cumulative f))
  constructor
  · apply (a.add (j.const_mul m)).congr_deriv
    unfold drift perpendicular squareRate
    ring
  · apply (b.add ((diff_jet sm 1 x).const_mul m)).congr_deriv
    simp only [rate,term,tangential]
    ring

theorem motion_deriv (sm : ContDiff ℝ ∞ f) (m x : ℝ) :
    HasDerivAt (motion f m)
      ((-(drift f m:ℂ)+(rate f m x:ℂ)*Complex.I)*direction (f x)) x := by
  obtain ⟨a,b⟩ := frame_rates sm m x
  have fx : HasDerivAt f (iteratedDeriv 1 f x) x := by
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 x
  have T := direction_rate fx
  have v := (a.ofReal_comp.mul T).add (b.ofReal_comp.mul (T.const_mul Complex.I))
  change HasDerivAt (fun s => (tangential f m s:ℂ)*direction (f s)+
    (perpendicular f m s:ℂ)*(Complex.I*direction (f s))) _ x
  apply v.congr_deriv
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg]
  linear_combination (perpendicular f m x:ℂ) * ((iteratedDeriv 1 f x : ℝ):ℂ) *
    direction (f x) * Complex.I_mul_I

theorem slide_seam (sm : ContDiff ℝ ∞ f) : slide f period = slide f 0 := by
  have e : cumulative f period = 0 := by
    rw [cumulative,intervalIntegral.integral_sub ((square_cont (sm.of_le (by decide))).intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,AngleRecovery.average]
    field_simp [period_pos.ne']
    ring
  rw [slide,slide,e,cumulative,intervalIntegral.integral_same]

theorem motion_seam (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) (m : ℝ) :
    motion f m period = motion f m 0 := by
  have d : Function.Periodic (iteratedDeriv 1 f) period := by
    rw [iteratedDeriv_one]
    intro x
    rw [←deriv_comp_add_const]
    exact congrArg (fun g : ℝ → ℝ => deriv g x) (funext per)
  have val : f period = f 0 := by simpa using per 0
  have slope : iteratedDeriv 1 f period = iteratedDeriv 1 f 0 := by simpa using d 0
  have eq (u : ℝ) : motion f m u = velocity f u +
      (m*slide f u) • direction (f u) +
      (m*iteratedDeriv 1 f u) • (Complex.I*direction (f u)) := by
    simp only [motion,tangential,perpendicular,velocity,add_smul]
    abel
  rw [eq,eq,velocity_seam (sm.of_le (by decide)) per,slide_seam sm,val,slope]

theorem motion_free (u : ℝ) : motion f 0 u = velocity f u := by
  simp [motion,tangential,perpendicular,velocity]

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.motion_deriv
#print axioms MigrationGeometry.RestartDuhamel.Charge.motion_seam

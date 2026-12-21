import PenalizedMigration.Carrier.GaugedReference
import PenalizedMigration.ChargeTransfer

/-! # Periodicity of the material velocity for a nonperiodic real angle -/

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
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family

theorem slope (p : Family h m θ A M) (a t : ℝ) :
    Function.Periodic (deriv (A a t)) period := by
  intro x
  rw [← deriv_comp_add_const,show (fun y => A a t (y+period)) =
    (fun y => A a t y + m*period) from funext (p.jump a t),deriv_add_const]

theorem direction_periodic (p : Family h m θ A M) (i : ∃ n : ℤ, m = (n:ℝ)) (a t x : ℝ) :
    direction (A a t (x+period)) = direction (A a t x) := by
  rw [p.jump]
  exact (direction_return _ _).mpr i

private theorem centered {g : ℝ → ℝ} (cg : Continuous g) (pg : Function.Periodic g period) :
    Function.Periodic (fun x => ∫ u in (0:ℝ)..x, g u - AngleRecovery.average g) period := by
  have pp : Function.Periodic (fun u => g u - AngleRecovery.average g) period := fun u => by simp only [pg u]
  have z : (∫ u in (0:ℝ)..period,g u - AngleRecovery.average g) = 0 := by
    rw [intervalIntegral.integral_sub (cg.intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,AngleRecovery.average]
    field_simp [PhysicalModes.period_pos.ne']
    ring
  intro x
  dsimp only
  rw [pp.intervalIntegral_add_eq_add 0 x
    (fun s u => (cg.sub continuous_const).intervalIntegrable s u),zero_add,z,add_zero]

theorem drift_periodic {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f) (pf : Function.Periodic (deriv f) period)
    (m : ℝ) : Function.Periodic (tangential f m) period := by
  have sm : ContDiff ℝ 4 f := s.of_le (by decide)
  have v : Function.Periodic (iteratedDeriv 1 f) period := by rwa [iteratedDeriv_one]
  have w : Function.Periodic (iteratedDeriv 2 f) period := by
    rw [iteratedDeriv_succ']
    exact periodic_jet pf 1
  have a : Function.Periodic (integralStress f) period :=
    centered (continuous_stress sm) (fun x => by rw [AngleRecovery.stress,AngleRecovery.stress,v x,w x])
  have b : Function.Periodic (cumulative f) period :=
    centered (square_cont sm) (fun x => by rw [squareRate,squareRate,v x])
  intro x
  simp only [tangential,tangentRate,slide,a x,b x,v x,w x]

theorem motion_periodic (p : Family h m θ A M) (i : ∃ n : ℤ, m = (n:ℝ)) (a t u : ℝ) :
    Function.Periodic (motion (A a t) u) period := by
  have k (j : ℕ) : Function.Periodic (iteratedDeriv (j+1) (A a t)) period := by
    rw [iteratedDeriv_succ']
    exact periodic_jet (p.slope a t) j
  intro x
  rw [motion,motion,drift_periodic (p.smooth a t) (p.slope a t) u x,p.direction_periodic i,
    perpendicular,perpendicular,normalRate,normalRate,k 0 x,k 2 x]

theorem coordinates (p : Family h m θ A M) (hh : 0<h) (a : ℝ) :
    ∃ Z, Labels h Z (fun t => tangential (A a t) (M a t)) := by
  refine solve_labels hh _ ?_ (fun t => drift_periodic (p.smooth a t) (p.slope a t) _)
  intro j
  obtain ⟨s,m⟩ := p.jets j
  exact (((s.primitive_stress.sub s.primitive_stress.meanXParam).sub
    ((s.jetX 1).mul (s.jetX 2))).add (m.mul (shift_jets s))).relabel
      (g:=fun z => (a,z.2)) (contDiff_const.prodMk contDiff_snd)

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.motion_periodic
#print axioms MigrationGeometry.Carrier.Winding.Family.coordinates

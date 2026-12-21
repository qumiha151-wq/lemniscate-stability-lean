import PenalizedMigration.Carrier.GaugeMigration
import Migration.MaterialInteriorGauge

/-! # Restore the original parametrization by a fixed normalized arclength map -/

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
open Gap MaterialGauge
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t T γ : ℝ}
    {q : ℝ → ℝ} {F : ℝ → ℝ → ℂ}

structure Relabel (q : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  pos : ∀ x, 0 < deriv q x
  shift : ∀ x, q (x+period) = q x + period
  onto : Function.Surjective q

def originalLabel (D : Flow.SmoothPeriodicImmersion J) (a x : ℝ) :=
  arc D a x / uniformRadius D period a

theorem undo (u : a ∈ J) (x : ℝ) :
    uniformLabel D period a (originalLabel D a x) = x := by
  rw [originalLabel,uniformLabel,mul_div_cancel₀ _ (uniformRadius_pos D u PhysicalModes.period_pos).ne',
    invArc_arc D u]

theorem restore_labels (u : a ∈ J) (e : D.period = period) : Relabel (originalLabel D a) := by
  have k := uniformRadius_pos D u PhysicalModes.period_pos
  let X := D.materialSlice u
  have v : ContDiff ℝ ∞ (arc D a) :=
    Flow.joint_smooth_space_slice (f:=arc D) (material_arclength_smooth D) u
  refine ⟨v.div_const _,?_,?_,?_⟩
  · intro x
    change 0 < deriv (fun y => X.arclength y / uniformRadius D period a) x
    rw [((X.arclength_hasDerivAt x).div_const _).deriv]
    exact div_pos (Flow.speed_pos (D.immersion a u) _) k
  · intro x
    have l : X.period = period := e
    change X.arclength (x+period) / uniformRadius D period a =
      X.arclength x / uniformRadius D period a + period
    rw [← l,X.arclength_add_period,add_div,uniformRadius_eq_length D u]
    change _ + X.length / (X.length / X.period) = _
    rw [add_right_inj,div_div_eq_mul_div,mul_div_cancel_left₀ _ X.length_pos.ne']
  intro x
  exact ⟨uniformLabel D period a x,
    by rw [originalLabel,uniformLabel,arc_invArc D u,mul_div_cancel_left₀ _ k.ne']⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.undo
#print axioms MigrationGeometry.Carrier.Winding.restore_labels

import Migration.LabelAngle

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle
open Flow.SmoothPeriodicImmersion


/-- A closed family in its original coordinates, before any change to arclength. -/
structure ProjectedFamily (Y : ℝ → ℝ → ℂ) (ρ : ℝ → ℝ) (g : ℝ → ℂ)
    (f : ℝ → ℝ → ℝ) : Prop where
  sy : ContDiff ℝ ∞ (Function.uncurry Y)
  sr : ContDiff ℝ ∞ ρ
  sg : ContDiff ℝ ∞ g
  sf : ContDiff ℝ ∞ (Function.uncurry f)
  hr : ∀ s, 0 < ρ s
  small : ∀ s, ‖g s‖ < 1
  pf : ∀ s, Function.Periodic (f s) period
  py : ∀ s, Function.Periodic (Y s) period
  vel : ∀ s x, HasDerivAt (Y s) ((ρ s:ℂ)*(direction (f s x)-g s)) x

def projectedSpeed (ρ : ℝ → ℝ) (g : ℝ → ℂ) (f : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  ρ s * ‖direction (f s x)-g s‖

theorem factor_lower (g : ℂ) (q : ℝ) : 1-‖g‖ ≤ ‖direction q-g‖ := by
  simpa only [unit_direction] using norm_sub_norm_le (direction q) g

theorem factor_upper (g : ℂ) (q : ℝ) : ‖direction q-g‖ ≤ 1+‖g‖ := by
  simpa only [unit_direction] using norm_sub_le (direction q) g

theorem factor_pos {g : ℂ} (small : ‖g‖ < 1) (q : ℝ) : 0 < ‖direction q-g‖ :=
  (sub_pos.mpr small).trans_le (factor_lower g q)

namespace ProjectedFamily
variable {Y : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {g : ℝ → ℂ} {f : ℝ → ℝ → ℝ}

variable (p : ProjectedFamily Y ρ g f)
include p

theorem speed_smooth : ContDiff ℝ ∞ (Function.uncurry (projectedSpeed ρ g f)) := by
  have d : ContDiff ℝ ∞ (fun z : ℝ × ℝ => direction (f z.1 z.2) - g z.1) :=
    ((Complex.ofRealCLM.contDiff.comp p.sf).mul contDiff_const).cexp.sub
      (p.sg.comp contDiff_fst)
  exact (p.sr.comp contDiff_fst).mul (d.norm ℂ (fun z =>
    norm_pos_iff.mp (factor_pos (p.small z.1) _)))

theorem speed_pos (s x : ℝ) : 0 < projectedSpeed ρ g f s x :=
  mul_pos (p.hr s) (factor_pos (p.small s) _)

theorem speed_per (s : ℝ) : Function.Periodic (projectedSpeed ρ g f s) period := by
  intro x
  simp only [projectedSpeed,p.pf s x]

theorem speed_eq (s x : ℝ) : speed (Y s) x = projectedSpeed ρ g f s x := by
  rw [speed,(p.vel s x).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p.hr s)]
  rfl

theorem regular (s x : ℝ) : deriv (Y s) x ≠ 0 :=
  norm_pos_iff.mp ((p.speed_eq s x).symm ▸ p.speed_pos s x : 0 < speed (Y s) x)

end ProjectedFamily

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_lower
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.ProjectedFamily.speed_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.ProjectedFamily.speed_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.ProjectedFamily.speed_per
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.ProjectedFamily.speed_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.ProjectedFamily.regular

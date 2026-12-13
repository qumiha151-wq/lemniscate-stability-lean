import Migration.LabelSegment
import Migration.LabelContinuous
import Migration.LabelJoin
import Migration.LabelTable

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


namespace Panel
open Evolution

variable (P : Panel)

def integralMass := P.S * ∫ a in (0:ℝ)..P.S, P.loadMass a

/-- One time-integrated squared source suffices on each panel. -/
theorem rms (cap : P.Bending) {E d : ℝ} (growth : P.Growth E)
    (hd : 0 ≤ d) (budget : P.integralMass * Real.exp E ≤ d^2) :
    Segment (P.seen 0) (P.seen P.S) d := by
  have dc := (contDiff_infty_iff_deriv.mp P.st).2.continuous
  obtain ⟨c,n⟩ := raw_continuous P.sf P.sr P.sb P.pf P.hr P.small dc.continuousOn
  have cf : ContinuousOn (fun a => P.loadMass a * Real.exp E) (Icc 0 P.S) :=
    c.mul continuousOn_const
  have nf (a : ℝ) (ha : a ∈ Icc 0 P.S) : 0 ≤ P.loadMass a * Real.exp E :=
    mul_nonneg (n a ha) (Real.exp_pos _).le
  obtain ⟨C,cc,cd,inc,bd,le⟩ := rms_budget P.size hd cf nf (by
    rw [intervalIntegral.integral_mul_const,←mul_assoc]
    exact budget)
  exact segment_le (P.segment cap growth cc cd inc bd) le

open LabelTable

/-- Only the geometric interpretation of a row is an input.
The arithmetic comparisons are proved by the kernel on the original fractions. -/
structure Enclosed (i : Fin 454) : Prop where
  lower : ∀ s ∈ Ioc 0 P.S, (row i).low / guard ≤ P.ρ s
  small : ∀ s ∈ Ioc 0 P.S, ‖centreDir P.f s‖ ≤ 1/10
  slope : ∀ s ∈ Ioc 0 P.S, ∀ x ∈ Icc 0 period,
    |deriv (P.f s) x| ≤ (guard * (row i).refCap + 1 / 10^10) * (row i).root

theorem Enclosed.bend {P : Panel} {i : Fin 454} (h : P.Enclosed i) : P.Bending := by
  intro s hs
  obtain ⟨lo,hi⟩ := bounds i
  exact P.coarse_energy (lo.trans (h.lower s hs)) (h.small s hs)
    (fun x hx => (h.slope s hs x hx).trans hi)

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.rms
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Enclosed.bend

import Migration.ScalarInitial
import Migration.ScalarIntegrals

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes ExactInitial ExactInitial.Packed
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem table_signal_smooth (k : ℤ) (t : Table) : ContDiff ℝ ∞ (t.signal k) := by
  induction t generalizing k with
  | entry r i =>
    have hc : ContDiff ℝ ∞ (carrier k) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const)).cexp
    rw [show (Table.entry r i).signal k =
      (fun x => ((r:ℂ)+(i:ℂ)*Complex.I)*carrier k x) from
      funext fun x => Table.wave_entry _ k r i x]
    exact contDiff_const.mul hc
  | join s l r il ir =>
    rw [show (Table.join s l r).signal k = l.signal k + r.signal (k+s) from
      funext fun x => Table.wave_join _ k s l r x]
    exact (il k).add (ir (k+s))

theorem Fejer.end_smooth : ContDiff ℝ ∞ Fejer.endAngle := by
  have low := Complex.reCLM.contDiff.comp (table_signal_smooth (-64) Fejer.sampleG)
  have tail := Complex.reCLM.contDiff.comp (table_signal_smooth (-224) Fejer.sampleTail)
  exact ((low.div_const ((2:ℝ)^50)).add contDiff_const).add (tail.div_const ((2:ℝ)^176))

theorem oneSide_smooth (m : List Mode) : ContDiff ℝ ∞ (oneSide m) :=
  series_smooth (m.map asTrig)

theorem oneSide_periodic (m : List Mode) : Function.Periodic (oneSide m) period :=
  series_periodic (m.map asTrig)

/-- The two unrotated layers can represent a correction to the lift. -/
def twoLayerTail (d : ℕ) (hi lo : List Mode) (x : ℝ) : ℝ :=
  (oneSide hi x + oneSide lo x)/2^d

theorem twoLayerTail_smooth (d : ℕ) (hi lo : List Mode) :
    ContDiff ℝ ∞ (twoLayerTail d hi lo) :=
  ((oneSide_smooth hi).add (oneSide_smooth lo)).div_const _

theorem twoLayerTail_periodic (d : ℕ) (hi lo : List Mode) :
    Function.Periodic (twoLayerTail d hi lo) period := by
  intro x
  rw [twoLayerTail,twoLayerTail,oneSide_periodic hi x,oneSide_periodic lo x]

theorem twoLayer_smooth (d : ℕ) (hi lo : List Mode) :
    ContDiff ℝ ∞ (twoLayerPhase d hi lo) :=
  (twoLayerTail_smooth d hi lo).add (contDiff_const (c:=Real.pi))

theorem twoLayer_periodic (d : ℕ) (hi lo : List Mode) :
    Function.Periodic (twoLayerPhase d hi lo) period :=
  fun x => congrArg (fun y => y + Real.pi) (twoLayerTail_periodic d hi lo x)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.table_signal_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.end_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.twoLayerTail_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.twoLayerTail_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.twoLayer_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.twoLayer_periodic

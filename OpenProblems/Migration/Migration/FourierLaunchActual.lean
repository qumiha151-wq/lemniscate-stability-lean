import Migration.FourierLaunchInitialJet
import Migration.FourierLaunchWindow

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel
open MigrationGeometry.RestartDuhamel.ExactInitial Flow PhysicalModes OneSided ProjectedAngle
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

/-- Width between the two first archived knots, measured in normalized
flow time. Physical time at normalized time τ is R.clock τ. -/
def firstWidth : ℝ := 1099511627776/9671406556917033397649408
def timePhase (τ : ℝ) := Real.arccos (2*τ/firstWidth-1)

theorem width_dyadic : firstWidth=1/2^43 := by norm_num [firstWidth]
theorem phase_left : timePhase 0=Real.pi := by simp [timePhase]
theorem phase_continuous : Continuous timePhase :=
  Real.continuous_arccos.comp (by unfold firstWidth; fun_prop)

/-- Compare the true lifted phase and its first two angular derivatives with
the original moving Chebyshev path. The window is contained in the first
registered half-interval. Its length can depend on the smooth realization. -/
theorem actual_window {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (R : Realization D ab (fun z=>corrected (-discarded) (initialAngle z+Real.pi))) :
    ∃ h∈Ioc 0 (min R.duration (firstWidth/2)), ∀τ∈Icc 0 h, ∀x∈Icc 0 PhysicalModes.period,
      |R.phaseAt τ x-(spatialField angle (2^57) 0 (timePhase τ) 1 x+Real.pi)|<1/10^12 ∧
      |deriv (R.phaseAt τ) x-spatialField angle (2^57) 1 (timePhase τ) 1 x|<1/10^9 ∧
      |deriv (deriv (R.phaseAt τ)) x-spatialField angle (2^57) 2 (timePhase τ) 1 x|<1/10^6 := by
  obtain ⟨h,hh,win⟩:=physical_from_launch D ab per start R angle (2^57) timePhase
    phase_continuous phase_left launch_jet
  have pos : 0<firstWidth/2 := by norm_num [firstWidth]
  refine ⟨min h (firstWidth/2),⟨lt_min hh.1 pos,min_le_min hh.2 le_rfl⟩,?_⟩
  intro τ hτ
  exact win τ ⟨hτ.1,hτ.2.trans (min_le_left ..)⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.actual_window

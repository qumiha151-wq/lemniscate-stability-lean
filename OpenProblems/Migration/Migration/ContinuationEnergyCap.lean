import Migration.ContinuationHorizon

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def firstCeiling (E L T : ℝ) := max 1 (E*(L+(E^3/period)*T))
def jetCeiling (E L Y T : ℝ) :=
  firstCeiling E L T + max Y (1024*(firstCeiling E L T)^7)

theorem jetCeiling_ge (E L Y T : ℝ) : 1 ≤ jetCeiling E L Y T := by
  have a : 1 ≤ firstCeiling E L T := le_max_left ..
  have b : 0 ≤ firstCeiling E L T := zero_le_one.trans a
  exact a.trans (le_add_of_nonneg_right (le_trans (by positivity) (le_max_right ..)))

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.shorten (p : PhasePath h θ) {t : ℝ} (le : t ≤ h) : PhasePath t θ :=
  ⟨p.smooth,p.periodic,p.joint,fun u hu => p.rate u ⟨hu.1,hu.2.trans_le le⟩⟩

/-- Uniform spatial control up to an arbitrary physical horizon. Only the
initial radius, bending and second jet enter. -/
theorem PhasePath.jet_ceiling (p : PhasePath h θ) {r E L Y T : ℝ}
    (hr : 0<r) (he : 0≤E) (hl : r ≤ L)
    (init : jetEn 1 (θ 0) ≤ E*r) (second : jetEn 2 (θ 0) ≤ Y)
    {t : ℝ} (ht : t ∈ Icc 0 h) (endTime : runTime r θ t ≤ T) :
    ∀ u ∈ Icc 0 t, jetEn 1 (θ u) + jetEn 2 (θ u) ≤ jetCeiling E L Y T := by
  have q := p.shorten ht.2
  have first (u : ℝ) (hu : u ∈ Icc 0 t) : jetEn 1 (θ u) ≤ firstCeiling E L T := by
    have a := (p.clock_mono r hu.2).trans endTime
    refine (q.bending_bound hr init hu).trans (le_trans ?_ (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left ((q.radius_upper hr init hu).trans (add_le_add hl
      (mul_le_mul_of_nonneg_left a (div_nonneg (pow_nonneg he 3) period_pos.le)))) he
  intro u hu
  exact add_le_add (first u hu) ((q.second_bound (le_max_left ..) first hu).trans
    (max_le_max second le_rfl))

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.jet_ceiling

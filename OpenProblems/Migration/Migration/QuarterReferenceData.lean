import Migration.VerifiedLaunch
import Migration.ReferenceGeometry
import Migration.RestartMaterialNormalized

/-! The fixed launch input for the first slab. The constant family is
only an extension of the initial immersion for evaluating launch data. -/

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial MaterialGauge GeometricRate ProjectedAngle
set_option maxHeartbeats 1300000

def initialFrame : ClosedMaterial 0 1 where
  period := PhysicalModes.period
  period_pos := PhysicalModes.period_pos
  position := fun _ => curve
  smooth := curve_smooth.comp_contDiffOn contDiffOn_snd
  periodic := fun _ _ => ExactInitial.periodic
  immersion := fun _ _ => regular

def label := launchLabel initialFrame zero_lt_one
def phase := launchPhase initialFrame zero_lt_one
def datum := initialModes initialFrame zero_lt_one rfl

theorem label_regular : Function.Surjective label ∧ ContDiff ℝ ∞ label ∧
    (∀ s, 0 < deriv label s) ∧
    (∀ s, label (s+PhysicalModes.period)=label s+PhysicalModes.period) := by
  let D := folded initialFrame zero_le_one
  let Q := uniformMap D PhysicalModes.period_pos
  have ht := mem_univ (0:ℝ)
  exact ⟨uniformLabel_onto D PhysicalModes.period_pos ht,
    joint_smooth_space_slice Q.smooth ht, Q.positive 0 ht, Q.degreeOne 0 ht⟩

theorem phase_periodic : Function.Periodic phase PhysicalModes.period :=
  (launch_regular_periodic initialFrame zero_lt_one rfl).2

theorem phase_smooth : ContDiff ℝ ∞ phase := by
  have sm : ContDiff ℝ ∞ (corrected (-discarded)) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have zin : ContDiff ℝ ∞ (fun p:ℝ => (↑(-p):ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_id.neg
    have z : ContDiff ℝ ∞ (ProjectedAngle.residual (-discarded)) :=
      contDiff_const.sub (contDiff_const.mul ((zin.mul contDiff_const).cexp))
    have l := ((Complex.contDiffAt_log (n:=∞)
      (Or.inl (residual_pos negative_mean_small p))).restrict_scalars ℝ).comp p z.contDiffAt
    have i := Complex.imCLM.contDiff.contDiffAt.comp p l
    change ContDiffAt ℝ ∞ (fun y => (Complex.log (ProjectedAngle.residual (-discarded) y)).im) p at i
    change ContDiffAt ℝ ∞ (fun y => y+(ProjectedAngle.residual (-discarded) y).arg) p
    simpa only [id_eq,Complex.log_im] using (contDiffAt_id.add i)
  have raw : ContDiff ℝ ∞ initialAngle := raw_smooth referenceModes
  exact sm.comp ((raw.comp label_regular.2.1).add (contDiff_const (c:=Real.pi)))

theorem initial_speed : 7.99 ≤ launchRadius := by
  have r := (certified_initial_metric initialFrame zero_lt_one rfl rfl 0).2.1
  linarith only [(abs_le.mp r).1]

theorem initial_tangent (s : ℝ) : HasDerivAt (curve ∘ label)
    ((launchRadius:ℂ) * direction (phase s)) s := by
  let D := folded initialFrame zero_le_one
  let Q := uniformMap D PhysicalModes.period_pos
  have ht := mem_univ (0:ℝ)
  have e := position_hasDerivAt (Q.reparam.position_slice_smooth ht)
    (Q.reparam.immersion 0 ht) s
  rw [uniformMap_speed D PhysicalModes.period_pos ht, Q.tangent_eq ht] at e
  change HasDerivAt (curve ∘ label) (launchRadius • tangent curve (label s)) s at e
  have diff : Differentiable ℝ initialAngle := (raw_smooth referenceModes).differentiable (by simp)
  have a : tangent curve (label s) = direction (phase s) :=
    tangent_corrected (γ:=curve) (φ:=fun x => initialAngle x+Real.pi) (ρ:=8)
      (by norm_num) negative_mean_small (fun y => (reflected_deriv diff discarded center y).deriv) _
  rwa [a,Complex.real_smul] at e

theorem initial_budget :
    ‖encode Kbound (datum-slice (archivePath 0) (startTime duration_pos))‖ ≤ budget 0 := by
  apply archive_start initialFrame zero_lt_one rfl rfl
  intro n
  simpa only [Nat.cast_zero,zero_mul,zero_add,startTime] using
    archive_traces 0 (by decide) (startTime duration_pos) n

def width : ℝ := 4*duration

theorem width_pos : 0 < width := by unfold width; have := duration_pos; positivity

theorem width_dyadic_exact : width = 1/2^43 := by
  norm_num [width,duration,width_dyadic]

structure Tracked (z : Spectrum width) : Prop where
  fixed : picard width_pos datum z = z
  unique : ∀ y, picard width_pos datum y = y → y = z
  track : ∀ i : ℕ, i<4 → ∀ (t : Icc (0:ℝ) duration) (s : Icc (0:ℝ) width),
    s.val=(i:ℝ)*duration+t.val →
    ‖encode Kbound (slice z s - slice (archivePath i) t)‖ ≤ budget (i+1)
  terminal : ‖encode Kbound (slice z (endTime width_pos) -
    slice (archivePath 3) (endTime duration_pos))‖ < 6/10^9

/-- Existence, uniqueness and tracking from the actual closed input.
There is no hypothesis of a prior evolution of the input. -/
theorem actual_spectrum : ∃ z : Spectrum width, Tracked z := by
  obtain ⟨z,fixed,unique,track⟩ := solution_of_verified_energies initialFrame zero_lt_one rfl rfl
  exact ⟨z, fixed, unique, track, verified_end datum initial_budget z fixed⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.initial_tangent
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.actual_spectrum

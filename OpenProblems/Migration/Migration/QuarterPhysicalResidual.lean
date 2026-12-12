import Migration.QuarterArchiveForcing
import Migration.AngularRealLaw

/-! A differential error test for the first archive, evaluated in the
physical phase polynomial and using no time integral of the defect. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Quarter
open AngleRecovery PhysicalModes AngularReality
set_option maxHeartbeats 800000

theorem coeff_residual {h : ℝ} (a : Spectrum h) (t : Icc (0:ℝ) h)
    (f : ℝ → ℝ) (sm : ContDiff ℝ 4 f)
    (realPhase : reconstructedAngle a t = fun s => (f s:ℂ))
    (D : ℝ → ℂ) (cd : Continuous D) (n : ℤ) :
    coeff (fun s => (phaseRate f s:ℂ) - D s) n =
      angleRhs a n t - coeff (fun s => D s + iteratedDeriv 4 (reconstructedAngle a t) s) n := by
  obtain ⟨one,two⟩ := spectral_first_two a t f sm realPhase
  have eqn : (fun s => (phaseRate f s:ℂ) - D s) =
      (fun s => Field.field (angleRhs a) t s - (D s + iteratedDeriv 4 (reconstructedAngle a t) s)) := by
    funext s
    rw [Field.polynomial_field, one, two, spectral_primitive a t f sm realPhase, realPhase,
      cast_angular_jet sm (le_refl 4), phaseRate]
    push_cast
    ring
  have cn : Continuous (Field.field (angleRhs a) t) :=
    (Field.field_joint_continuous (angleRhs a)).comp (continuous_const.prodMk continuous_id)
  have cf : Continuous (iteratedDeriv 4 (reconstructedAngle a t)) := by
    rw [realPhase, cast_angular_jet sm (le_refl 4)]
    exact Complex.continuous_ofReal.comp (sm.continuous_iteratedDeriv 4 le_rfl)
  rw [eqn, coeff_sub cn (show Continuous (fun s => D s + iteratedDeriv 4
    (reconstructedAngle a t) s) from continuous_add.comp (cd.prodMk cf))]
  exact congrArg (fun z : ℂ => z - coeff (fun s =>
    D s + iteratedDeriv 4 (reconstructedAngle a t) s) n) (Field.coeff_field (angleRhs a) t n)

end MigrationGeometry.RestartDuhamel.Quarter

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel PhysicalModes AngularReality Quarter AngleRecovery
open OneSided ExactInitial
set_option maxHeartbeats 800000

def realArchive (t x : ℝ) : ℝ := (archive t x).re

def physicalResidual (t x : ℝ) : ℂ :=
  (phaseRate (realArchive t) x:ℂ) - archiveRate t x

theorem residual_coeff (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 duration) (n : ℤ) :
    coeff (physicalResidual ((i:ℝ)*duration+t)) n =
      IccExtend duration_pos.le (angleRhs (archivePath i) n) t -
        (archiveSlab i).forcing duration_pos (windowRate i) n t := by
  let u : Icc (0:ℝ) duration := ⟨t,ht⟩
  let f := realArchive ((i:ℝ)*duration+t)
  have sm : ContDiff ℝ 4 f := Complex.reCLM.contDiff.comp ((archiveSlab i).smooth u)
  have realPhase : reconstructedAngle (archivePath i) u = fun s => (f s:ℂ) :=
    (archive_reconstruction i u).symm
  have cd : Continuous (windowRate i t) :=
    (windowRate_cont i).comp (continuous_const.prodMk continuous_id)
  have e := coeff_residual (archivePath i) u f sm realPhase (windowRate i t) cd n
  rw [← archive_reconstruction i u] at e
  rw [IccExtend_of_mem duration_pos.le _ ht]
  unfold SmoothSlab.forcing SmoothSlab.source SmoothSlab.extend
  rw [projIcc_of_mem duration_pos.le ht]
  exact e

theorem matched_scale : 2*duration*(2048:ℝ)^4 = 1 := by
  norm_num [duration,width_dyadic]

def residualTest (i : ℕ) : Prop :=
  ∃ b : ℤ → ℝ, Summable b ∧ (∑' n, b n) ≤ 48 ∧
    ∀ n : ℤ, ∀ t ∈ Icc 0 duration,
      ‖coeff (physicalResidual ((i:ℝ)*duration+t)) n‖ ≤ b n

def changeTest (i : ℕ) : Prop :=
  ∀ x y : Spectrum duration,
    ‖encode Kbound (x-archivePath i)‖ ≤ radius →
    ‖encode Kbound (y-archivePath i)‖ ≤ radius →
    ‖angleRhs x-angleRhs y‖ ≤ (lipBudget/duration)*‖encode Kbound (x-y)‖

theorem step_of_physical (i : ℕ) (hi : i<4) (res : residualTest i) (ch : changeTest i) :
    StepBounds duration_pos Kbound (archivePath i) radius defectBudget lipBudget := by
  constructor
  · obtain ⟨b,sb,small,cap⟩ := res
    have d := defect_of_forcedModes duration_pos Kbound matched_scale (archivePath i)
      _ ((archiveSlab i).forcing_cont duration_pos (windowRate i) (windowRate_cont i))
      (archive_forced i hi) b sb (fun n t ht => by
        rw [←residual_coeff i t ht n]
        exact cap n t ht)
    exact d.trans ((mul_le_mul_of_nonneg_left small duration_pos.le).trans
      (by norm_num [duration,width_dyadic,defectBudget] : duration*48 ≤ defectBudget))
  · intro x y hx hy
    apply (scaled_lift_change duration_pos Kbound matched_scale _ _).trans
    apply (mul_le_mul_of_nonneg_left (ch x y hx hy) duration_pos.le).trans_eq
    field_simp [duration_pos.ne']

theorem solution_of_physical_tests {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (res : ∀ i : ℕ, i<4 → residualTest i) (ch : ∀ i : ℕ, i<4 → changeTest i) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Icc (0:ℝ) duration) (u : Icc (0:ℝ) (4*duration)),
        u.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z u-slice (archivePath i) t)‖≤budget (i+1) :=
  archived_solution_of_steps D ab per start
    (fun i hi => step_of_physical i hi (res i hi) (ch i hi))

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.residual_coeff
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_physical_tests

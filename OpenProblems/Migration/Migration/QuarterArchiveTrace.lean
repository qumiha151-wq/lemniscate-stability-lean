import Migration.QuarterArchived
import Migration.RestartFieldInversion
import Migration.RestartDuhamelSlab

/-! The archived raw angle determines a spectrum on each quarter window. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch
open MigrationGeometry.RestartDuhamel PhysicalModes

private def rawAngle (l : List Raw) (den : ℕ) (t x : ℝ) : ℂ :=
  ((spatialField l den 0 t 1 x + Real.pi : ℝ) : ℂ)

private theorem rawPeriodic (l : List Raw) (den : ℕ) (t : ℝ) :
    Function.Periodic (rawAngle l den t) PhysicalModes.period := by
  intro x
  have one (a : Raw) :
      a.derivativeTerm 0 t (x+2*Real.pi)=a.derivativeTerm 0 t x := by
    simp only [Raw.derivativeTerm, realPart, mul_add, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi]
  simp only [rawAngle, spatialField, PhysicalModes.period, one_mul, one]

private theorem rawSmooth (l : List Raw) (den : ℕ) (t : ℝ) :
    ContDiff ℝ 4 (rawAngle l den t) := by
  have term (a : Raw) : ContDiff ℝ 4 (fun x => a.derivativeTerm 0 t x) := by
    unfold Raw.derivativeTerm realPart
    fun_prop
  have series (v : List Raw) :
      ContDiff ℝ 4 (fun x => (v.map (fun a => a.derivativeTerm 0 t x)).sum) := by
    induction v with
    | nil => exact contDiff_const
    | cons a v ih => exact (term a).add ih
  unfold rawAngle
  simpa only [spatialField, one_pow, one_mul, Function.comp_def,
    Complex.ofRealCLM_apply] using Complex.ofRealCLM.contDiff.comp
      (((series l).div_const (den:ℝ)).add (contDiff_const (c:=Real.pi)))

private theorem rawJet (l : List Raw) (den : ℕ) (t : ℝ) (k : ℕ) :
    iteratedDeriv (k+1) (rawAngle l den t) =
      fun x => ((spatialField l den (k+1) t 1 x : ℝ) : ℂ) := by
  induction k with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    funext x
    exact (((spatialField_deriv l den 0 t 1 x).add_const Real.pi).ofReal_comp).deriv
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact ((spatialField_deriv l den (k+1) t 1 x).ofReal_comp).deriv

/-- Restriction of a raw spatial polynomial along any continuous time phase. -/
def rawSlab {h : ℝ} (l : List Raw) (den : ℕ) (p : ℝ → ℝ) (cp : Continuous p) :
    SmoothSlab h where
  angle t := rawAngle l den (p t.val)
  periodic t := rawPeriodic l den (p t.val)
  smooth t := rawSmooth l den (p t.val)
  continuous := by
    have cs := (spatial_joint l den 0 p cp).comp
      (show Continuous (fun z : Icc (0:ℝ) h × ℝ => (z.2, z.1.val)) from
        continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    exact Complex.continuous_ofReal.comp (cs.add continuous_const)
  continuousFourth := by
    have cs := (spatial_joint l den 4 p cp).comp
      (show Continuous (fun z : Icc (0:ℝ) h × ℝ => (z.2, z.1.val)) from
        continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    simp_rw [rawJet l den _ 3]
    exact Complex.continuous_ofReal.comp cs

namespace Slab000
open OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

def archiveSlab (i : ℕ) : SmoothSlab duration :=
  rawSlab angle (2^57) (fun t => timePhase (i*duration+t))
    (phase_continuous.comp (continuous_const.add continuous_id))

def archivePath (i : ℕ) : Spectrum duration := (archiveSlab i).spectrum

theorem archivePath_apply (i : ℕ) (t : Icc (0:ℝ) duration) (n : ℤ) :
    archivePath i n t = (1+(n:ℝ)^2) • coeff (archive (i*duration+t.val)) n := rfl

theorem archive_traces : traces archivePath := by
  intro i _ t n
  exact archivePath_apply i t n

theorem archive_reconstruction (i : ℕ) (t : Icc (0:ℝ) duration) :
    archive (i*duration+t.val) = AngularReality.reconstructedAngle (archivePath i) t :=
  Field.angle_of_weighted_coeff _ _ _ (archive_cont _) ((archiveSlab i).periodic t)
    (archivePath_apply i t)

/-- The only window assumptions left concern the Picard residual and stability. -/
theorem archived_solution_of_steps {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (steps : ∀ i : ℕ, i<4 → StepBounds duration_pos Kbound (archivePath i)
      radius defectBudget lipBudget) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Icc (0:ℝ) duration) (u : Icc (0:ℝ) (4*duration)),
        u.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z u-slice (archivePath i) t)‖≤budget (i+1) :=
  archived_solution D ab per start archivePath archive_traces steps

end Slab000
end MigrationGeometry.NormalJacobi.Rounding.Input.Launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archive_traces
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archive_reconstruction
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.archived_solution_of_steps

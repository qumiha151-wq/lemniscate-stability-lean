import PenalizedMigration.ChargeSystem

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ}

theorem mean_field (x : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    Field.field (meanSpec x) t s = x 0 t := by
  rw [Field.field,tsum_eq_single 0]
  · change keep 0*x 0 t*Field.wave 0 s = x 0 t
    simp [keep,Field.wave]
  · intro n hn
    change keep n*x n t*Field.wave n s = 0
    simp [keep,hn]

theorem mean_read (x : Spectrum h) (t : Icc (0:ℝ) h) :
    readPath (meanSpec x) t = (x 0 t).re := by
  have eq : Field.angleSpectrum (meanSpec x) = meanSpec x := by
    apply Subtype.ext;funext n;apply ContinuousMap.ext;intro u
    change Field.plainSymbol n*(keep n*x n u) = keep n*x n u
    by_cases e : n=0
    · simp [e,Field.plainSymbol]
    · simp [e,keep]
  change (Field.field (Field.angleSpectrum (meanSpec x)) t 0).re = _
  rw [eq,mean_field]

theorem mean_cast (f : ℝ → ℝ) :
    Field.spaceMean (fun s => (f s:ℂ)) = (average f:ℂ) := by
  rw [Field.spaceMean,average,intervalIntegral.integral_ofReal,Complex.real_smul]
  push_cast
  ring

def squareRate (f : ℝ → ℝ) (x : ℝ) := (iteratedDeriv 1 f x)^2

def cumulative (f : ℝ → ℝ) (x : ℝ) :=
  ∫ u in (0:ℝ)..x, squareRate f u - average (squareRate f)

def slide (f : ℝ → ℝ) (x : ℝ) := cumulative f x - average (cumulative f)

def term (f : ℝ → ℝ) (x : ℝ) :=
  iteratedDeriv 2 f x + iteratedDeriv 1 f x * slide f x

def drift (f : ℝ → ℝ) (m : ℝ) := average (stress f)+m*average (squareRate f)

def rate (f : ℝ → ℝ) (m : ℝ) (x : ℝ) := phaseRate f x + m*term f x

theorem square_cont {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) : Continuous (squareRate f) :=
  (sm.continuous_iteratedDeriv (m:=1) (by decide)).pow 2

theorem cumulative_deriv {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) (s : ℝ) :
    HasDerivAt (cumulative f) (squareRate f s-average (squareRate f)) s := by
  have c := (square_cont sm).sub (continuous_const (y:=average (squareRate f)))
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem square_field (x : Spectrum h) (t : Icc (0:ℝ) h) (f : ℝ → ℝ)
    (sm : ContDiff ℝ 4 f) (rep : reconstructedAngle x t = fun s => (f s:ℂ)) :
    Field.field (square x) t = (fun s => (squareRate f s:ℂ)) := by
  funext s
  rw [square,Field.field_product,(spectral_first_two x t f sm rep).1,squareRate]
  simp only [pow_two,Complex.ofReal_mul]

theorem slide_field (x : Spectrum h) (t : Icc (0:ℝ) h) (f : ℝ → ℝ)
    (sm : ContDiff ℝ 4 f) (rep : reconstructedAngle x t = fun s => (f s:ℂ)) :
    Field.field (Field.primitive (square x)) t = (fun s => (slide f s:ℂ)) := by
  have cont : Continuous (cumulative f) := continuous_iff_continuousAt.mpr
    (fun s => (cumulative_deriv sm s).continuousAt)
  symm
  apply Field.primitive_actual
  · intro s
    rw [square_field x t f sm rep,mean_cast]
    simpa only [slide,Complex.ofReal_sub] using
      (((cumulative_deriv sm s).sub_const (average (cumulative f))).ofReal_comp)
  · rw [mean_cast]
    have hz : average (slide f) = 0 := by
      unfold slide average
      rw [intervalIntegral.integral_sub (cont.intervalIntegrable ..) intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      field_simp [period_pos.ne']
      ring
    rw [hz,Complex.ofReal_zero]

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.mean_read
#print axioms MigrationGeometry.RestartDuhamel.Charge.square_field
#print axioms MigrationGeometry.RestartDuhamel.Charge.slide_field

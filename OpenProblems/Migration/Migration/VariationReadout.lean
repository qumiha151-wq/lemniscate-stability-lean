import Migration.RestartFieldDifferential

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open AngularReality

variable {h : ℝ}

/-- One time slice of the weighted Fourier coefficients. -/
def dataAt (t : Icc (0:ℝ) h) (x : Spectrum h) : Data :=
  ⟨fun n => x n t, (lp.memℓp x).mono' (fun n => (x n).norm_coe_le_norm t)⟩

@[simp] theorem dataAt_apply (t : Icc (0:ℝ) h) (x : Spectrum h) (n : ℤ) :
    dataAt t x n = x n t := rfl

theorem dataAt_norm (t : Icc (0:ℝ) h) (x : Spectrum h) : ‖dataAt t x‖ ≤ ‖x‖ :=
  lp.norm_mono (by norm_num : (1:ENNReal) ≠ 0) (fun n => (x n).norm_coe_le_norm t)

def dataAtL (t : Icc (0:ℝ) h) : Spectrum h →L[ℝ] Data :=
  LinearMap.mkContinuous
    { toFun := dataAt t
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
    1 (fun x => (dataAt_norm t x).trans_eq (one_mul _).symm)

theorem dataAt_smooth (t : Icc (0:ℝ) h) : ContDiff ℝ ∞ (dataAt t) :=
  (dataAtL t).contDiff

/-- The real part of the angle at the spatial anchor along the entire interval. -/
def readPath (x : Spectrum h) : C(Icc (0:ℝ) h, ℝ) :=
  ⟨fun t => (Field.field (Field.angleSpectrum x) t 0).re,
    Complex.continuous_re.comp ((Field.field_joint_continuous (Field.angleSpectrum x)).comp
      (continuous_id'.prodMk (continuous_const (y:=(0:ℝ)))))⟩

theorem readPath_apply (x : Spectrum h) (t : Icc (0:ℝ) h) :
    readPath x t = (reconstructedAngle x t 0).re :=
  congrArg Complex.re (Field.angle_field x t 0)

theorem readPath_norm (x : Spectrum h) : ‖readPath x‖ ≤ ‖x‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  let a := Field.angleSpectrum x
  have b : ‖a‖ ≤ ‖x‖ := multiplier_bound _ _ x
  have s := Field.term_summable a t 0
  have u := (norm_tsum_le_tsum_norm s).trans
    (s.tsum_le_tsum (Field.term_le a t 0) (abs_summable a))
  rw [abs_total] at u
  exact (Complex.abs_re_le_norm (Field.field a t 0)).trans (u.trans b)

private theorem angle_add (x y : Spectrum h) :
    Field.angleSpectrum (x+y) = Field.angleSpectrum x + Field.angleSpectrum y := by
  apply Subtype.ext
  funext n
  exact smul_add (Field.plainSymbol n) (x n) (y n)

private theorem angle_smul (c : ℝ) (x : Spectrum h) :
    Field.angleSpectrum (c • x) = c • Field.angleSpectrum x := by
  apply Subtype.ext
  funext n
  exact smul_comm (Field.plainSymbol n) c (x n)

def readPathL (h : ℝ) : Spectrum h →L[ℝ] C(Icc (0:ℝ) h, ℝ) :=
  LinearMap.mkContinuous
    { toFun := readPath
      map_add' := by
        intro x y
        apply ContinuousMap.ext
        intro t
        change (Field.field (Field.angleSpectrum (x+y)) t 0).re =
          (Field.field (Field.angleSpectrum x) t 0).re + (Field.field (Field.angleSpectrum y) t 0).re
        rw [angle_add, Field.field_add, Complex.add_re]
      map_smul' := by
        intro c x
        apply ContinuousMap.ext
        intro t
        change (Field.field (Field.angleSpectrum (c • x)) t 0).re =
          c * (Field.field (Field.angleSpectrum x) t 0).re
        rw [angle_smul, Field.field_real_smul, Complex.mul_re]
        simp }
    1 (fun x => (readPath_norm x).trans_eq (one_mul _).symm)

theorem readPath_smooth (h : ℝ) : ContDiff ℝ ∞ (readPath (h:=h)) :=
  (readPathL h).contDiff

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.dataAt_smooth
#print axioms MigrationGeometry.RestartDuhamel.readPath_smooth
#print axioms MigrationGeometry.RestartDuhamel.readPath_norm

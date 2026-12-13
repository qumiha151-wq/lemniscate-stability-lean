import Migration.RestartFieldProduct

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel
open AngularReality
variable {h : ℝ}

/-- Change the origin in the spatial parameter by adding a fixed amount. -/
def shiftData (a : ℝ) (d : Data) : Data := by
  refine ⟨fun n => Field.wave n a * d n, (lp.memℓp d).mono' ?_⟩
  intro n
  rw [norm_mul, Field.norm_wave, one_mul]

def shiftSpectrum (a : ℝ) (x : Spectrum h) : Spectrum h :=
  multiplier (fun n => Field.wave n a) (fun n => (Field.norm_wave n a).le) x

theorem shiftData_apply (a : ℝ) (d : Data) (n : ℤ) :
    shiftData a d n = Field.wave n a * d n := rfl

theorem shiftSpectrum_apply (a : ℝ) (x : Spectrum h) (n : ℤ) (t : Icc (0:ℝ) h) :
    shiftSpectrum a x n t = Field.wave n a * x n t := rfl

theorem shiftData_norm (a : ℝ) (d : Data) : ‖shiftData a d‖ = ‖d‖ := by
  have hn (n : ℤ) : ‖shiftData a d n‖ = ‖d n‖ := by
    rw [shiftData_apply, norm_mul, Field.norm_wave, one_mul]
  exact le_antisymm (lp.norm_mono (by norm_num : (1:ENNReal) ≠ 0) (fun n => (hn n).le))
    (lp.norm_mono (by norm_num : (1:ENNReal) ≠ 0) (fun n => (hn n).ge))

theorem shiftSpectrum_norm (a : ℝ) (x : Spectrum h) : ‖shiftSpectrum a x‖ = ‖x‖ := by
  have hn (n : ℤ) : ‖shiftSpectrum a x n‖ = ‖x n‖ := by
    change ‖Field.wave n a • x n‖ = ‖x n‖
    rw [norm_smul, Field.norm_wave, one_mul]
  exact le_antisymm (lp.norm_mono (by norm_num : (1:ENNReal) ≠ 0) (fun n => (hn n).le))
    (lp.norm_mono (by norm_num : (1:ENNReal) ≠ 0) (fun n => (hn n).ge))

theorem shift_add (a : ℝ) (x y : Spectrum h) :
    shiftSpectrum a (x + y) = shiftSpectrum a x + shiftSpectrum a y := by
  apply Subtype.ext
  funext n
  exact smul_add (Field.wave n a) (x n) (y n)

theorem shift_smul (a c : ℝ) (x : Spectrum h) :
    shiftSpectrum a (c • x) = c • shiftSpectrum a x := by
  apply Subtype.ext
  funext n
  exact smul_comm (Field.wave n a) c (x n)

theorem shift_multiplier (a : ℝ) (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (x : Spectrum h) :
    shiftSpectrum a (multiplier w hw x) = multiplier w hw (shiftSpectrum a x) := by
  apply Subtype.ext
  funext n
  exact smul_comm (Field.wave n a) (w n) (x n)

/-- The phase is constant on each convolution diagonal throughout the time interval. -/
theorem shift_product (a : ℝ) (x y : Spectrum h) :
    shiftSpectrum a (product x y) = product (shiftSpectrum a x) (shiftSpectrum a y) := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  change shiftSpectrum a (product x y) n t = product _ _ n t
  rw [shiftSpectrum_apply, Field.product_at, Field.product_at, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have eq : Field.wave n a = Field.wave k a * Field.wave (n-k) a := by
    rw [← Field.wave_add, add_sub_cancel]
  rw [shiftSpectrum_apply, shiftSpectrum_apply, eq]
  ring

theorem shift_rhs (a : ℝ) (x : Spectrum h) :
    shiftSpectrum a (angleRhs x) = angleRhs (shiftSpectrum a x) := by
  simp only [angleRhs, shift_add, shift_smul, shift_product, shift_multiplier]

theorem shift_heat (a h : ℝ) (d : Data) :
    shiftSpectrum a (heat h d) = heat h (shiftData a d) := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  exact mul_left_comm (Field.wave n a) (Real.exp (-(t:ℝ)*(n:ℝ)^4) : ℂ) (d n)

private theorem phase_path (hh : 0 ≤ h) (n : ℝ) (c : ℂ) (f : Path h) :
    c • pathMode hh n f = pathMode hh n (c • f) := by
  apply ContinuousMap.ext
  intro t
  change c * (∫ s in (0:ℝ)..(t:ℝ), (Real.exp ((s-(t:ℝ))*n^4) : ℂ) * IccExtend hh f s) =
    ∫ s in (0:ℝ)..(t:ℝ), (Real.exp ((s-(t:ℝ))*n^4) : ℂ) * IccExtend hh (c • f) s
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  exact mul_left_comm c (Real.exp ((s-(t:ℝ))*n^4) : ℂ) (IccExtend hh f s)

theorem shift_lift (a : ℝ) (hh : 0 < h) (x : Spectrum h) :
    shiftSpectrum a (lift hh x) = lift hh (shiftSpectrum a x) := by
  apply Subtype.ext
  funext n
  change Field.wave n a • ((1+(n:ℝ)^2) • pathMode hh.le (n:ℝ) (x n)) =
    (1+(n:ℝ)^2) • pathMode hh.le (n:ℝ) (Field.wave n a • x n)
  rw [smul_comm, phase_path]

theorem shift_picard (a : ℝ) (hh : 0 < h) (d : Data) (x : Spectrum h) :
    shiftSpectrum a (picard hh d x) = picard hh (shiftData a d) (shiftSpectrum a x) := by
  rw [picard, picard, shift_add, shift_heat, shift_lift, shift_rhs]

theorem wave_spatial_add (n : ℤ) (u a : ℝ) :
    Field.wave n (u+a) = Field.wave n u * Field.wave n a := by
  unfold Field.wave
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, add_mul]

theorem reconstructedAngle_shift (a : ℝ) (x : Spectrum h) (t : Icc (0:ℝ) h) (u : ℝ) :
    reconstructedAngle (shiftSpectrum a x) t u = reconstructedAngle x t (u+a) := by
  apply tsum_congr
  intro n
  change shiftSpectrum a x n t / ((1+(n:ℝ)^2 : ℝ):ℂ) * Field.wave n u =
    x n t / ((1+(n:ℝ)^2 : ℝ):ℂ) * Field.wave n (u+a)
  rw [shiftSpectrum_apply, wave_spatial_add]
  ring

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.shift_picard
#print axioms MigrationGeometry.RestartDuhamel.reconstructedAngle_shift


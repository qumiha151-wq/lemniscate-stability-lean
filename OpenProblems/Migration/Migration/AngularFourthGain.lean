import Migration.RestartDuhamelExistence
import Migration.RestartFieldDifferential

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel

theorem fourth_mode_gain {h : ℝ} (hh : 0<h) (n : ℝ) (f : Path h) :
    ‖(n^4:ℝ) • pathMode hh.le n f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖(n^4:ℝ) • mode n (IccExtend hh.le f) t‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have cap := CartesianSlab.duhamel_mode (n:=n) (b:=‖f‖) t.property.1 t.property.2
    (show Continuous (IccExtend hh.le f) from continuous_IccExtend_iff.mpr f.continuous) (fun s hs => by
      rw [IccExtend_of_mem _ _ (show s∈Icc 0 h from ⟨hs.1,hs.2.trans t.property.2⟩)]
      exact f.norm_coe_le_norm _)
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 (h*n^4)) (norm_nonneg _)).trans cap

def fourthWeight (n : ℤ) : ℝ := (n:ℝ)^4/(1+(n:ℝ)^2)

/-- A mild trajectory inherits a jointly continuous fourth-order Fourier field
up to launch when its initial fourth Fourier moment is summable. -/
theorem fixed_fourth_spectrum {h : ℝ} (hh : 0<h) (d : Data) (x : Spectrum h)
    (init : Summable (fun n : ℤ => ((n:ℝ)^4/(1+(n:ℝ)^2))*‖d n‖)) (fixed : picard hh d x=x) :
    ∃ y : Spectrum h, ∀ n, y n = fourthWeight n • x n := by
  let F := angleRhs x
  have hn (n : ℤ) : ‖fourthWeight n • x n‖ ≤ fourthWeight n*‖d n‖ + ‖F n‖ := by
    have q : 0≤fourthWeight n := by unfold fourthWeight; positivity
    have heatcap : ‖heat h d n‖ ≤ ‖d n‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro t
      change ‖(Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ)*d n‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property.1) (by positivity)))
    have eq : x n = heat h d n + (1+(n:ℝ)^2:ℝ) • pathMode hh.le n (F n) :=
      congrArg (fun a : Spectrum h => a n) fixed.symm
    have distribute (u v : Path h) : fourthWeight n • (u + (1+(n:ℝ)^2) • v) =
        fourthWeight n • u + (n:ℝ)^4 • v := by
      apply ContinuousMap.ext
      intro t
      change fourthWeight n • (u t + (1+(n:ℝ)^2) • v t) = fourthWeight n • u t + (n:ℝ)^4 • v t
      rw [smul_add,smul_smul,show fourthWeight n*(1+(n:ℝ)^2)=(n:ℝ)^4 from div_mul_cancel₀ _ (by positivity)]
    rw [eq,distribute]
    apply (norm_add_le ..).trans (add_le_add _ (fourth_mode_gain hh _ _))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg q]
    exact mul_le_mul_of_nonneg_left heatcap q
  have hs : Summable (fun n : ℤ => ‖fourthWeight n • x n‖) :=
    .of_nonneg_of_le (fun n => norm_nonneg _) hn (init.add (abs_summable F))
  refine ⟨⟨fun n => fourthWeight n • x n,memℓp_gen ?_⟩,fun _ => rfl⟩
  simpa only [ENNReal.toReal_one,Real.rpow_one] using hs

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.fixed_fourth_spectrum

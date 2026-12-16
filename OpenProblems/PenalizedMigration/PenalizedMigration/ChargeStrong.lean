import Migration.AngularRealSlices

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open _root_.MigrationGeometry.RestartDuhamel.Field
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem spectrum_fourth {h : ℝ} (hh : 0<h) (d : Data) (x F : Spectrum h)
    (init : Summable (fun n : ℤ => ((n:ℝ)^4/(1+(n:ℝ)^2))*‖d n‖)) (fixed : heat h d+lift hh F=x) :
    ∃ y : Spectrum h, ∀ n, y n = fourthWeight n • x n := by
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

variable {h : ℝ}

private theorem modal_rate (hh : 0<h) (d : Data) (x y F : Spectrum h) (fixed : heat h d+lift hh F=x)
    (fourth : ∀ n, y n = fourthWeight n • x n) (n : ℤ) {t : ℝ} (ht : t∈Ioo 0 h) :
    let P := projIcc 0 h hh.le
    HasDerivAt (fun s => angleSpectrum x n (P s)) ((F-y) n (P t)) t := by
  let P := projIcc 0 h hh.le
  let w := 1+(n:ℝ)^2
  let heatPart := fun s : ℝ => (Real.exp (-s*(n:ℝ)^4):ℂ)*d n
  let U := mode (n:ℝ) (IccExtend hh.le (F n))
  have e (s : ℝ) (hs : s ∈ Ioo 0 h) : x n (P s) = heatPart s + (w:ℂ)*U s := by
    have eq := congrArg (fun z : Spectrum h => z n (P s)) fixed.symm
    change x n (P s)=(Real.exp (-(P s:ℝ)*(n:ℝ)^4):ℂ)*d n+(w:ℂ)*U (P s) at eq
    simpa only [P,projIcc_of_mem hh.le (Ioo_subset_Icc_self hs)] using eq
  have hd : HasDerivAt heatPart (-((n:ℂ)^4)*heatPart t) t := by
    apply (((((hasDerivAt_id t).neg.mul_const ((n:ℝ)^4)).exp).ofReal_comp).mul_const (d n)).congr_deriv
    dsimp [heatPart]
    push_cast
    ring
  have du := mode_deriv (n:ℝ) (f:=IccExtend hh.le (F n)) (continuous_IccExtend_iff.mpr (F n).continuous) t
  have Uder : HasDerivAt U (F n (P t)-((n:ℂ)^4)*U t) t := by
    simpa only [U,P,IccExtend,Function.comp_apply,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_intCast] using du
  have rep : (fun s => angleSpectrum x n (P s)) =ᶠ[𝓝 t]
      (fun s => plainSymbol n*(heatPart s + (w:ℂ)*U s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    change plainSymbol n*x n (P s)=_
    rw [e s hs]
  apply (((hd.add (Uder.const_mul (w:ℂ))).const_mul (plainSymbol n)).congr_of_eventuallyEq rep).congr_deriv
  change plainSymbol n*(-(n:ℂ)^4*heatPart t+(w:ℂ)*(F n (P t)-(n:ℂ)^4*U t)) = F n (P t)-y n (P t)
  have ey : y n (P t) = (fourthWeight n:ℂ)*x n (P t) := by rw [fourth];rfl
  rw [ey,e t ht]
  have nz : (1+(n:ℝ)^2 : ℝ) ≠ 0 := by positivity
  have nz' : (1+(n:ℂ)^2 : ℂ) ≠ 0 := by exact_mod_cast nz
  unfold plainSymbol fourthWeight w
  push_cast
  field_simp [nz']
  ring

/-- The real-time derivative of the full reconstructed Fourier series follows
from arbitrary continuous forcing. -/
theorem strong_time_rate (hh : 0<h) (d : Data) (x y F : Spectrum h) (fixed : heat h d+lift hh F=x)
    (fourth : ∀ n, y n = fourthWeight n • x n) {t : ℝ} (ht : t∈Ioo 0 h) (s : ℝ) :
    let P := projIcc 0 h hh.le
    HasDerivAt (fun z => AngularReality.reconstructedAngle x (P z) s) (field (F-y) (P t) s) t := by
  let P := projIcc 0 h hh.le
  have derivTerm (n : ℤ) (z : ℝ) (hz : z∈Ioo 0 h) :
      HasDerivAt (fun u => term (angleSpectrum x) (P u) s n) (term (F-y) (P z) s n) z :=
    (modal_rate hh d x y F fixed fourth n hz).mul_const (wave n s)
  have dsum := hasDerivAt_tsum_of_isPreconnected (abs_summable (F-y))
    isOpen_Ioo isPreconnected_Ioo derivTerm (fun n z _ => term_le _ (P z) s n) ht
    (term_summable (angleSpectrum x) (P t) s).of_norm ht
  change HasDerivAt (fun z => field (angleSpectrum x) (P z) s) (field (F-y) (P t) s) t at dsum
  simpa only [angle_field] using dsum

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.spectrum_fourth
#print axioms MigrationGeometry.RestartDuhamel.Charge.strong_time_rate

import Migration.CartesianSlabKernel
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel

abbrev Path (h : ℝ) := C(Icc (0:ℝ) h, ℂ)
abbrev Spectrum (h : ℝ) := lp (fun _ : ℤ => Path h) 1

def mode (n : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..t, (Real.exp ((s-t)*n^4):ℂ)*f s

private theorem mode_split (n : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    mode n f t = (Real.exp (-t*n^4):ℂ) * ∫ s in (0:ℝ)..t, (Real.exp (s*n^4):ℂ)*f s := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show (s-t)*n^4=(-t*n^4)+s*n^4 by ring,Real.exp_add,Complex.ofReal_mul,mul_assoc]

theorem mode_deriv (n : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (mode n f) (f t-(n^4:ℝ) • mode n f t) t := by
  have hc : Continuous (fun s:ℝ=>(Real.exp (s*n^4):ℂ)*f s) := by fun_prop
  have di := hc.integral_hasStrictDerivAt (a:=0) (b:=t)
  have de := (((hasDerivAt_id t).neg.mul_const (n^4)).exp).ofReal_comp
  have d := de.mul di.hasDerivAt
  rw [show mode n f = (fun y=>(Real.exp (-y*n^4):ℂ)*
    ∫ s in (0:ℝ)..y, (Real.exp (s*n^4):ℂ)*f s) from funext (mode_split n f)]
  apply d.congr_deriv
  simp only [Pi.neg_apply,id_eq,neg_mul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.real_smul,
    Complex.ofReal_one,Complex.ofReal_pow]
  have he : (Real.exp (-(t*n^4)):ℂ)*(Real.exp (t*n^4):ℂ)=1 := by
    rw [←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  linear_combination (norm := ring_nf) f t * he

def pathMode {h : ℝ} (hh : 0≤h) (n : ℝ) (f : Path h) : Path h :=
  ⟨fun t=>mode n (IccExtend hh f) t,
   (continuous_iff_continuousAt.mpr (fun t=>(mode_deriv n (continuous_IccExtend_iff.mpr f.continuous) t).continuousAt)).comp
     continuous_subtype_val⟩

private theorem gain {h n x B : ℝ} (hh : 0<h) (hx : 0≤x)
    (hm : max 1 (h*n^4)*x≤h*B) :
    (1+n^2)*x≤(h+Real.sqrt h)*B := by
  have hr:=Real.sq_sqrt hh.le
  have hm₁:=le_max_left 1 (h*n^4)
  have hs : Real.sqrt h*n^2≤max 1 (h*n^4) := by
    by_cases ha : Real.sqrt h*n^2≤1
    · exact ha.trans hm₁
    · apply le_trans _ (le_max_right 1 (h*n^4))
      have e : (Real.sqrt h*n^2)^2=h*n^4 := by rw [mul_pow,hr];ring
      nlinarith only [e,mul_nonneg (by linarith only [ha] : 0≤Real.sqrt h*n^2-1) (by positivity : 0≤Real.sqrt h*n^2)]
  have a:= (mul_le_mul_of_nonneg_right hm₁ hx).trans hm
  have b:= (mul_le_mul_of_nonneg_right hs hx).trans hm
  have b' : n^2*x≤Real.sqrt h*B := by
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hh)).mp
    nlinarith only [b,congrArg (fun v:ℝ=>v*B) hr]
  linarith only [a,b']

theorem mode_gain {h : ℝ} (hh : 0<h) (n : ℝ) (f : Path h) :
    ‖(1+n^2:ℝ) • pathMode hh.le n f‖ ≤ (h+Real.sqrt h)*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖(1+n^2:ℝ) • mode n (IccExtend hh.le f) t‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply gain hh (norm_nonneg _)
  apply CartesianSlab.duhamel_mode t.property.1 t.property.2 (continuous_IccExtend_iff.mpr f.continuous)
  intro s hs
  rw [IccExtend_of_mem _ _ (show s∈Icc 0 h from ⟨hs.1,hs.2.trans t.property.2⟩)]
  exact f.norm_coe_le_norm _

def lift {h : ℝ} (hh : 0<h) (f : Spectrum h) : Spectrum h :=
  ⟨fun n=>(1+(n:ℝ)^2:ℝ) • pathMode hh.le n (f n),
   ((lp.memℓp f).norm.const_mul (h+Real.sqrt h)).mono (fun n=>mode_gain hh n (f n))⟩

/-- The full time-dependent Fourier series gains two spatial derivatives
on a launch interval. The coefficient path norm is the time supremum. -/
theorem lift_bound {h : ℝ} (hh : 0<h) (f : Spectrum h) :
    ‖lift hh f‖≤(h+Real.sqrt h)*‖f‖ := by
  have comp : ‖lift hh f‖ ≤ ‖(h+Real.sqrt h:ℝ) • f‖ := by
    apply lp.norm_mono (by norm_num : (1:ENNReal)≠0)
    intro n
    change ‖(1+(n:ℝ)^2:ℝ) • pathMode hh.le n (f n)‖ ≤ ‖(h+Real.sqrt h:ℝ) • f n‖
    exact (mode_gain hh n (f n)).trans_eq
      (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤h+Real.sqrt h)])
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤h+Real.sqrt h)] using comp

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.lift_bound

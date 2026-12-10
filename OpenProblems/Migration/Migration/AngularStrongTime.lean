import Migration.AngularFourthGain
import Migration.RestartFieldDifferential

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.Field

variable {h : ℝ}

private theorem modal_rate (hh : 0<h) (d : Data) (x y : Spectrum h) (fixed : picard hh d x=x)
    (fourth : ∀ n, y n = fourthWeight n • x n) (n : ℤ) {t : ℝ} (ht : t∈Ioo 0 h) :
    let P := projIcc 0 h hh.le
    HasDerivAt (fun s => angleSpectrum x n (P s)) ((angleRhs x-y) n (P t)) t := by
  let P := projIcc 0 h hh.le
  let F := angleRhs x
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
from the mild fixed point, including the nonlinear forcing at each spatial label. -/
theorem strong_time_rate (hh : 0<h) (d : Data) (x y : Spectrum h) (fixed : picard hh d x=x)
    (fourth : ∀ n, y n = fourthWeight n • x n) {t : ℝ} (ht : t∈Ioo 0 h) (s : ℝ) :
    let P := projIcc 0 h hh.le
    HasDerivAt (fun z => AngularReality.reconstructedAngle x (P z) s) (field (angleRhs x-y) (P t) s) t := by
  let P := projIcc 0 h hh.le
  have derivTerm (n : ℤ) (z : ℝ) (hz : z∈Ioo 0 h) :
      HasDerivAt (fun u => term (angleSpectrum x) (P u) s n) (term (angleRhs x-y) (P z) s n) z :=
    (modal_rate hh d x y fixed fourth n hz).mul_const (wave n s)
  have dsum := hasDerivAt_tsum_of_isPreconnected (abs_summable (angleRhs x-y))
    isOpen_Ioo isPreconnected_Ioo derivTerm (fun n z _ => term_le _ (P z) s n) ht
    (term_summable (angleSpectrum x) (P t) s).of_norm ht
  change HasDerivAt (fun z => field (angleSpectrum x) (P z) s) (field (angleRhs x-y) (P t) s) t at dsum
  simpa only [angle_field] using dsum

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.strong_time_rate
